"""Supplementary figure: an error table cannot tell which interval is too short.

A ridge classifier (labels +-1, squared loss, no intercept, penalty 3 per training row) is trained
on n rows with as many features as training rows. Both populations are Gaussian with class means
+-mu along the first feature and an error rate of 10%. In A the first feature has variance 1 and
the others 10. In B it is the other way round. The table of 0-1 losses looks alike in A and B, but
the conventional interval is too short by a factor of about 1.30 in A and 1.04 in B (five folds).

The left part of the figure shows one data set of each population with equal error counts in every
fold, so the two conventional intervals are the same. It is the first such pair, in the order of
the seeds, in which the interval misses in A and covers in B: a selected example. The right part
averages over all data sets.

    python -m reproduce.fig1_ordinary_pair --smoke
    python -m reproduce.fig1_ordinary_pair --full --jobs 8
"""

from __future__ import annotations

import sys
import time
from dataclasses import dataclass
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import Z, arguments, coverage, finish, replicate, show  # isort: skip

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri

from reproduce._figures import (
    BAND,
    CONVENTIONAL,
    CONVENTIONAL_LIGHT,
    CONVENTIONAL_TEXT,
    INK,
    MUTED,
    OURS,
    WIDTH,
    render,
)
from reproduce._linear import centred, clipped, linear_cv

PENALTY, SPREAD, ERROR = 3.0, 10.0, 0.10
CLASS_FACTOR = {5: 1.3025, 10: 1.3705}  # widens the conventional bar enough for the whole class
NAMES = ("conventional", "x class constant", "with cross-fold term")


@dataclass(frozen=True)
class Population:
    name: str
    n: int
    K: int
    first: float  # variance of the first feature
    rest: float  # variance of all other features
    mean: float  # class mean along the first feature

    @property
    def d(self) -> int:
        return self.n - self.n // self.K


def population(name: str, n: int, K: int) -> Population:
    """Choose the class mean so that the large-sample error rate is ``ERROR``."""
    first, rest = (1.0, SPREAD) if name == "A" else (SPREAD, 1.0)
    L = d = n - n // K

    def gain(theta, s):
        return theta * s / (theta * s + PENALTY)

    theta = brentq(lambda t: t + (gain(t, first) + (d - 1) * gain(t, rest)) / L - 1, 1e-9, 1)
    g1, g2 = gain(theta, first), gain(theta, rest)
    a = (g1**2 + (d - 1) * g2**2) / L

    def margin(x):
        return x * g1 * np.sqrt((1 - a) / (x * g1**2 + a))

    signal = brentq(lambda x: margin(x) + ndtri(ERROR), 1e-9, 1e6)
    return Population(name, n, K, first, rest, float(np.sqrt(signal * first)))


def sample(p: Population, rng) -> np.ndarray:
    """Rows multiplied by their labels. The learner has no intercept, so y = 1 loses nothing."""
    Z_ = rng.standard_normal((p.n, p.d)) * np.sqrt(p.rest)
    Z_[:, 0] = Z_[:, 0] * np.sqrt(p.first / p.rest) + p.mean
    return Z_


def run(p: Population, rng):
    """Errors of all rows, average risk of the K fitted models, D and C for one data set."""
    X = sample(p, rng)
    L = p.n - p.n // p.K
    cv = linear_cv(np.ones(p.n), p.K, L * PENALTY, X=X, gram=X @ X.T)
    error = cv.residual >= 1  # the margin is one minus the residual
    after = cv.residual[:, None] + cv.shift >= 1
    table = np.where(cv.weights != 0, error[:, None].astype(float) - after, 0.0)
    P = centred(table, p.K)
    C = np.einsum("ij,ji->", P, P) / p.n
    D = error.reshape(p.K, -1).var(axis=1, ddof=1).mean()
    w = cv.coef
    length = np.sqrt(p.first * w[:, 0] ** 2 + p.rest * (w[:, 1:] ** 2).sum(axis=1))
    return error, ndtr(-p.mean * w[:, 0] / length).mean(), D, C


def one(p: Population, rng) -> list[float]:
    """Estimate, average risk, D, C, and the number of errors in every fold."""
    error, risk, D, C = run(p, rng)
    return [error.mean(), risk, D, C, *error.reshape(p.K, -1).sum(axis=1)]


def check_deletions() -> int:
    """Compare every closed-form deletion with a refit; return the number of entries compared."""
    from cvtrace import cv_trace

    p, rng = population("A", 30, 5), np.random.default_rng(0)
    X, L = sample(p, rng), 24

    def learner(A, y):
        w = np.linalg.solve(A.T @ A + L * PENALTY * np.eye(p.d), A.T @ y)
        return lambda B: np.where(B @ w > 0, 1.0, -1.0)

    signs = rng.choice([-1.0, 1.0], 30)
    refit = cv_trace(learner, X * signs[:, None], signs, K=5, loss="zero_one", method="refit")
    cv = linear_cv(np.ones(30), 5, L * PENALTY, X=X, gram=X @ X.T)
    error = cv.residual >= 1
    table = np.where(cv.weights != 0,
                     error[:, None] * 1.0 - (cv.residual[:, None] + cv.shift >= 1), 0.0)
    P = centred(table, 5)
    np.testing.assert_allclose(np.einsum("ij,ji->", P, P) / 30, refit.C, atol=1e-10)
    np.testing.assert_allclose(error.mean(), refit.estimate)
    return 30 * L


def summarize(p: Population, x: np.ndarray) -> list[dict]:
    estimate, risk, D, C = x.T[:4]
    error = np.sqrt(p.n) * (estimate - risk)
    needed = np.sqrt((error**2).mean())
    V = np.array([clipped(a, c, p.n, p.K) for a, c in zip(D, C, strict=True)])
    rows = []
    for name, se in zip(NAMES, (np.sqrt(D), CLASS_FACTOR[p.K] * np.sqrt(D), np.sqrt(V)),
                        strict=True):
        cover, mcse = coverage(estimate, risk, Z * se / np.sqrt(p.n))
        rows.append({"population": p.name, "n": p.n, "K": p.K, "replicates": len(x),
                     "interval": name, "coverage": cover, "mcse": mcse,
                     "relative_width": se.mean() / needed,
                     "error_rate": risk.mean(), "needed_factor": needed / np.sqrt(D.mean())})
    return rows


def matched_pair(first: Population, second: Population, x, y, seed: int) -> dict | None:
    """One data set of each population with the same error counts, up to the order of the folds."""
    missed = np.abs(x[:, 0] - x[:, 1]) > Z * np.sqrt(x[:, 2] / first.n)
    covered = np.abs(y[:, 0] - y[:, 1]) <= Z * np.sqrt(y[:, 2] / second.n)
    seen = {}
    for r in np.flatnonzero(covered):
        seen.setdefault(tuple(np.sort(y[r, 4:])), r)
    for r in np.flatnonzero(missed):
        other = seen.get(tuple(np.sort(x[r, 4:])))
        if other is not None:
            break
    else:
        return None
    tables = []
    for p, row, z in ((first, r, x), (second, other, y)):
        error = run(p, np.random.default_rng([seed, row]))[0].reshape(p.K, -1)
        order = np.argsort(z[row, 4:], kind="stable")
        tables.append(error[order])
    order = np.argsort(np.argsort(x[r, 4:], kind="stable"))  # fold order of the first data set
    half = Z * np.sqrt(x[r, 2] / first.n)
    return {"tables": [t[order] for t in tables], "truth": [x[r, 1], y[other, 1]],
            "estimate": x[r, 0], "half": half, "replicates": (int(r), int(other))}


def draw(rows, pair, K: int):
    """Left: the pair. Middle: its common interval and both risks. Right: averages."""
    def bar(ax, x, y, width, colour, marker, style="-", cap=0.05):
        ends = (x - width / 2, x + width / 2)
        ax.plot(ends, (y, y), color=colour, lw=2, ls=style, solid_capstyle="butt",
                dash_capstyle="butt", zorder=3)
        for end in ends:
            ax.plot((end, end), (y - cap, y + cap), color=colour, lw=1.5, zorder=3)
        ax.plot([x], [y], marker, ms=4.5, color=colour, mec="white", mew=0.6, zorder=4)

    bottom, side, gap = {"A": 1.21, "B": 0.42}, 0.46, 0.055
    lower, upper, foot = 0.40, bottom["A"] + side + 0.035, 0.09
    direction = {"A": "low", "B": "high"}

    def left(sheet):
        from matplotlib.collections import PatchCollection
        from matplotlib.patches import Rectangle

        for name, table in zip("AB", pair["tables"], strict=True):
            y, wide = bottom[name], int(np.ceil(np.sqrt(table.shape[1])))
            sheet.put(0.10, y + side / 2, rf"\textbf{{{name}}}", fontsize=11, va="center")
            sheet.put(0.33, y + side + 0.06, "classes differ along the "
                      f"{direction[name]}-variance direction")
            for k, fold in enumerate(table):
                ax = sheet.box(0.33 + k * (side + gap), y, side, side, xlim=(0, wide),
                               ylim=(wide, 0))
                ax.axis("off")
                for wrong, colour in ((False, BAND), (True, INK)):
                    ax.add_collection(PatchCollection(
                        [Rectangle((i % wide + 0.08, i // wide + 0.08), 0.84, 0.84)
                         for i in np.flatnonzero(fold == wrong)], fc=colour, ec="none", lw=0))
                sheet.put(0.33 + k * (side + gap) + side / 2, y - 0.04, f"{fold.sum():d}",
                          va="top", ha="center")
        sheet.put(0.33 + (K * side + (K - 1) * gap) / 2, foot,
                  "Errors in each fold: equal in A and B", fontsize=9, ha="center")

    def middle(sheet):
        x0, width = 3.08, 1.12
        estimate, half = 100 * pair["estimate"], 100 * pair["half"]
        ends = [estimate - half, estimate + half, *(100 * t for t in pair["truth"])]
        low, high = min(ends), max(ends)
        low, high = low - 0.12 * (high - low), high + 0.25 * (high - low)
        ax = sheet.box(x0, lower, width, upper - lower, xlim=(low, high), ylim=(lower, upper))
        ax.axvspan(estimate - half, estimate + half, color=CONVENTIONAL_LIGHT, lw=0, zorder=0)
        for name, truth in zip("AB", pair["truth"], strict=True):
            y = bottom[name] + side / 2
            bar(ax, estimate, y, 2 * half, CONVENTIONAL, "o")
            ax.plot([100 * truth], [y], "D", ms=5.6, color=INK, mec="white", mew=0.8, zorder=6)
            place = 100 * truth
            right = place > (low + high) / 2
            ax.text(min(place + 0.02 * (high - low), high) if right else place, y + 0.10,
                    sheet.text(rf"truth {100 * truth:.1f}\%"), ha="right" if right else "left",
                    va="bottom")
        ax.spines["left"].set_visible(False)
        ax.set_yticks([])
        ticks = [t for t in range(0, 101, 2 if high - low < 9 else 5) if low <= t <= high]
        sheet.percent(ax.xaxis, ticks)
        sheet.put(x0 + width * (estimate - low) / (high - low), upper + 0.04, "same interval",
                  color=CONVENTIONAL_TEXT, ha="center")
        sheet.put(x0 + width / 2, foot, "Error rate", fontsize=9, ha="center")

    def right(sheet):
        from matplotlib.patches import Rectangle

        start, centre, unit = 4.4, 5.86, 0.66
        ax = sheet.box(start, lower, WIDTH - start - 0.08, upper - lower,
                       xlim=(start, WIDTH - 0.08), ylim=(lower, upper))
        ax.axis("off")
        ax.add_patch(Rectangle((centre - unit / 2, lower), unit, upper - lower, fc=BAND, ec="none",
                               zorder=0))
        looks = (("Conventional", CONVENTIONAL, "-", "o"),
                 (rf"$\times$ {CLASS_FACTOR[K]:.2f}", CONVENTIONAL, (0, (2.2, 1.1)), "o"),
                 (r"\textbf{Ours}", OURS, "-", "s"))
        for name in "AB":
            part = [r for r in rows if r["population"] == name and r["K"] == K]
            for i, (row, (label, colour, style, marker)) in enumerate(
                    zip(part, looks, strict=True)):
                y = bottom[name] + side / 2 + (1 - i) * 0.172
                bar(ax, centre, y, row["relative_width"] * unit, colour, marker, style)
                ax.text(centre - 0.50, y, sheet.text(label), ha="right", va="center")
                ax.text(centre + 0.80, y, sheet.text(rf"{100 * row['coverage']:.0f}\%"),
                        ha="right", va="center")
        sheet.put(centre, upper + 0.04, "needed width", color=MUTED, ha="center")
        sheet.put(centre + 0.80, upper + 0.04, "covers", color=MUTED, ha="right")
        runs = f"{rows[0]['replicates']:,}".replace(",", "{,}")
        sheet.put(centre, foot, f"Average over {runs} runs", fontsize=9, ha="center")

    def panels(sheet):
        left(sheet)
        middle(sheet)
        right(sheet)

    return panels


def main(argv=None) -> int:
    args, start = arguments(__doc__, argv), time.time()
    print(f"closed form equals refits on {check_deletions()} deletions")
    settings = [(100, 5)] if args.smoke else [(500, 5), (500, 10)]
    count = args.replicates or (2000 if args.smoke else 8000)
    rows, pair = [], None
    for n, K in settings:
        both = [population(name, n, K) for name in "AB"]
        runs = [replicate(one, p, args.seed, count, args.jobs) for p in both]
        for p, x in zip(both, runs, strict=True):
            rows += summarize(p, x)
        if K == 5:
            pair = matched_pair(*both, *runs, args.seed)
    show(rows, {"population": "<10s", "n": "5d", "K": "3d", "interval": "<20s", "coverage": "8.3f",
                "mcse": "6.3f", "relative_width": "8.2f", "needed_factor": "8.3f",
                "error_rate": "8.3f"})
    finish(args.out / "fig1_ordinary_pair.csv", rows, start)
    if pair is None:
        print("no pair with equal error counts among these replicates; the figure was not drawn")
        return 0
    print("example: replicate {} of A and {} of B".format(*pair["replicates"]))
    render(args.out / "fig1_ordinary_pair.pdf", draw(rows, pair, K=5), height=2.0)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
