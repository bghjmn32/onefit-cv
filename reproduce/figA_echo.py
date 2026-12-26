"""Supplementary figure: extra fits read the cross-fold covariance if each choice follows the last.

``cvtrace.echo_bar`` removes a few rows, looks at the losses that changed, and only then chooses the
rows of the second extra fit. Its median error falls as n grows. If both sets of removed rows are
fixed in advance, the error does not fall, whatever n. Five folds, ridge regression with n/10
features; the errors are relative to the exact covariance of the same pair of folds.

    python -m reproduce.figA_echo --smoke
    python -m reproduce.figA_echo --full --jobs 16
"""

from __future__ import annotations

import sys
import time
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, finish, replicate, show  # isort: skip

import numpy as np

from cvtrace.echo import _chase, _contrast, _drop
from reproduce._figures import GREY, OURS, render

K, PENALTY = 5, 0.05
FULL = {250: 8000, 500: 6000, 1000: 4000, 2000: 4000, 4000: 2000, 8000: 1000}  # n: data sets
METHODS = ("sequential_2", "planned_2", "planned_8")


class Fold:
    """The ridge model that leaves fold ``own`` out, and its losses after removing rows."""

    def __init__(self, X, y, own):
        self.X, self.y, self.own = X, y, own
        self.L = len(y) - len(own)
        train = np.setdiff1d(np.arange(len(y)), own)
        A = X[train]
        self.inverse = np.linalg.inv(A.T @ A / self.L + PENALTY * np.eye(X.shape[1]))
        self.coef = self.inverse @ (A.T @ y[train]) / self.L
        self.losses = (y[own] - X[own] @ self.coef) ** 2

    def change(self, removed):
        """Losses of the own fold now, minus those of a refit without ``removed``."""
        B = self.X[removed]
        step = self.inverse @ B.T / self.L
        gap = self.y[removed] - B @ self.coef
        coef = self.coef - step @ np.linalg.solve(np.eye(len(B)) - B @ step, gap)
        return self.losses - (self.y[self.own] - self.X[self.own] @ coef) ** 2

    def table(self, source):
        """:meth:`change` for every single row of ``source``, centred within the own fold."""
        B, b = self.X[source], len(self.own)
        step = self.inverse @ B.T / self.L
        gap = (self.y[source] - B @ self.coef) / (1 - np.einsum("ij,ji->i", B, step))
        residual = (self.y[self.own] - self.X[self.own] @ self.coef)[:, None]
        d = residual**2 - (residual + self.X[self.own] @ step * gap) ** 2
        return (d - d.mean(axis=0)) * b / (b - 1)


def one(n: int, rng) -> list[float]:
    """Within-fold variance, exact covariance, and its three readings."""
    p, b = n // 10, n // K
    beta = rng.standard_normal(p) / np.sqrt(p)
    X = rng.standard_normal((n, p))
    y = X @ beta + rng.standard_normal(n)
    rows = list(np.arange(n).reshape(K, b))
    first, second = Fold(X, y, rows[0]), Fold(X, y, rows[1])
    D = (first.losses.var(ddof=1) + second.losses.var(ddof=1)) / 2
    scale = K * (K - 1) / n
    exact = scale * np.sum(first.table(rows[1]) * second.table(rows[0]).T)
    size = int(np.ceil(np.sqrt(n)))

    # the steps of cvtrace.echo_bar, which works with 0/1 weights
    sign, reading = rng.choice([-1.0, 1.0]), 0.0
    chosen, _ = _drop(rows, K, 0, 1, size, rng)
    if chosen.any():
        step = _chase(rows, K, 0, 1, size, first.change(rows[1][chosen]), sign, D, rng)
        if step is not None:
            gone = rows[0][step[1][rows[0]] == 0]
            reading = _contrast(second.change(gone), chosen, step[0], sign, K)[0]

    def contrast(change, inside):
        mask = np.zeros(b, bool)
        mask[inside] = True
        return change[mask].mean() - change[~mask].mean()

    G, H = ([rng.choice(b, size, replace=False) for _ in range(4)] for _ in range(2))
    after_G = [first.change(rows[1][g]) for g in G]
    after_H = [second.change(rows[0][h]) for h in H]
    planned = scale * b * b * np.array([[contrast(u, h) * contrast(v, g)
                                         for h, v in zip(H, after_H, strict=True)]
                                        for g, u in zip(G, after_G, strict=True)])
    return [D, exact, reading, planned[0, 0], planned.mean()]


def check_deletions() -> None:
    """The closed forms of :class:`Fold` against refits."""
    rng = np.random.default_rng(0)
    X, y = rng.standard_normal((50, 5)), rng.standard_normal(50)
    fold, source = Fold(X, y, np.arange(10)), np.arange(10, 20)

    def losses(removed):
        keep = np.setdiff1d(np.arange(10, 50), removed)
        w = np.linalg.solve(X[keep].T @ X[keep] + 40 * PENALTY * np.eye(5), X[keep].T @ y[keep])
        return (y[:10] - X[:10] @ w) ** 2

    np.testing.assert_allclose(fold.change(source[:3]), losses([]) - losses(source[:3]))
    d = np.stack([losses([]) - losses([j]) for j in source], axis=1)
    np.testing.assert_allclose(fold.table(source), (d - d.mean(axis=0)) * 10 / 9, atol=1e-12)


def summarize(n: int, x: np.ndarray, rng) -> dict:
    D, exact = x[:, 0], x[:, 1]
    row = {"n": n, "replicates": len(x), "exact_ratio": exact.mean() / D.mean()}
    for name, reading in zip(METHODS, x[:, 2:].T, strict=True):
        miss = np.abs(reading - exact)
        again = np.median(miss[rng.integers(len(miss), size=(200, len(miss)))], axis=1)
        row[f"error_{name}"] = np.median(miss) / exact.mean()
        row[f"se_{name}"] = again.std(ddof=1) / exact.mean()
        row[f"mean_{name}"] = reading.mean() / exact.mean()
    return row


def draw(rows):
    looks = {"planned_2": (GREY, "o", (0, (4, 1.8)), GREY),
             "planned_8": ("#8F8F8F", "^", (0, (1.2, 1.3)), "white"),
             "sequential_2": (OURS, "s", "-", OURS)}

    def panel(sheet):
        ax = sheet.box(0.58, 0.40, 2.55, 1.40, xscale="log")
        n = [r["n"] for r in rows]
        for name, (colour, marker, style, face) in looks.items():
            error, se = ([100 * r[f"{k}_{name}"] for r in rows] for k in ("error", "se"))
            ax.errorbar(n, error, yerr=[2 * v for v in se], color=colour, marker=marker, ls=style,
                        mfc=face, mec=colour if face == "white" else "white", ms=4.4, lw=1.4,
                        mew=1.0 if face == "white" else 0.5, elinewidth=0.8, clip_on=False)
        ax.set_xlim(0.86 * n[0], 1.16 * n[-1])
        ax.set_ylim(0, max(108, *(110 * r["error_planned_2"] for r in rows)))
        ax.minorticks_off()
        ax.set_xticks(n, [sheet.text(f"{v:,}".replace(",", "{,}")) for v in n])
        sheet.percent(ax.yaxis, [0, 25, 50, 75, 100])
        ax.set_xlabel("sample size $n$", labelpad=2.5)
        ax.set_ylabel(r"median error of $\widehat C$", labelpad=3, fontsize=8.5)
        last, words = rows[-1], {"ha": "right", "va": "bottom", "fontsize": 8}
        ax.text(1.1 * n[-1], 100 * last["error_planned_2"] + 5, "two extra fits, planned",
                color=GREY, **words)
        ax.text(1.1 * n[-1], 100 * last["error_planned_8"] + 5, "eight, planned", color=GREY,
                **words)
        ax.text(0.9 * n[0], 100 * rows[0]["error_sequential_2"] + 6,
                "two, the second chosen after the first", color=OURS,
                **{**words, "ha": "left"})

    return panel


def main(argv=None) -> int:
    args, start = arguments(__doc__, argv), time.time()
    check_deletions()
    counts = {250: 400, 500: 300, 1000: 200} if args.smoke else FULL
    rows = []
    for n, count in counts.items():
        x = replicate(one, n, args.seed, args.replicates or count, args.jobs)
        rows.append(summarize(n, x, np.random.default_rng(args.seed)))
    show(rows, {"n": "5d", "replicates": "5d", "exact_ratio": "6.3f",
                **{f"{k}_{m}": "7.3f" for k in ("error", "mean") for m in METHODS}})
    finish(args.out / "figA_echo.csv", rows, start)
    render(args.out / "figA_echo.pdf", draw(rows), height=1.92, width=3.25)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
