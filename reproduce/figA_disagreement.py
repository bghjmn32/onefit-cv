"""Supplementary figure: the disagreement of two fold models caps the widening of the error bar.

Let 1 - delta be the correlation of the centred losses of two fold models at a fresh row. Given
delta, the worst case of the true width over the conventional width is sqrt(1 + phi_K(delta)), where
phi_K is the upper concave envelope of the points (0, 0), (1, 0) and

    (1 - q^m, m q^(m-1)),   q = (K-2)/(K-1),   m = 1, 2, ...

Its peak is 1.64 for five folds and 2.12 for ten. The grey line is ridge regression with normal
noise. The markers are least-squares fits to data without signal: normal noise, labels +-1 with
squared loss, and labels +-1 with 0-1 loss. For these, delta and the risks have a closed form given
the coefficients.

    python -m reproduce.figA_disagreement --smoke
    python -m reproduce.figA_disagreement --full --jobs 8
"""

from __future__ import annotations

import sys
import time
from dataclasses import dataclass
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, finish, replicate, show  # isort: skip

import numpy as np

from reproduce._figures import GREY, INK, NOMINAL, SIMULATED, render, stack
from reproduce._linear import linear_cv

SHARES = (0.03, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8)  # features per training row
LEARNERS = ("normal noise", "+-1 noise", "0-1 loss")


@dataclass(frozen=True)
class Setting:
    learner: str
    K: int
    features: int
    n: int = 200


def envelope(K: int, terms: int = 400) -> tuple[np.ndarray, np.ndarray]:
    """Corner points of ``phi_K``."""
    q, m = (K - 2) / (K - 1), np.arange(1, terms)
    points = sorted([(0.0, 0.0), (1.0, 0.0), *zip(1 - q**m, m * q ** (m - 1), strict=True)])
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            (x0, y0), (x1, y1) = hull[-2:]
            if (y1 - y0) * (x - x0) > (y - y0) * (x1 - x0):
                break
            hull.pop()
        hull.append((x, y))
    x, y = np.array(hull).T
    return x, y


def worst_factor(K: int, delta) -> np.ndarray:
    """Largest true width over conventional width when the disagreement is ``delta``."""
    return np.sqrt(1 + np.interp(delta, *envelope(K)))


def ridge_factor(K: int, delta) -> np.ndarray:
    """The same ratio for ridge regression with normal noise."""
    return np.sqrt(1 + 2 * (K - 1) * (1 - delta) * (1 - np.sqrt(1 - delta)))


def one(s: Setting, rng) -> list[float]:
    """Estimate, average risk, average variance and average covariance of the fresh losses."""
    X = rng.standard_normal((s.n, s.features))
    y = rng.standard_normal(s.n)
    if s.learner != "normal noise":
        y = np.sign(y)
    cv = linear_cv(y, s.K, 0.0, X=X)
    gram = cv.coef @ cv.coef.T  # covariances of the K predictions at a fresh row
    size = np.diag(gram)
    if s.learner == "normal noise":
        losses, risk, covariance = cv.residual**2, 1 + size, 2 * (1 + gram) ** 2
    elif s.learner == "+-1 noise":
        losses, risk, covariance = cv.residual**2, 1 + size, 4 * gram + 2 * gram**2
    else:
        losses, risk = (cv.residual * y > 1).astype(float), np.full(s.K, 0.5)
        correlation = gram / np.sqrt(size[:, None] * size)
        covariance = np.arcsin(np.clip(correlation, -1, 1)) / (2 * np.pi)
    variance = np.trace(covariance) / s.K
    between = (covariance.sum() - s.K * variance) / (s.K * (s.K - 1))
    return [losses.mean(), risk.mean(), variance, between]


def summarize(s: Setting, x: np.ndarray) -> dict:
    estimate, risk, variance, between = x.T
    D = variance.mean()
    error = s.n * (estimate - risk) ** 2
    ratio = error.mean() / D - 1
    delta = 1 - between.mean() / D
    return {"learner": s.learner, "K": s.K, "n": s.n, "features": s.features,
            "replicates": len(x), "delta": delta, "missing": ratio,
            "missing_se": (error - (1 + ratio) * variance).std(ddof=1) / np.sqrt(len(x)) / D,
            "factor": np.sqrt(max(1 + ratio, 0)), "worst_factor": float(worst_factor(s.K, delta)),
            "ridge_factor": float(ridge_factor(s.K, delta))}


def draw(rows):
    looks = {"normal noise": ("o", SIMULATED, 4.6, "least squares, normal noise"),
             "+-1 noise": ("o", "white", 4.4, r"least squares, $\pm 1$ noise"),
             "0-1 loss": ("D", "white", 4.0, "classifiers, 0--1 loss")}

    def panels(sheet):
        x = np.linspace(0, 1, 1001)
        for K, left, words in ((5, 0.42, "Five"), (10, 3.62, "Ten")):
            q = (K - 2) / (K - 1)
            peak = np.sqrt(1 + (K - 1) * q ** (K - 2))
            top = max(2.25, *(1.05 * r["factor"] for r in rows))
            ax = sheet.box(left, 0.46, 2.98, 1.80, xlim=(0, 1), ylim=(1, top))
            ax.fill_between(x, 1, worst_factor(K, x), color="#F1F1F1", lw=0, zorder=0)
            ax.plot(x, worst_factor(K, x), color=INK, lw=1.7, zorder=4)
            ax.plot([1 - q ** (K - 1), 1], [peak, peak], **{**NOMINAL, "color": INK, "lw": 1.2})
            ax.plot(x, ridge_factor(K, x), color=GREY, lw=1.4, zorder=3)
            for learner, (marker, face, size, label) in looks.items():
                part = [r for r in rows if r["K"] == K and r["learner"] == learner]
                if not part:
                    continue
                delta = [r["delta"] for r in part]
                centre, half = (np.array([r[k] for r in part]) for k in ("missing", "missing_se"))
                low, mid, high = (np.sqrt(np.maximum(1 + centre + c * half, 0)) for c in (-2, 0, 2))
                ax.errorbar(delta, mid, yerr=[mid - low, high - mid], fmt="none", ecolor=SIMULATED,
                            elinewidth=0.8, zorder=5)
                ax.plot(delta, mid, marker, ms=size, mfc=face, mec=SIMULATED, mew=1, zorder=6,
                        label=sheet.text(label))
            ax.set_xticks([0, 0.25, 0.5, 0.75, 1], ["0", "0.25", "0.5", "0.75", "1"])
            sheet.percent(ax.yaxis, [1, 1.25, 1.5, 1.75, 2], labels=K == 5, fmt=r"{:g}$\times$")
            ax.set_title(rf"{words} folds: at most {peak:.2f}$\times$ the conventional width")
            if K == 5:
                ax.legend(loc="upper left", bbox_to_anchor=(-0.01, 1.02), handletextpad=0.1,
                          labelspacing=0.3, borderpad=0.2)
                stack(ax, 0.995, peak + 0.045, ["only an upper bound", r"on $\delta$ known"],
                      ha="right")
                ax.text(0.42, 1.64, r"worst case, $\delta$ known", ha="right", va="bottom")
                ax.text(0.805, 1.36, "ridge", ha="right", va="top", color=GREY)
        sheet.put(3.51, 0.09, r"Disagreement between two fold models, $\delta$", fontsize=9,
                  ha="center")

    return panels


def main(argv=None) -> int:
    args, start = arguments(__doc__, argv), time.time()
    count = args.replicates or (400 if args.smoke else 6000)
    shares = SHARES[1::2] if args.smoke else SHARES
    rows = []
    for K in (5, 10):
        for learner in LEARNERS:
            for share in shares:
                s = Setting(learner, K, round(share * (200 - 200 // K)))
                rows.append(summarize(s, replicate(one, s, args.seed, count, args.jobs)))
    show(rows, {"learner": "<12s", "K": "3d", "features": "4d", "delta": "6.3f",
                "missing": "7.3f", "missing_se": "6.3f", "factor": "6.3f", "worst_factor": "6.3f",
                "ridge_factor": "6.3f"})
    above = [r for r in rows if r["missing"] - 2 * r["missing_se"] > r["worst_factor"] ** 2 - 1]
    print(f"{len(above)} of {len(rows)} points exceed the worst case by over two standard errors")
    finish(args.out / "figA_disagreement.csv", rows, start)
    render(args.out / "figA_disagreement.pdf", draw(rows), height=2.52)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
