"""Supplementary figure: the coverage that the conventional error bar loses lies on one curve.

For ridge regression, let v be the average sum of squared prediction weights over the test rows and
u = v / (K - 1 + v). The missing variance divided by (K - 1) R^2 is close to 4 u (1 - u)^2, whatever
the features, the signal, the penalty and the sample size. u needs no labels. Adding the curve to
the within-fold variance corrects most of the interval. For normal noise the within-fold variance
is 2 R^2, so the conventional 95% interval covers with probability
2 Phi(1.96 / sqrt(1 + (K - 1) g(u))) - 1, where g(u) = 2 u (1 - u)^2: the theory line.

    python -m reproduce.fig2_one_number_curve --smoke
    python -m reproduce.fig2_one_number_curve --full --jobs 16 --download

``--full`` covers nine Gaussian populations, whose risks are exact, and public tables with linear,
Gaussian and Laplace kernels, whose risks are measured on up to 5,000 cases left out.
"""

from __future__ import annotations

import sys
import time
import zlib
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import Z, arguments, coverage, finish, replicate, show  # isort: skip

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

from reproduce._figures import (
    CONVENTIONAL,
    CONVENTIONAL_LIGHT,
    CONVENTIONAL_TEXT,
    INK,
    NOMINAL,
    OURS,
    OURS_LIGHT,
    WIDTH,
    render,
    stack,
)
from reproduce._linear import (
    check_against_package,
    clipped,
    components,
    deletion_table,
    linear_cv,
    one_number,
    spread,
)

SHARES = (0.0, 0.05, 0.12, 0.22, 0.35, 0.5, 0.65, 0.8)  # target share of training rows used up
NAMES = ("within-fold", "one number", "full trace")
HELD_OUT = 5000
TABLES = ("adult", "bank_marketing", "bike_sharing", "blog_feedback", "communities_crime",
          "crop_mapping", "give_me_some_credit", "har", "higgs", "higgs_quadratic", "mnist",
          "newsgroups", "power_plant", "spambase", "superconductivity", "taiwan_credit",
          "wine_quality")
KERNEL_TABLES = ("bike_sharing", "communities_crime", "har", "higgs", "superconductivity",
                 "wine_quality")


@dataclass(frozen=True)
class Setting:
    data: str
    n: int
    K: int
    share: float  # 0 means a penalty that is zero for practical purposes
    kernel: str = "linear"
    download: bool = False


# ---------------------------------------------------------------------------- populations
def _decay(d, power):
    return np.arange(1.0, d + 1) ** -power


def _signal(d, kind):
    beta = np.zeros(d)
    if kind == "top":
        beta[0] = 3
    elif kind == "tail":
        beta[-d // 4 :] = 2
    elif kind == "dense":
        beta = np.random.default_rng(3).standard_normal(d) / np.sqrt(d) * 3
    return beta


@lru_cache(maxsize=1)
def gaussian_populations() -> dict:
    """Eigenvalues of the feature covariance, coefficients, and noise standard deviation."""
    two = np.r_[np.full(20, 10.0), np.full(400, 0.1)]
    return {
        "identity_80": (np.ones(80), _signal(80, "dense"), 1.0),
        "identity_320": (np.ones(320), _signal(320, "dense"), 1.0),
        "identity_1000": (np.ones(1000), _signal(1000, "dense"), 0.5),
        "decay_1": (_decay(600, 1), _signal(600, "dense"), 0.3),
        "decay_1_tail": (_decay(600, 1), _signal(600, "tail"), 0.1),
        "decay_half": (_decay(500, 0.5), _signal(500, "top"), 1.0),
        "decay_2": (_decay(300, 2), _signal(300, "dense"), 0.1),
        "two_levels": (two, _signal(420, "dense"), 0.5),
        "no_signal": (_decay(400, 0.7), _signal(400, "none"), 1.0),
    }


@lru_cache(maxsize=2)
def _table(name, download):
    from reproduce.datasets import load

    data = load(name, download=download)
    pick = np.random.default_rng(0).permutation(len(data))[:20_000]
    X = np.clip(data.rows(np.sort(pick)), -4, 4)
    X = X[:, X.std(axis=0) > 1e-3]
    y = data.y[np.sort(pick)]
    return X - X.mean(axis=0), (y - y.mean()) / y.std()


def _gram(kernel, A, B, scale):
    if kernel == "linear":
        return A @ B.T
    if kernel == "gaussian":
        squared = np.maximum((A**2).sum(1)[:, None] + (B**2).sum(1) - 2 * A @ B.T, 0)
        return np.exp(-squared / (2 * scale**2))
    from scipy.spatial.distance import cdist

    return np.exp(-cdist(A, B, "cityblock") / scale)


@lru_cache(maxsize=64)
def _scale(name, kernel, download):
    """Median distance between 500 rows of the pool."""
    from scipy.spatial.distance import pdist

    if kernel == "linear":
        return 1.0
    X = _table(name, download)[0]
    return float(np.median(pdist(X[:500], "euclidean" if kernel == "gaussian" else "cityblock")))


@lru_cache(maxsize=512)
def _penalty(setting: Setting) -> float:
    """Total penalty at which the fits use up ``share`` of the training rows, on average."""
    L = setting.n - setting.n // setting.K
    populations = gaussian_populations()
    if setting.data in populations:
        s = populations[setting.data][0] * L
        full = 1e-5 * s.max() / L
        if setting.share == 0:
            return full

        def used(penalty):  # share of the rows, from the large-sample equation
            theta = brentq(lambda t: t + (t * s / (t * s + penalty)).sum() / L - 1, 1e-12, 1)
            return 1 - theta
    else:
        X, _ = _table(setting.data, setting.download)
        A = X[np.random.default_rng(1).choice(len(X), L, replace=False)]
        scale = _scale(setting.data, setting.kernel, setting.download)
        s = np.maximum(np.linalg.eigvalsh(_gram(setting.kernel, A, A, scale)), 0)
        full = 1e-6 * s.max()
        if setting.share == 0:
            return full

        def used(penalty):
            return (s / (s + penalty)).sum() / L
    most = used(full)
    if setting.share >= most:
        return full
    return float(np.exp(brentq(lambda v: used(np.exp(v)) - setting.share, np.log(full),
                               np.log(1e8 * s.max()))))


# ---------------------------------------------------------------------------- one data set
def one(setting: Setting, rng) -> list[float]:
    """Estimate, average fitted risk, D, C, u, mean squared fold risk, evaluation noise."""
    n, K = setting.n, setting.K
    populations = gaussian_populations()
    penalty = _penalty(setting)
    if setting.data in populations:
        s, beta, noise = populations[setting.data]
        X = rng.standard_normal((n, len(s))) * np.sqrt(s)
        cv = linear_cv(X @ beta + noise * rng.standard_normal(n), K, penalty, X=X)
        risks = noise**2 + ((cv.coef - beta) ** 2 * s).sum(axis=1)
        extra = 0.0
    else:
        X, y = _table(setting.data, setting.download)
        rows = rng.choice(len(y), min(n + HELD_OUT, len(y)), replace=False)
        train, rest = rows[:n], rows[n:]
        scale = _scale(setting.data, setting.kernel, setting.download)
        A = X[train]
        gram = _gram(setting.kernel, A, A, scale)
        if setting.kernel == "linear" and A.shape[1] <= n - n // K:
            cv = linear_cv(y[train], K, penalty, X=A)
            predicted = cv.coef @ X[rest].T
        else:
            cv = linear_cv(y[train], K, penalty, gram=gram)
            predicted = cv.dual @ _gram(setting.kernel, A, X[rest], scale)
        losses = (y[rest] - predicted) ** 2
        risks = losses.mean(axis=1)
        extra = n * losses.mean(axis=0).var(ddof=1) / len(rest)
    D, C = components(cv.residual**2, deletion_table(cv), K)
    return [np.mean(cv.residual**2), risks.mean(), D, C, spread(cv, K), (risks**2).mean(), extra]


def summarize(setting: Setting, x: np.ndarray) -> dict:
    n, K = setting.n, setting.K
    estimate, risk, D, C, u, risk2, extra = x.T
    truth = n * np.mean((estimate - risk) ** 2) - extra.mean()  # without the evaluation noise
    missing = (truth - D.mean()) / ((K - 1) * risk2.mean())
    row = {"data": setting.data, "kernel": setting.kernel, "n": n, "K": K, "share": setting.share,
           "replicates": len(x), "u": u.mean(), "missing": missing,
           "curve": 4 * u.mean() * (1 - u.mean()) ** 2, "true_variance": truth}
    one = [one_number(*v, K) for v in zip(D, estimate, u, strict=True)]
    full = [clipped(d, c, n, K) for d, c in zip(D, C, strict=True)]
    for name, V in zip(NAMES, (D, np.array(one), np.array(full)), strict=True):
        key = name.replace("-", "_").replace(" ", "_")
        half = Z * np.sqrt((V + extra) / n)
        row[f"coverage_{key}"], row[f"mcse_{key}"] = coverage(estimate, risk, half)
        row[f"variance_ratio_{key}"] = V.mean() / truth
    return row


def settings(args) -> list[Setting]:
    if args.smoke:
        return [Setting(d, 120, K, s) for d in ("identity_80", "decay_1") for K in (5, 10)
                for s in (0.0, 0.12, 0.35)]
    grid = [Setting(d, n, K, s) for d in gaussian_populations() for n in (120, 240)
            for K in (5, 10) for s in SHARES]
    if args.synthetic_only:
        return grid
    grid += [Setting(d, n, K, s, "linear", args.download) for d in TABLES for n in (100, 200)
             for K in (5, 10) for s in SHARES]
    grid += [Setting(d, 200, K, s, kernel, args.download) for d in KERNEL_TABLES
             for kernel in ("gaussian", "laplace") for K in (5, 10) for s in SHARES]
    return grid


def bands(u, y, least=15):
    """Median u and the 10%, 50% and 90% points of ``y`` in four bins per decade of u.

    A bin with fewer than ``least`` cells is merged with its neighbour. None with few cells.
    """
    if len(u) < 3 * least:
        return None
    rank, out, group = np.argsort(u), [], []
    edge = np.floor(4 * np.log10(u[rank]))
    for i, index in enumerate(rank):
        group.append(index)
        last = i + 1 == len(rank)
        if last or (len(group) >= least and edge[i + 1] > edge[i]):
            if last and len(group) < least and out:
                group = out.pop() + group
            out.append(group)
            group = []
    return np.array([(np.median(u[g]), *np.quantile(y[g], (0.1, 0.5, 0.9))) for g in out])


def draw(rows):
    """Coverage against u for five and ten folds, and the estimated over the true variance."""
    looks = (("within_fold", CONVENTIONAL, "o", 2.1), ("one_number", OURS, "s", 1.9))
    few = len(rows) < 100
    span = [r["u"] for r in rows]
    limits = (min(6e-4, 0.8 * min(span)), max(0.8, 1.05 * max(span)))
    lowest = min(100 * r[f"coverage_{key}"] for r in rows for key, *_ in looks)
    bottom = min(66.5, lowest - 2)

    def coverage_panel(sheet, x, K, title):
        ax = sheet.box(x, 0.46, 2.04, 1.70, xscale="log", xlim=limits, ylim=(bottom, 101))
        ax.axhline(95, **NOMINAL)
        part = [r for r in rows if r["K"] == K]
        u = np.array([r["u"] for r in part])
        for key, colour, marker, size in looks:
            y = np.array([100 * r[f"coverage_{key}"] for r in part])
            ax.plot(u, y, marker, ms=2 * size if few else size, color=colour, mew=0,
                    alpha=0.8 if few else 0.22, zorder=2)
            band = bands(u, y)
            if band is not None:
                ax.fill_between(band[:, 0], band[:, 1], band[:, 3], color=colour, alpha=0.2, lw=0,
                                zorder=3)
                ax.plot(band[:, 0], band[:, 2], color=colour, lw=1.6, marker=marker, ms=3.9,
                        mec="white", mew=0.6, zorder=6)
        t = np.geomspace(*limits, 600)
        factor = 1 + (K - 1) * 2 * t * (1 - t).clip(0) ** 2
        ax.plot(t, 100 * (2 * ndtr(Z / np.sqrt(factor)) - 1), color=INK, lw=1.3, zorder=5)
        ax.set_xticks([0.001, 0.01, 0.1], ["0.001", "0.01", "0.1"])
        sheet.percent(ax.yaxis, [70, 80, 90, 95, 100], labels=K == 5)
        ax.set_title(title)
        return ax

    def panels(sheet):
        first = coverage_panel(sheet, 0.44, 5, "Coverage, five folds")
        second = coverage_panel(sheet, 2.65, 10, "Coverage, ten folds")
        first.text(8.5e-4, 98.4, "ours: one number added", color=OURS, va="center")
        first.text(2.2e-3, 80, "conventional", color=CONVENTIONAL_TEXT, va="center")
        second.text(0.105, 70.6, "theory", ha="right", va="center")
        sheet.put(2.565, 0.09, r"Disagreement between the fold models, $\hat u$", fontsize=9,
                  ha="center")
        ratio = {key: np.array([100 * r[f"variance_ratio_{key}"] for r in rows])
                 for key, *_ in looks}
        low = 25 if few else 5 * np.floor(min(v.min() for v in ratio.values()) / 5)
        high = max(166, *(v.max() + 5 for v in ratio.values()))
        edges = np.arange(min(low, 25), high, 10 if few else 2.5)
        ax = sheet.box(4.91, 0.46, WIDTH - 4.91 - 0.10, 1.70, xlim=(edges[0], edges[-1]))
        top = 0
        for (key, colour, *_), light in zip(looks, (CONVENTIONAL_LIGHT, OURS_LIGHT), strict=True):
            count = np.histogram(ratio[key], edges)[0].astype(float)
            top = max(top, count.max())
            count[count == 0] = np.nan
            ax.stairs(count, edges, fill=True, color=light, lw=0, alpha=0.75)
            ax.stairs(count, edges, color=colour, lw=1.2)
        ax.set_ylim(0, 1.45 * top)
        ax.set_yticks([])
        ax.spines["left"].set_visible(False)
        sheet.percent(ax.xaxis, [50, 100, 150])
        for key, name, colour, x, y, side in (
                ("within_fold", "conventional:", CONVENTIONAL_TEXT, 61, 1.12, "center"),
                ("one_number", "ours:", OURS, 112, 1.12, "left")):
            stack(ax, x, y * top, [name, sheet.text(rf"median {np.median(ratio[key]):.0f}\%")],
                  color=colour, ha=side)
        ax.set_title("Variance estimate")
        sheet.put(4.91 + (WIDTH - 5.01) / 2, 0.09, r"Estimated $\div$ true variance", fontsize=9,
                  ha="center")

    return panels


def main(argv=None) -> int:
    def options(parser):
        parser.add_argument("--synthetic-only", action="store_true", help="skip the public tables")
        parser.add_argument("--download", action="store_true", help="fetch missing data sets")

    args, start = arguments(__doc__, argv, options), time.time()
    print(f"closed form and package agree to {check_against_package():.0e}")
    count = args.replicates or (400 if args.smoke else 2000)
    rows, failures = [], 0
    for setting in settings(args):
        name = f"{setting.data}-{setting.kernel}-{setting.n}-{setting.K}-{setting.share}"
        try:
            x = replicate(one, setting, args.seed + zlib.crc32(name.encode()), count, args.jobs)
        except (OSError, RuntimeError, FileNotFoundError) as error:
            failures += 1
            print(f"FAILED {name}: {type(error).__name__}: {error}", file=sys.stderr)
            continue
        rows.append(summarize(setting, x))
    show(rows, {"data": "<17s", "kernel": "<8s", "n": "4d", "K": "3d", "u": "6.3f",
                "missing": "8.3f", "curve": "7.3f", "coverage_within_fold": "7.3f",
                "coverage_one_number": "7.3f", "coverage_full_trace": "7.3f"})
    if rows:
        mean = {k: np.mean([r[f"coverage_{k}"] for r in rows])
                for k in ("within_fold", "one_number")}
        print(f"average coverage: within-fold {mean['within_fold']:.1%}, "
              f"one number {mean['one_number']:.1%} over {len(rows)} cells")
        finish(args.out / "fig2_one_number_curve.csv", rows, start)
        render(args.out / "fig2_one_number_curve.pdf", draw(rows), height=2.4)
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
