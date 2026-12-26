"""Does one more feature help?  Coverage of paired intervals when the added feature is useless.

Two least-squares models that differ by one feature are scored on the same folds. The part of the
variance that the usual paired interval misses, divided by the part it sees, is close to
(1 - u)^3 (1 + 3 (K - 2) u), with u from the prediction weights of the smaller model.

    python -m reproduce.added_feature --smoke
    python -m reproduce.added_feature --full --jobs 16 --download

``--full`` also adds one column to all columns of a public table, with least squares and with ridge
regression. Every value of the new column is drawn independently, with replacement, from the values
of a randomly chosen column, so it carries no information about the response. The risks are
measured on the cases left out. Tables with a few rows of very high leverage fall below the curve,
and their intervals can be too short. With ``--split-pool`` the cases that supply the new column,
and all preprocessing, are kept apart from the cases that are drawn and evaluated.

A useless feature does raise the risk a little. An interval above zero (``harm``) is therefore
rarely wrong about the direction (``false_harm``, ``wrong_sign``), but its estimate exceeds the
true change by the median factor ``exaggeration``.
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

from reproduce._linear import clipped, components, deletion_table, linear_cv, spread

LEVELS = (0.0, 0.05, 0.1, 1 / 6, 7 / 32, 1 / 3, 0.45, 0.6, 0.8)
TABLES = ("adult", "bank_marketing", "bike_sharing", "blog_feedback", "communities_crime",
          "give_me_some_credit", "higgs", "magic", "magic_quadratic", "power_plant", "spambase",
          "superconductivity", "wine_quality")
HELD_OUT = 5000


@dataclass(frozen=True)
class Setting:
    data: str  # "gaussian" or a key of the registry
    n: int
    K: int
    u: float = 0.0  # Gaussian features only: chooses the size of the smaller model
    effect: float = 0.0  # Gaussian features only: true effect, in units of its standard error
    penalty: float = 0.0  # per training row
    download: bool = False
    split_pool: bool = False

    @property
    def d(self) -> int:
        share = (self.K - 1) * self.u / (1 + (self.K - 2) * self.u)
        return round(share * (self.n - self.n // self.K))


@lru_cache(maxsize=2)
def _table(name, download, split=False):
    """Prepared features and response of the cases that may be drawn, and the donors of values."""
    from reproduce.datasets import load

    data = load(name, download=download)
    pick = np.sort(np.random.default_rng(0).permutation(len(data))[:20_000])
    N = len(pick)
    first = np.arange(N)
    if split:  # up to one fifth of the cases supplies the added values and the preprocessing
        size = min(10_000, max(800, N // 5), N // 2)
        first = np.random.default_rng(1).permutation(N)[:size]
    X, y = data.rows(pick), data.y[pick]
    low, high = np.quantile(X[first], [0.005, 0.995], axis=0)
    X = np.clip(X, low, high)
    X = X[:, X[first].std(axis=0) > 1e-6]
    X = (X - X[first].mean(axis=0)) / X[first].std(axis=0)
    # Leave out columns that the earlier ones explain up to 2% of their variance.
    R = np.abs(np.diag(np.linalg.qr(X[first], mode="r"))) / np.sqrt(len(first))
    X = X[:, R > np.sqrt(0.02)]
    y = (y - y[first].mean()) / y[first].std()
    if not split:
        return X, y, X
    rest = np.setdiff1d(np.arange(N), first)
    return X[rest], y[rest], X[first]


class NotDetermined(RuntimeError):
    """Least squares has no unique solution in almost every sample of a table."""


def _determined(X, K) -> bool:
    """Whether least squares is defined in every fold, and stays defined without any one row."""
    n = len(X)
    for test in np.arange(n).reshape(K, -1):
        Q, R = np.linalg.qr(np.delete(X, test, axis=0))
        size = np.abs(np.diag(R))
        if size.min() < 1e-8 * size.max() or np.einsum("ij,ij->i", Q, Q).max() > 1 - 1e-8:
            return False
    return True


def _draw(s: Setting, rng, attempts: int = 100):
    """Features of all drawn cases and their responses.  The first ``n`` rows are the sample.

    A sample in which least squares is not determined, for example because a column has one value
    only, is drawn again.  The decision uses the features, not the response.
    """
    A, target, donors = _table(s.data, s.download, s.split_pool)
    for _ in range(attempts):
        rows = rng.choice(len(target), min(s.n + HELD_OUT, len(target)), replace=False)
        values = donors[rng.integers(len(donors), size=len(rows)), rng.integers(A.shape[1])]
        X = np.c_[np.ones(len(rows)), A[rows], values]
        if s.penalty or _determined(X[: s.n], s.K):
            return X, target[rows]
    raise NotDetermined(f"no sample of {s.n} rows determines least squares")


def one(s: Setting, rng) -> list[float]:
    """Difference of the estimates and of the average risks, D, C, u, evaluation noise."""
    L, noise = s.n - s.n // s.K, 0.0
    if s.data == "gaussian":
        X = rng.standard_normal((s.n, s.d + 1))
        beta = np.zeros(s.d + 1)
        beta[-1] = s.effect / np.sqrt(L - s.d)
        y = X @ beta + rng.standard_normal(s.n)
    else:
        everything, target = _draw(s, rng)
        X, y = everything[: s.n], target[: s.n]
    small = linear_cv(y, s.K, s.penalty * L, X=X[:, :-1])
    large = linear_cv(y, s.K, s.penalty * L, X=X)
    if s.data == "gaussian":
        risk = ((large.coef - beta) ** 2).sum() - ((small.coef - beta[:-1]) ** 2).sum()
        difference = risk / s.K - beta[-1] ** 2
    else:
        new, label = everything[s.n :], target[s.n :]
        change = ((label - large.coef @ new.T) ** 2 - (label - small.coef @ new[:, :-1].T) ** 2)
        difference = change.mean()
        noise = s.n * change.mean(axis=0).var(ddof=1) / len(label)
    losses = large.residual**2 - small.residual**2
    D, C = components(losses, deletion_table(large) - deletion_table(small), s.K)
    return [losses.mean(), difference, D, C, spread(small, s.K), noise]


def curve(u, K):
    return (1 - u) ** 3 * (1 + 3 * (K - 2) * u)


def summarize(s: Setting, x: np.ndarray) -> dict:
    estimate, truth, D, C, u, noise = x.T
    V = np.array([clipped(a, c, s.n, s.K) for a, c in zip(D, C, strict=True)])
    missing = (s.n * np.mean((estimate - truth) ** 2) - noise.mean()) / D.mean() - 1
    row = {"data": s.data, "n": s.n, "K": s.K, "penalty": s.penalty, "effect": s.effect,
           "u": u.mean(), "replicates": len(x), "missing_share": missing,
           "curve": curve(u.mean(), s.K)}
    for name, variance in (("usual", D), ("cvtrace", V)):
        half = Z * np.sqrt((variance + noise) / s.n)
        row[f"coverage_{name}"], row[f"mcse_{name}"] = coverage(estimate, truth, half)
        harm, wrong = estimate > half, (estimate < -half) & (truth >= 0)
        false_harm = harm & (truth <= 0)
        row[f"direct_{name}"] = coverage(estimate, truth, Z * np.sqrt(variance / s.n))[0]
        row[f"claims_{name}"] = np.mean(np.abs(estimate) > half)
        row[f"harm_{name}"], row[f"false_harm_{name}"] = harm.mean(), false_harm.mean()
        row[f"wrong_sign_{name}"] = np.mean(false_harm | wrong)
        kept = harm & (truth != 0)
        row[f"exaggeration_{name}"] = (np.median(estimate[kept] / truth[kept]) if kept.any()
                                       else np.nan)
        row[f"width_{name}"] = 2 * half.mean()
    row["width_ratio"] = row["width_cvtrace"] / row["width_usual"]
    return row


def settings(args) -> list[Setting]:
    if args.smoke:
        return [Setting("gaussian", 100, K, u) for K in (5, 10) for u in (0.0, 0.1, 1 / 3)]
    grid = [Setting("gaussian", 400, K, u, effect) for K in (5, 10) for u in LEVELS
            for effect in (0.0, 4.0)]
    if not args.synthetic_only:
        grid += [Setting(d, n, K, penalty=p, download=args.download, split_pool=args.split_pool)
                 for d in TABLES
                 for n in (200, 400) for K in (5, 10) for p in (0.0, 0.1)]
    return grid


def _overview(rows: list[dict]) -> None:
    """Means over the public tables; harm and exaggeration for least squares with 400 rows."""
    table = [r for r in rows if r["data"] != "gaussian"]
    lines = []
    for K in (5, 10):
        part = [r for r in table if r["K"] == K]
        plain = [r for r in part if r["n"] == 400 and r["penalty"] == 0]
        if part:
            line = {"K": K, "settings": len(part)}
            line |= {c: np.mean([r[c] for r in part]) for c in ("coverage_usual",
                                                                "coverage_cvtrace")}
            line["width_ratio"] = np.median([r["width_ratio"] for r in part])
            line |= {c: np.mean([r[c] for r in plain]) if plain else np.nan
                     for c in ("harm_usual", "false_harm_usual", "wrong_sign_usual")}
            line["exaggeration_usual"] = (np.median([r["exaggeration_usual"] for r in plain])
                                          if plain else np.nan)
            lines.append(line)
    if lines:
        print("\npublic tables")
        show(lines, {"K": "3d", "settings": "4d", "coverage_usual": "6.3f",
                     "coverage_cvtrace": "6.3f", "width_ratio": "6.2f", "harm_usual": "6.3f",
                     "false_harm_usual": "7.4f", "wrong_sign_usual": "7.4f",
                     "exaggeration_usual": "5.1f"})


def main(argv=None) -> int:
    def options(parser):
        parser.add_argument("--data", nargs="+", choices=("gaussian", *TABLES))
        parser.add_argument("--synthetic-only", action="store_true", help="skip the public tables")
        parser.add_argument("--split-pool", action="store_true",
                            help="take the added values from cases that are never drawn")
        parser.add_argument("--download", action="store_true", help="fetch missing data sets")

    args, start = arguments(__doc__, argv, options), time.time()
    count = args.replicates or (500 if args.smoke else 2000)
    rows, failures = [], 0
    for s in settings(args):
        if args.data and s.data not in args.data:
            continue
        name = f"{s.data}-{s.n}-{s.K}-{s.u:.3f}-{s.effect}-{s.penalty}"
        try:
            if s.data != "gaussian":
                columns = _table(s.data, s.download, s.split_pool)[0].shape[1] + 2
                if not s.penalty and columns > 0.9 * (s.n - s.n // s.K):
                    continue  # least squares needs more rows than columns
            x = replicate(one, s, args.seed + zlib.crc32(name.encode()), count, args.jobs)
        except NotDetermined as error:
            print(f"skipped {name}: {error}")
            continue
        except (OSError, RuntimeError) as error:
            failures += 1
            print(f"FAILED {name}: {type(error).__name__}: {error}", file=sys.stderr)
            continue
        rows.append(summarize(s, x))
        rows[-1]["split_pool"] = int(s.split_pool)
    show(rows, {"data": "<19s", "n": "4d", "K": "3d", "penalty": "4.1f", "effect": "4.0f",
                "u": "6.3f", "missing_share": "6.2f", "curve": "6.2f", "coverage_usual": "6.3f",
                "coverage_cvtrace": "6.3f", "harm_usual": "6.3f", "harm_cvtrace": "6.3f",
                "wrong_sign_usual": "6.3f", "exaggeration_usual": "5.1f", "width_ratio": "6.2f"})
    _overview(rows)
    if rows:
        finish(args.out / "added_feature.csv", rows, start)
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
