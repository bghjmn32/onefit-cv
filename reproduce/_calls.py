"""Rules, scoring and stored comparisons shared by the scripts of the paper's figures and tables.

A comparison has an estimate of loss(A) minus loss(B), a reference value ``target`` of the same
difference with its standard error, the variance ``within`` a fold (D) and the ``reading`` of the
one more fit (Q = K G).  Every interval is ``estimate +- half length``; a rule calls a learner
better if its interval does not contain zero.
"""

from __future__ import annotations

import csv
import hashlib
import math
import sys
from pathlib import Path

import numpy as np

if __package__ in (None, ""):  # imported by a script that was started as a file
    sys.path[:0] = [str(Path(__file__).resolve().parents[1] / name) for name in ("", "src")]

from cvtrace.core import mu_bound

FROZEN = Path(__file__).resolve().parent / "frozen"
#: the files that the scripts read; every file is checked before it is used
SHA256 = {
    "paired_decisions.npz": "b6f9ac0d5114697104fb26e19fef9174abf111f92a617ed0112684fce3fe30a3",
    "seven_pairs_and_f4.npz": "ac29f6397f4d6342e7e42a7f521b869c3f4047961cf8a0e61540a85d2bb63811",
    "sparse_synthetic.npz": "9782803818ef6bf7ffa8ed52b696312bf7384ac52a28e19a314e8dfd230c2d88",
    "nested_cv_1400.csv": "090441b849d5ffcf1c10154cff0bd301ac55a7481a45fbb16f70963ab4e8458b",
    "nested_cv_timing.csv": "1a96d0ffb6eb18fe5e884b45b93f1f880ffc2d1c7792bf039d5e59b5fbb4349f",
    "nested_cv_timing_pertrial.csv": (
        "729db8626db36bdfc3872b24cad8473388e045028fecd01ecea2a2f55f3259cf"
    ),
    "confirm96_settings.csv": "5969c049224f6a9413141a01b28c5910a067a9cee0e3ff211a49ff9f513ea901",
}

Z = 1.959963984540054  # two-sided 95%
Z_ONE = 1.6448536269514722  # one-sided 5%
CRITICAL = 2.05
#: The paper defines the fixed multiple as sqrt(1 + K / (K - 1)) and uses it with three decimals in
#: its tables: 1.453 for 1.45297.  All digits would move a few of the 200,000 calls of Table 1C.
FIXED = {5: 1.500, 10: 1.453}


def frozen(name: str) -> Path:
    """Path of a stored file, after a check of its SHA-256."""
    path = FROZEN / name
    found = hashlib.sha256(path.read_bytes()).hexdigest()
    if found != SHA256[name]:
        raise ValueError(f"{name} is not the stored file: SHA-256 {found}")
    return path


def arrays(name: str) -> dict[str, np.ndarray]:
    with np.load(frozen(name), allow_pickle=False) as z:
        return {key: z[key] for key in z.files}


def table(name: str) -> list[dict[str, str]]:
    with open(frozen(name), encoding="ascii", newline="") as lines:
        return list(csv.DictReader(lines))


def columns(rows: list[dict[str, str]], names) -> dict[str, np.ndarray]:
    return {name: np.array([float(row[name]) for row in rows]) for name in names}


def guarantee(folds: int, per_fold: int) -> float:
    """sqrt(1 + mu): the table-only multiple with the same guarantee as OneFit."""
    return math.sqrt(1 + mu_bound(int(folds), int(per_fold)))


def factors(folds, rows) -> tuple[np.ndarray, np.ndarray]:
    """For every comparison the multiple with the guarantee and the fixed multiple."""
    pairs, which = np.unique(np.stack([folds, rows], 1), axis=0, return_inverse=True)
    which = which.ravel()
    return (
        np.array([guarantee(k, n // k) for k, n in pairs])[which],
        np.array([FIXED[int(k)] for k, _ in pairs])[which],
    )


def score(estimate, half, target, target_error=0.0) -> dict[str, np.ndarray]:
    """Calls of one rule.  ``right`` needs the sign of the target and a target that is more than two
    of its standard errors away from zero; every other call is ``wrong``.  ``sign_right`` and
    ``sign_wrong`` look at the sign alone.  ``miss``: the target is outside the interval."""
    call = np.where(estimate - half > 0, 1, np.where(estimate + half < 0, -1, 0))
    same = (call != 0) & (np.sign(target) == call)
    right = same & (np.abs(target) > 2 * np.asarray(target_error))
    return {
        "call": call,
        "right": right,
        "wrong": (call != 0) & ~right,
        "sign_right": same,
        "sign_wrong": (call != 0) & ~same,
        "miss": (target < estimate - half) | (target > estimate + half),
    }


def count(
    scored: dict[str, np.ndarray], at=slice(None), names=("right", "wrong")
) -> tuple[int, ...]:
    return tuple(int(scored[name][at].sum()) for name in names)


def wilson(k: int, n: int) -> tuple[float, float]:
    """95% interval of Wilson for k out of n, in percent."""
    p, w = k / n, Z * Z / n
    middle = (p + w / 2) / (1 + w)
    half = Z * math.sqrt(p * (1 - p) / n + w / (4 * n)) / (1 + w)
    return 100 * (middle - half), 100 * (middle + half)


def stratified_bootstrap(values, strata, draw, resamples=40_000, seed=20261225) -> np.ndarray:
    """Totals of the columns of ``values`` after resampling whole draws within every stratum.

    The comparisons of one draw share their rows, so they stay together, and so do all columns."""
    generator = np.random.default_rng(seed)
    total = np.zeros((resamples, values.shape[1]))
    for stratum in dict.fromkeys(strata):
        at = strata == stratum
        draws, where = np.unique(draw[at], return_inverse=True)
        sums = np.stack([np.bincount(where, column, len(draws)) for column in values[at].T], 1)
        for start in range(0, resamples, 4000):
            size = min(4000, resamples - start)
            weights = generator.multinomial(len(draws), np.full(len(draws), 1 / len(draws)), size)
            total[start : start + size] += weights @ sums
    return total


def pool_bootstrap(change, cell, pool, resamples=20_000, seed=20261225) -> tuple[float, float]:
    """95% interval of the total after resampling whole pools of settings.

    The generator first resamples the comparisons within every setting.  Those totals belong to a
    question that the paper does not ask, and are drawn only to reach the same random numbers."""
    generator = np.random.default_rng(seed)
    for setting in np.unique(cell):
        _, times = np.unique(change[cell == setting], return_counts=True)
        generator.multinomial(times.sum(), times / times.sum(), size=resamples)
    sums = np.array([change[pool == name].sum() for name in np.unique(pool)])
    totals = (
        generator.multinomial(len(sums), np.full(len(sums), 1 / len(sums)), size=resamples) @ sums
    )
    return tuple(float(end) for end in np.percentile(totals, [2.5, 97.5]))


def pool_interval(sums, level=0.95) -> tuple[float, float]:
    """The limit of ``pool_bootstrap`` for many resamples: all ways to draw the pools with
    replacement are listed with their probabilities, so that nothing depends on random numbers."""
    n = len(sums)
    totals, weights = [], []

    def fill(index, left, total, ways):
        if index == n - 1:
            totals.append(total + left * sums[index])
            weights.append(ways / math.factorial(left))
            return
        for times in range(left + 1):
            fill(index + 1, left - times, total + times * sums[index], ways / math.factorial(times))

    fill(0, n, 0, math.factorial(n))
    order = np.argsort(totals)
    mass = np.cumsum(np.array(weights)[order]) / n**n
    ends = np.searchsorted(mass, [(1 - level) / 2, (1 + level) / 2])
    return tuple(float(np.array(totals)[order][i]) for i in ends)


def per100(k, n, digits=2) -> float:
    """100 k / n, rounded half away from zero as in the tables."""
    scaled = abs(int(k)) * 100 * 10**digits
    return math.copysign((2 * scaled + n) // (2 * n) / 10**digits, k) if k else 0.0


class Checks:
    """Compares what was computed with the numbers of the paper."""

    def __init__(self) -> None:
        self.done, self.failed = 0, 0

    def __call__(self, name: str, found, stated, tolerance: float = 0.0) -> bool:
        if tolerance:
            good = bool(np.allclose(found, stated, rtol=0, atol=tolerance))
        else:
            good = found == stated
        self.done += 1
        self.failed += not good
        print(
            f"  {'ok  ' if good else 'FAIL'} {name}: {found}"
            + ("" if good else f", stated {stated}")
        )
        return good

    def finish(self) -> int:
        print(
            f"{'FAIL' if self.failed else 'PASS'}: {self.done - self.failed} of {self.done} checks "
            "agree with the stated numbers"
        )
        return 1 if self.failed else 0
