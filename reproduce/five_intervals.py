"""Five intervals for the difference of two learners, on the data that ``five_intervals.md`` names.

    python -m reproduce.five_intervals                    three comparisons, about three minutes
    python -m reproduce.five_intervals --full --jobs 16   100,000 data sets, 10,000 for nested

The setting, the formulas and the sources are in ``reproduce/five_intervals.md``.  A model is fitted
from the matrices ``X'X`` and ``X'y`` of its training rows, which are sums over folds, so that the
11,400 fits of nested cross-validation take less than a second.
"""

from __future__ import annotations

import sys
import time
from math import sqrt
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, coverage, finish, replicate, show  # isort: skip

import numpy as np
from scipy.stats import norm
from scipy.stats import t as student

from cvtrace import planned_fold, swap_bar
from cvtrace.onefit import ONEFIT_CRITICAL

ROWS, FOLDS, SIZE = 1000, 10, 100  # rows, folds, rows in a fold
BETA = np.array([3.0, 1, -5, 3, 0, 0, 0, 0, 0, 0])
NOISE = 10.0
Z = norm.ppf(0.975)
SPLITS = 200  # random splits of nested cross-validation
FITS = {"conventional": 10, "two intervals": 10, "10 x 10, corrected t": 100,
        "nested": SPLITS * 55 + SPLITS // 5 * 10, "one more fit": 11}


# ------------------------------------------------------------------------------------- learners
# ``penalty`` holds the penalties to compare along a first axis that the matrices do not have.
def solve(gram, moment):
    moment = np.broadcast_to(moment, gram.shape[:-1])  # numpy 1 needs as many axes as in ``gram``
    return np.linalg.solve(gram, moment[..., None])[..., 0]


def shrink(value, threshold):
    return np.sign(value) * np.maximum(np.abs(value) - threshold, 0)


def soft(gram, moment, rows, penalty):
    """Least squares, then every coefficient moved towards zero by ``penalty / rows``."""
    return shrink(solve(gram, moment), penalty / rows)


def lasso(gram, moment, rows, penalty):
    """The minimiser of ``|y - Xb|**2 / (2 rows) + penalty / rows * |b|_1``.

    Guess the signs, zero included, solve for the coefficients that are not zero, and guess again.
    Signs that repeat themselves satisfy the conditions for the minimum.
    """
    scale, eye = np.einsum("...jj->...j", gram), np.eye(gram.shape[-1], dtype=bool)
    signs = np.sign(shrink(moment, penalty))
    for _ in range(100):
        active = signs != 0
        both = active[..., None] & active[..., None, :]
        beta = solve(np.where(both, gram, eye), np.where(active, moment - penalty * signs, 0.0))
        rest = moment - (gram @ beta[..., None])[..., 0]
        before, signs = signs, np.sign(shrink(rest + scale * beta, penalty))
        if np.array_equal(signs, before):
            return beta
    raise RuntimeError("the signs of the lasso did not settle")


def ridge(gram, moment, rows, penalty):
    """The minimiser of ``|y - Xb|**2 + penalty * |b|**2``."""
    return solve(gram + penalty[..., None] * np.eye(gram.shape[-1]), moment)


LEARNERS = {"soft threshold": soft, "lasso": lasso, "ridge": ridge}


def two_models(learner, gram, moment, rows):
    """Coefficients for the penalties ``sqrt(rows)`` and ``sqrt(rows) + 1``, along a first axis."""
    penalty = np.reshape([sqrt(rows), sqrt(rows) + 1], (2, *[1] * moment.ndim))
    return learner(gram, moment, rows, penalty)


def true_difference(beta):
    """Expected loss on a new row under the first model minus that under the second one."""
    error = np.square(beta - BETA).sum(axis=-1)
    return error[0] - error[1]


# ------------------------------------------------------------------------------ data and folds
def draw(rng):
    X = rng.normal(size=(ROWS, len(BETA)))
    return X, X @ BETA + NOISE * rng.normal(size=ROWS)


def by_fold(X, y, order):
    """Rows by fold, and the matrices ``X'X`` and ``X'y`` of every fold, for one order or more."""
    X = X[order].reshape(*order.shape[:-1], FOLDS, SIZE, len(BETA))
    y, turned = y[order].reshape(X.shape[:-1]), X.swapaxes(-1, -2)
    return X, y, turned @ X, (turned @ y[..., None])[..., 0]


def fold_models(learner, gram, moment):
    """Coefficients without every fold in turn, shape ``(2, ..., folds, features)``."""
    return two_models(learner, gram.sum(axis=-3, keepdims=True) - gram,
                      moment.sum(axis=-2, keepdims=True) - moment, ROWS - SIZE)


def cross_validate(learner, X, y, gram, moment):
    """Losses of both learners, shape ``(2, ..., folds, rows)``, and the mean true difference."""
    beta = fold_models(learner, gram, moment)
    return (y - (X @ beta[..., None])[..., 0]) ** 2, true_difference(beta).mean(axis=-1)


def shuffles(rng, count):
    return np.array([rng.permutation(ROWS) for _ in range(count)])


# ------------------------------------------------------------------------------- the intervals
def four(name, rng):
    """All but nested cross-validation: estimate, target and half length of every interval."""
    learner, (X, y) = LEARNERS[name], draw(rng)
    X_fold, y_fold, gram, moment = by_fold(X, y, np.arange(ROWS))
    loss, target = cross_validate(learner, X_fold, y_fold, gram, moment)
    d = loss[0] - loss[1]
    usual = Z * sqrt(d.var(axis=1, ddof=1).mean() / ROWS)

    # An interval at level 97.5% for each learner, and the difference of their ends.
    within = loss.var(axis=2, ddof=1).mean(axis=1)
    apart = norm.ppf(1 - 0.05 / 4) * np.sqrt(within / ROWS).sum()

    # Ten rounds of ten folds, Student's t with the correction for overlapping training sets.
    again, _ = cross_validate(learner, *by_fold(X, y, shuffles(rng, 9)))
    means = np.append(d.mean(axis=1), (again[0] - again[1]).mean(axis=-1))
    repeated = student.ppf(0.975, 99) * sqrt((1 / 100 + 1 / 9) * means.var(ddof=1))

    # One more fit of each learner, with the functions of the package.
    fold = np.repeat(np.arange(FOLDS), SIZE)
    new = np.isin(np.arange(ROWS), planned_fold(fold, seed=int(rng.integers(2**32))))
    beta = two_models(learner, gram.sum(axis=0) - X[new].T @ X[new],
                      moment.sum(axis=0) - X[new].T @ y[new], ROWS - SIZE)
    loss = (y - beta @ X.T) ** 2
    bar = swap_bar(np.stack([d.ravel(), loss[0] - loss[1]]),
                   np.stack([fold, np.where(new, 0, -1)]), method="bound",
                   level=2 * norm.cdf(ONEFIT_CRITICAL) - 1)
    return [d.mean(), target, usual, apart, means.mean(), repeated, bar["half"]]


def nested_moments(learner, X, y, orders):
    """What nested cross-validation keeps of its fits, for one split into folds per order.

    Returns the mean and the standard deviation of ``d`` over the rows of the inner folds, the
    estimated mean squared error, the mean of ``d`` over the outer folds, and the target of the
    first split.
    """
    p, q = np.triu_indices(FOLDS, 1)
    total, square, outside, gaps, target = 0.0, 0.0, 0.0, [], None
    for start in range(0, len(orders), 20):
        X_fold, y_fold, gram, moment = by_fold(X, y, orders[start:start + 20])
        # beta[:, s, i, j] is trained without the folds i and j, and without i alone if i == j.
        beta = np.empty((2, len(X_fold), FOLDS, FOLDS, len(BETA)))
        beta[:, :, p, q] = beta[:, :, q, p] = two_models(
            learner, gram.sum(axis=1, keepdims=True) - gram[:, p] - gram[:, q],
            moment.sum(axis=1, keepdims=True) - moment[:, p] - moment[:, q], ROWS - 2 * SIZE)
        alone = fold_models(learner, gram, moment)
        beta[:, :, range(FOLDS), range(FOLDS)] = alone
        if start == 0:
            target = true_difference(alone[:, 0]).mean()
        loss = (y_fold[..., None] - X_fold @ beta.swapaxes(-1, -2)) ** 2
        d = loss[0] - loss[1]  # row r of fold i under the model without i and j: d[s, i, r, j]
        outer = np.einsum("siri->sir", d)
        inner = (d.sum(axis=(1, 2)) - outer.sum(axis=2)) / ((FOLDS - 1) * SIZE)
        gaps.append((inner - outer.mean(axis=2)) ** 2 - outer.var(axis=2, ddof=1) / SIZE)
        total += d.sum() - outer.sum()
        square += np.square(d).sum() - np.square(outer).sum()
        outside += outer.sum()
    count = len(orders) * FOLDS * (FOLDS - 1) * SIZE
    mean = total / count
    spread = sqrt((square - count * mean**2) / (count - 1))
    return mean, spread, np.concatenate(gaps).mean(), outside / (len(orders) * ROWS), target


def nested(name, rng, splits=SPLITS):
    """Nested cross-validation (arXiv:2104.00673), with the difference of two losses as the loss."""
    learner, (X, y) = LEARNERS[name], draw(rng)
    orders = np.vstack([np.arange(ROWS), shuffles(rng, splits - 1)])
    mean, spread, mse, _, target = nested_moments(learner, X, y, orders)
    ratio = sqrt(max(0.0, mse)) / (spread / sqrt(ROWS - SIZE))
    # Ordinary cross-validation on other splits, to estimate the bias.
    loss, _ = cross_validate(learner, *by_fold(X, y, shuffles(rng, splits // 5)))
    centre = mean - (mean - (loss[0] - loss[1]).mean()) * (1 + ((FOLDS - 2) / FOLDS) ** 1.5)
    return [centre, target, Z * spread / sqrt(ROWS) * min(max(ratio, 1.0), sqrt(FOLDS))]


# ------------------------------------------------------------------------------------ the table
def compare(name, count, seed, jobs=1) -> list[dict]:
    """One row per interval, from ``count`` data sets and a tenth of them for nested."""
    a = replicate(four, name, seed, count, jobs)
    b = replicate(nested, name, seed, max(2, count // 10), jobs)
    estimate, target = a[:, 0], a[:, 1]
    ideal = Z * np.std(estimate - target, ddof=1)
    found = {"conventional": (estimate, target, a[:, 2]),
             "two intervals": (estimate, target, a[:, 3]),
             "10 x 10, corrected t": (a[:, 4], target, a[:, 5]),
             "nested": tuple(b.T),
             "one more fit": (estimate, target, a[:, 6])}
    rows = []
    for method, (centre, truth, half) in found.items():
        share, error = coverage(centre, truth, half)
        length = half.mean() / ideal
        spread = sqrt((half.std(ddof=1) / half.mean()) ** 2 / len(half) + 1 / (2 * count))
        rows.append({"learner": name, "interval": method, "fits": FITS[method],
                     "data_sets": len(half), "coverage": 100 * share, "error": 100 * error,
                     "length": length, "length_error": length * spread})
    return rows


def main(argv=None) -> list[dict]:
    args, start = arguments(__doc__, argv), time.time()
    count = args.replicates or (2000 if args.smoke else 100_000)
    rows = []
    for name in LEARNERS:
        rows += compare(name, count, args.seed, args.jobs)
    show(rows, {"learner": "<14s", "interval": "<20s", "fits": "6d", "data_sets": "9d",
                "coverage": "8.2f", "error": "5.2f", "length": "8.3f", "length_error": "12.3f"})
    finish(args.out / "five_intervals.csv", rows, start)
    return rows


if __name__ == "__main__":
    main()
