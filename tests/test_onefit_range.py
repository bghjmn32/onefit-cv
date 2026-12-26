"""For which numbers of rows and folds there is an interval from one more fit, and what it rests on.

Three kinds, by the ``b = n // K`` rows of a fold, for ``n`` rows of which ``N = K b`` are scored.
Below four rows it is an error.  From four rows on there is an interval, and ``D`` plus the reading
is on average not below ``N`` times the variance.  ``balanced`` marks the numbers of rows for which
the new fold takes equally many rows from every old one; the statement about coverage in large
samples asks for this as well.
"""

import warnings
from itertools import product
from math import comb

import numpy as np
import pytest

from cvtrace import planned_fold
from cvtrace.onefit import _interval, onefit_bar


class Counted:
    """Least squares through the origin with a penalty, as a function that counts its fits."""

    def __init__(self):
        self.fits = 0

    def learner(self, penalty):
        def fit(X, y):
            self.fits += 1
            slope = X[:, 0] @ y / (X[:, 0] @ X[:, 0] + penalty)
            return lambda new: slope * new[:, 0]
        return fit

    def bar(self, rows, K, **options):
        rng = np.random.default_rng(rows)
        X = rng.normal(size=(rows, 1))
        y = X[:, 0] + rng.normal(size=rows)
        return onefit_bar(self.learner(0.0), self.learner(5.0), X, y, cv=K,
                          scoring="neg_mean_squared_error", **options)


def cells_of(rows, K, seed=0):
    """How many rows the new fold takes from every old one."""
    b = rows // K
    fold = np.random.default_rng(seed).permutation(np.arange(K * b) % K)
    return np.bincount(fold[planned_fold(fold, seed=seed)], minlength=K)


# ---------------------------------------------------------------------------- number or error
@pytest.mark.parametrize("K", [2, 3, 5, 10])
def test_four_rows_in_a_fold_are_enough_and_fewer_are_refused_before_any_fit(K):
    for rows in range(2, 231):
        run, b = Counted(), rows // K
        if b < 4:
            words = "folds of four rows or more" if b > 1 else "two per fold"
            with pytest.raises(ValueError, match=words):
                run.bar(rows, K)
            assert run.fits == 0
            continue
        with warnings.catch_warnings():
            warnings.simplefilter("error")
            bar = run.bar(rows, K)
        assert run.fits == 2 * (K + 1) and 0 < bar["half"] < np.inf
        assert bar["balanced"] == (rows % K**2 == 0 and rows >= 2 * K**2)


@pytest.mark.parametrize("rows", [2, 3, 4, 10, 100])
def test_leaving_out_one_row_at_a_time_is_refused(rows):
    run = Counted()
    with pytest.raises(ValueError, match=f"cv={rows} needs at least {2 * rows} rows, two per fold"):
        run.bar(rows, rows)
    with pytest.raises(ValueError, match="one size, two rows or more"):
        planned_fold(np.arange(rows))
    assert run.fits == 0


@pytest.mark.parametrize("rows, K, old_folds, sizes, balanced", [
    (100, 10, 5, {2}, False),  # K**2 rows: two from each of five old folds, none from the others
    (25, 5, 2, {2, 3}, False),
    (16, 4, 2, {2}, False),
    (400, 20, 10, {2}, False),
    (40, 10, 2, {2}, False),
    (103, 10, 5, {2}, False),  # three rows train every model
    (190, 10, 9, {2, 3}, False),
    (199, 10, 9, {2, 3}, False),
    (200, 10, 10, {2}, True),
    (203, 10, 10, {2}, False),
    (250, 10, 10, {2, 3}, False),
    (2000, 10, 10, {20}, True),
    (50, 5, 5, {2}, True),
    (120, 5, 5, {4, 5}, False),
    (8, 2, 2, {2}, True),
    (10, 2, 2, {2, 3}, False),
])
def test_where_the_new_fold_takes_its_rows_from(rows, K, old_folds, sizes, balanced):
    for seed in range(5):
        cells = cells_of(rows, K, seed)
        assert np.sum(cells > 0) == old_folds and set(cells[cells > 0]) == sizes
        assert cells.sum() == rows // K
    assert (rows % K == 0 and len(set(cells)) == 1) == balanced
    run = Counted()
    bar = run.bar(rows, K)
    assert bar["balanced"] is balanced
    if balanced:
        assert run.bar(rows, K, method="envelope")["half"] <= bar["half"]
    else:
        with pytest.raises(ValueError, match="method='envelope' needs a number of rows"):
            run.bar(rows, K, method="envelope")


# ---------------------------------------------------------------- the mean over all data sets
def second_moments(held, model, row, order):
    """Second moments of the losses of a learner that adds up products of ``order`` training rows.

    The rows ``z`` are independent fair signs.  The loss of the model trained on ``S`` at the row
    ``z`` is ``z`` times the sum of ``prod(z_a, a in A)`` over all sets ``A`` of ``order`` rows of
    ``S``.  Its risk is zero.  Two losses at one row have the covariance ``C(c, order)`` for ``c``
    common training rows.  Two losses at different rows have ``C(c, order - 1)`` if each row trains
    the model of the other loss, otherwise zero.  All is divided by ``C(L, order)``, so ``D`` is 1.
    """
    trained = (~held).astype(int)
    common, L = trained @ trained.T, int(trained[0].sum())
    same, other = (np.array([comb(c, r) / comb(L, order) for c in range(L + 1)])
                   for r in (order, order - 1))
    c = common[np.ix_(model, model)]
    crossed = ~held[model][:, row] & ~held[model][:, row].T
    return np.where(row[:, None] == row, same[c], np.where(crossed, other[c], 0.0))


def mean_of_the_reading(K, b, spare, order, new=None):
    """``D`` plus the reading on average over all data sets, and ``N`` times the squared error.

    ``D`` plus the reading is a quadratic form of the losses.  So its mean is the sum of its values
    at the columns of a square root of their second moments.  The program computes every value.
    """
    N, n = K * b, K * b + spare
    fold = np.random.default_rng(0).permutation(np.r_[np.arange(N) % K, np.full(spare, -1)])
    scored = np.flatnonzero(fold >= 0)
    rows = np.sort(scored[planned_fold(fold[scored])]) if new is None else new(fold)
    held = np.stack([fold == k for k in range(K)] + [np.isin(np.arange(n), rows)])
    moments = second_moments(held, np.r_[fold[scored], np.full(b, K)], np.r_[scored, rows], order)
    values, vectors = np.linalg.eigh(moments)
    assert values[0] > -1e-10 * values[-1]
    table, mean = np.where(held[-1], 0, -1)[scored], 0.0
    for column in (vectors * np.sqrt(np.maximum(values, 0))).T:
        again = np.zeros(n)
        again[rows] = column[N:]
        bar = _interval(column[:N], fold[scored], again[scored], table, 1.0)
        mean += bar["within"] + bar["reading"]
    return mean, moments[:N, :N].sum() / N


@pytest.mark.filterwarnings("ignore:.*width zero:RuntimeWarning")
@pytest.mark.parametrize("K, b, spare", [
    (2, 4, 0), (5, 10, 0), (4, 8, 0),  # equal cells
    (2, 5, 1), (5, 11, 3), (3, 7, 0),  # cells of two sizes
    (3, 4, 0), (4, 4, 0), (5, 5, 0), (10, 4, 0), (10, 10, 0), (10, 10, 3), (5, 9, 1),  # b < 2 K
])
def test_the_mean_is_exact_for_sums_and_never_short_for_products(K, b, spare):
    """For sums of single rows the mean is ``N`` times the variance to the last digits.  So smaller
    weights of the cells would be too small, for every kind of cells that the program can meet.
    For products and equal cells the excess is proved to be ``c / comb(L, order)``, with ``c`` as
    below, in units of ``D``."""
    L = (K - 1) * b + spare
    for order in sorted({1, 2, max(K - 1, 1), L // 2, L}):
        mean, truth = mean_of_the_reading(K, b, spare, order)
        if order == 1:
            assert mean == pytest.approx(truth, rel=1e-10)
        else:
            assert mean > truth * (1 + 1e-3)
        if spare == 0 and b % K == 0 and b >= 2 * K:
            c = (K * (comb(L, order) - comb(L - b + b // K, order))
                 - L * comb(L - b, order - 1))
            assert mean - truth == pytest.approx(c / comb(L, order), rel=1e-9, abs=1e-9)


@pytest.mark.filterwarnings("ignore:.*width zero:RuntimeWarning")
@pytest.mark.parametrize("b, cells", [(7, (1, 1, 1, 4)), (2, (1, 1)), (2, (1, 1, 0)),
                                      (3, (1, 1, 1)), (3, (2, 1, 0, 0, 0))])
def test_the_same_for_a_new_fold_with_cells_of_one_row(b, cells):
    """Such a new fold is not one of :func:`planned_fold`.  Half the square counts for its cells."""
    def new(fold):
        return np.sort(np.concatenate([np.flatnonzero(fold == k)[:a] for k, a in enumerate(cells)]))

    K = len(cells)
    for order in sorted({1, 2, (K - 1) * b}):
        mean, truth = mean_of_the_reading(K, b, 0, order, new)
        assert mean == pytest.approx(truth, rel=1e-10) if order == 1 else mean > truth * (1 + 1e-3)


def test_two_folds_of_four_rows_over_all_data_sets():
    """The loss is the sign of the row times the mean of the four training signs, times two.

    The variance is 2, ``D + K G`` is 2 on average, and ``method="envelope"`` has 23 / 16 only.
    Its proved lower bound holds in every data set, and is attained on average here."""
    fold, new = np.repeat([0, 1], 4), np.array([0, 0, -1, -1] * 2)
    found = []
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)  # some data sets have equal losses
        for z in map(np.array, product([-1.0, 1.0], repeat=8)):
            total = np.where(fold == 0, z[4:].sum(), z[:4].sum())
            e, again = z * total / 2, z * z[new < 0].sum() / 2
            again[new < 0] = 0
            bars = [_interval(e, fold, again, new, 1.0, method) for method in ("bound", "envelope")]
            found.append([8 * bars[0]["estimate"] ** 2, bars[0]["within"], bars[0]["reading"],
                          *(8 * bar["half"] ** 2 for bar in bars)])
    assert np.mean(found, axis=0) == pytest.approx([2, 1, 1, 2, 23 / 16], rel=1e-12)
    _, within, reading, _, envelope = np.array(found).T  # the means of the first two are 1
    least = within - np.maximum(within - reading, 0) / 2
    assert (envelope / 2 >= least - 1e-12).all() and (least >= np.minimum(within, reading)).all()
    assert np.mean(envelope) / 2 == pytest.approx(np.mean(least), rel=1e-12)
