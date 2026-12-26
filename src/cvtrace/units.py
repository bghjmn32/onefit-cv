"""Use whole groups or time blocks as the observations in K-fold cross-validation.

For example, split 50 independent patients into five folds of ten patients each::

    unit = group_units(patient)
    fold = np.arange(50) % 5
    fit = unit_fit(fit_rows, unit, fold)
    result = echo_bar(fit, fold)

For ordered data, use ``block_units`` to keep separated blocks or pass ``gap`` to
``unit_fit`` to exclude nearby training rows. The target is risk over the sampled
periods. The choice of gap depends on how quickly dependence decays.
"""

from __future__ import annotations

from collections.abc import Callable

import numpy as np

from ._checks import check_count, check_finite


def _units(unit):
    unit = np.asarray(unit)
    if (
        unit.ndim != 1
        or not unit.size
        or not np.issubdtype(unit.dtype, np.integer)
        or unit.min() < -1
        or unit.max() >= unit.size
    ):
        raise ValueError("use consecutive integer unit labels starting at 0, or -1 for unused rows")
    unit = unit.astype(np.intp, copy=False)
    size = np.bincount(unit[unit >= 0])
    if not size.size or size.min() == 0:
        raise ValueError("units must be labelled 0 .. M-1 and have at least one row each")
    return unit, size


def block_units(N: int, m: int, gap: int = 0) -> np.ndarray:
    """Unit of every row of a series of length ``N``: blocks of ``m`` rows, ``gap`` rows apart.

    Rows between two blocks, and those after the last complete block, get the label -1: unused.

    Examples
    --------
    >>> from cvtrace import block_units
    >>> block_units(8, 2, gap=1).tolist()
    [0, 0, -1, 1, 1, -1, 2, 2]
    """
    m = check_count("m", m)
    N = check_count("N", N, least=m)
    gap = check_count("gap", gap, least=0)
    block, place = np.divmod(np.arange(N), m + gap)
    return np.where((place < m) & (block * (m + gap) + m <= N), block, -1)


def group_units(ids) -> np.ndarray:
    """Map group identifiers to labels 0 .. M-1 in order of first appearance.

    Examples
    --------
    >>> from cvtrace import group_units
    >>> group_units(["Ada", "Ada", "Bob", "Ada"]).tolist()
    [0, 0, 1, 0]
    """
    ids = np.asarray(ids)
    if ids.ndim != 1 or not ids.size:
        raise ValueError("provide one group identifier per row")
    _, first, label = np.unique(ids, return_index=True, return_inverse=True)
    rank = np.empty(len(first), dtype=int)
    rank[np.argsort(first)] = np.arange(len(first))
    return rank[label.reshape(-1)]


def unit_losses(row_loss, unit, center: float = 0.0) -> np.ndarray:
    """One loss per unit, whose mean over units is the mean loss over all used rows.

    The loss of a unit is ``center + (M / N) * (sum of its row losses - its size * center)`` for
    ``M`` units and ``N`` used rows.  With units of one size this is the mean loss of the unit, for
    every ``center``.  With unequal sizes set ``center`` to the estimated risk: the spread of these
    losses then accounts for the random number of rows (ratio estimator).

    Examples
    --------
    >>> from cvtrace import unit_losses
    >>> unit_losses([1.0, 3.0, 5.0, 7.0], [0, 0, 1, 1]).tolist()
    [2.0, 6.0]
    """
    unit, size = _units(unit)
    row_loss = np.asarray(row_loss, dtype=float)
    if row_loss.shape != unit.shape:
        raise ValueError("provide one loss per row")
    used = unit >= 0
    total = np.bincount(unit[used], weights=row_loss[used])
    return center + len(size) / size.sum() * (total - size * center)


def row_weights(unit_weight, unit, fold=None, gap: int = 0) -> np.ndarray:
    """Training weight of every row from the weight of its unit; unused rows get 0.

    With ``gap > 0`` rows within ``gap`` rows of the held-out fold get 0 as well.  The held-out fold
    is the one whose units all have weight 0; ``fold`` holds one label per unit.

    Examples
    --------
    >>> from cvtrace import row_weights
    >>> row_weights([1, 0], [0, 0, 1, 1, 0]).tolist()
    [1.0, 1.0, 0.0, 0.0, 1.0]
    """
    gap = check_count("gap", gap, least=0)
    unit, size = _units(unit)
    unit_weight = check_finite("unit weights", unit_weight)
    if unit_weight.shape != size.shape or np.any(unit_weight < 0):
        raise ValueError("provide one nonnegative weight per unit")
    weight = np.where(unit >= 0, unit_weight[unit], 0.0)
    if gap > 0:
        fold = _fold_labels(fold, len(size))
        held = np.flatnonzero(np.bincount(fold, weights=unit_weight) == 0)
        near = (unit >= 0) & np.isin(fold[unit], held)
        start = np.cumsum(np.r_[0, near])
        row = np.arange(len(unit))
        count = start[np.minimum(row + gap + 1, len(unit))] - start[np.maximum(row - gap, 0)]
        weight[count > 0] = 0.0
    return weight


def _fold_labels(fold, n_units):
    fold = np.asarray(fold)
    if (
        fold.shape != (n_units,)
        or not np.issubdtype(fold.dtype, np.integer)
        or fold.min() < 0
        or fold.max() >= n_units
    ):
        raise ValueError("fold must hold one integer label per unit, starting at 0")
    return fold.astype(np.intp, copy=False)


def unit_fit(fit_rows: Callable, unit, fold, gap: int = 0) -> Callable:
    """Turn a row-wise ``fit_rows(w)`` into the unit-wise ``fit(w)`` that ``echo_bar`` expects.

    Pass one fold label per unit and use the same labels in ``echo_bar``. Each fold
    needs the same number of units, at least two. The callback fits on rows with
    weight one and returns a loss for every row. The K ordinary fits supply a
    common center for unequal groups. Their losses are cached for ``echo_bar``.
    For time blocks, ``gap`` excludes nearby training rows on both sides of each
    held-out block while retaining all complete blocks for evaluation.

    Examples
    --------
    Rows come in pairs, and a pair is never split between folds:

    >>> import numpy as np
    >>> from cvtrace import echo_bar, unit_fit
    >>> x, unit = np.random.default_rng(0).normal(size=80), np.repeat(np.arange(40), 2)
    >>> def fit_rows(w):
    ...     return (x - np.average(x, weights=w)) ** 2
    >>> bar = echo_bar(unit_fit(fit_rows, unit, np.arange(40) % 5), np.arange(40) % 5)
    >>> bar["low"] < bar["estimate"] < bar["high"]
    True
    """
    unit, size = _units(unit)
    fold = _fold_labels(fold, len(size))
    count = np.bincount(fold)
    if len(count) < 2 or count[0] < 2 or np.any(count != count[0]):
        raise ValueError("need at least two folds of equal size, with at least two units each")

    def evaluate(weight):
        loss = np.asarray(fit_rows(row_weights(weight, unit, fold, gap)), dtype=float)
        if loss.shape != unit.shape or not np.isfinite(loss[unit >= 0]).all():
            raise ValueError("fit_rows must return one loss per row, finite on all used rows")
        return loss

    kept, held_out = {}, np.zeros(len(unit))
    for k in range(len(count)):
        weight = (fold != k).astype(float)
        # A learner may reuse its output buffer on the next call.
        loss = kept[weight.tobytes()] = evaluate(weight).copy()
        test = (unit >= 0) & (fold[unit] == k)
        held_out[test] = loss[test]
    center = float(held_out[unit >= 0].mean())

    def fit(weight):
        weight = np.asarray(weight, dtype=float)
        if weight.shape != fold.shape:
            raise ValueError("provide one weight per unit")
        loss = kept.get(weight.tobytes())
        if loss is None:
            loss = evaluate(weight)
        return unit_losses(loss, unit, center)

    return fit
