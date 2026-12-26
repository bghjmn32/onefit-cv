"""Folds for :func:`cvtrace.cross_val_ci`: one size, assigned at random, whole groups together."""

from __future__ import annotations

from dataclasses import dataclass
from numbers import Integral

import numpy as np

from ._checks import check_count
from .units import group_units

__all__ = ["Split", "empty_entries", "make_split", "make_splits", "may_be_by_class"]


@dataclass(frozen=True)
class Split:
    """Assignment of units to folds. A unit is a row, or a group of rows.

    ``unit_fold`` holds one label per unit: ``0 .. K-1``, or ``-1`` for the few units left over when
    their number is not a multiple of ``K``. Those are training data of every fold model and are
    never scored, so that every fold has ``b`` units and no row is wasted in training.
    """

    unit_fold: np.ndarray
    unit: np.ndarray | None  # unit of every row; None if every row is its own unit
    K: int
    b: int

    @property
    def row_fold(self) -> np.ndarray:
        """Fold of every row, -1 for rows that are never scored."""
        return self.unit_fold if self.unit is None else self.unit_fold[self.unit]

    @property
    def n_units(self) -> int:
        """Number of units that are scored."""
        return self.K * self.b

    @property
    def n_left_over(self) -> int:
        """Number of units that train every model and are never scored."""
        return int(np.sum(self.unit_fold < 0))

    def scored_units(self) -> np.ndarray:
        """Units that are scored, in increasing order."""
        return np.flatnonzero(self.unit_fold >= 0)


def empty_entries(values) -> np.ndarray:
    """Which entries of a vector of labels are missing: not a number, None or an empty text."""
    values = np.asarray(values)
    if values.dtype.kind in "fc":
        return np.isnan(values)
    if values.dtype.kind in "mM":
        return np.isnat(values)
    if values.dtype.kind == "U":
        return values == ""
    if values.dtype.kind == "O":
        same = [value == value for value in values]  # False for nan, undecided for pandas.NA
        return np.array([value is None or value == "" or not (
            isinstance(s, bool | np.bool_) and s) for value, s in zip(values, same, strict=True)])
    return np.zeros(values.shape, dtype=bool)


def make_split(cv, n: int, y, groups, stratify: bool, rng, X=None) -> Split:
    """One round of K-fold cross-validation, see :func:`make_splits`."""
    splits = make_splits(cv, n, y, groups, stratify, rng, X)
    if len(splits) > 1:
        raise ValueError("a row is tested twice; repeated cross-validation is for cross_val_ci "
                         "and swap_bar, everything else takes one run of K-fold cross-validation. "
                         "To compare two learners pass the differences of their losses to swap_bar")
    return splits[0]


def make_splits(cv, n: int, y, groups, stratify: bool, rng, X=None) -> list[Split]:
    """Folds from ``cv``: a number, a splitter, a list of splits, or one fold label per row.

    A splitter or a list that tests every row several times gives one split per round.
    """
    cv = 5 if cv is None else cv  # as in scikit-learn
    if isinstance(cv, str | bool | np.bool_ | float | np.floating):
        raise ValueError(f"cv={cv!r} is not understood; give a number of folds, a splitter of "
                         "scikit-learn, a list of (train, test) pairs or one fold label per row")
    unit = None
    if groups is not None:
        groups = np.asarray(groups)
        if groups.shape != (n,):
            raise ValueError(f"groups must hold one identifier per row, {n} of them")
        if empty_entries(groups).any():
            raise ValueError(f"groups has no entry for {empty_entries(groups).sum()} rows; give "
                             "every row a group, its own if it belongs to no other")
        unit = group_units(groups)
        if unit.max() + 1 == n:
            unit = None  # every row is its own group
    strata = _classes_of_units(y, unit) if stratify else None
    if isinstance(cv, Integral):
        size = n if unit is None else int(unit.max()) + 1
        rounds = [_random_folds(size, check_count("cv", cv, 2), strata, rng, unit is not None)]
    else:
        rounds = [_one_size(_of_units(fold, unit), rng, unit is not None)
                  for fold in _given_folds(cv, n, X, y, groups)]
    count = [np.bincount(fold[fold >= 0]) for fold in rounds]
    if any(len(c) != len(count[0]) or c[0] != count[0][0] for c in count):
        raise ValueError("all rounds of repeated cross-validation need the same number of folds")
    return [Split(fold, unit, len(c), int(c[0]))
            for fold, c in zip(rounds, count, strict=True)]


def may_be_by_class(cv, split: Split, y) -> bool:
    """Whether folds that the user passed as ``cv`` were drawn class by class, or could have been.

    They could if the rows that are not scored can be put back so that the folds have equally many
    rows of every class, up to one.  For groups there is no telling.
    """
    if cv is None or isinstance(cv, Integral):
        return False
    if split.unit is not None:
        return True
    fold, codes = split.unit_fold, _classes_of_units(y, None)
    for c in range(codes.max() + 1):
        own = fold[codes == c]
        count = np.bincount(own[own >= 0], minlength=split.K)
        if np.maximum(count.max() - 1 - count, 0).sum() > np.sum(own < 0):
            return False
    return True


def _of_units(fold, unit):
    """One fold label per unit from one per row."""
    if unit is None:
        return fold
    unit_fold = np.full(unit.max() + 1, -1)
    unit_fold[unit] = fold
    if not np.array_equal(unit_fold[unit], fold):
        raise ValueError("a group is split between folds; keep every group in one fold, for "
                         "example with cv=5, groups=groups")
    return unit_fold


def _classes_of_units(y, unit):
    """Class of every unit, or None if the rows of a group have different labels."""
    _, codes = np.unique(np.asarray(y), return_inverse=True)
    codes = codes.reshape(-1)
    if unit is None:
        return codes
    out = np.zeros(unit.max() + 1, dtype=int)
    out[unit] = codes
    return out if np.array_equal(out[unit], codes) else None


def _random_folds(size, K, labels, rng, grouped):
    """Deal the shuffled units to the folds in turn, class by class if ``labels`` are given."""
    b, extra = divmod(size, K)
    if b < 2:
        what = "groups" if grouped else "rows"
        most = f"; cv={size // 2} is the most for them" if size >= 4 else ""
        raise ValueError(f"cv={K} needs at least {2 * K} {what}, two per fold; there are "
                         f"{size}{most}")
    order = rng.permutation(size)
    fold = np.full(size, -1)
    order = order[extra:]  # the first ones are left over
    if labels is not None:
        order = order[np.argsort(labels[order], kind="stable")]
    fold[order] = np.arange(b * K) % K
    return fold


def _given_folds(cv, n, X, y, groups) -> list[np.ndarray]:
    """Labels of the rows from a splitter, (train, test) pairs or a vector, one array per round."""
    if hasattr(cv, "split"):
        pairs = list(cv.split(np.zeros((n, 1)) if X is None else X, y, groups))
    else:
        cv = cv if isinstance(cv, np.ndarray) else list(cv)
        if isinstance(cv, np.ndarray) and cv.shape == (n, 1):  # a column of labels
            cv = cv[:, 0]
        if len(cv) == n and np.isscalar(cv[0]):
            if empty_entries(cv).any():
                raise ValueError("cv has no fold for some rows; every row must be tested once")
            _, labels = np.unique(np.asarray(cv), return_inverse=True)
            return [labels.reshape(-1)]
        if any(np.isscalar(pair) for pair in cv):
            raise ValueError(f"cv needs one label per row, {n} of them, not {len(cv)}")
        pairs = cv
    rounds, fold = [], np.full(n, -1)
    for train, test in pairs:
        train, test = (np.flatnonzero(rows) if np.asarray(rows).dtype == bool else np.asarray(rows)
                       for rows in (train, test))
        if test.size and test.max() >= n:
            raise ValueError(f"cv holds out the row {test.max()}, but there are {n} rows, counted "
                             "from 0; give positions, not the index of a data frame")
        if np.any(fold[test] >= 0):
            raise ValueError("a row is tested twice before all others are tested once; this "
                             "function is for K-fold cross-validation, once or repeated. For "
                             "shuffled splits use swap_bar(losses, trained), one line per split")
        fold[test] = fold.max() + 1
        if len(np.union1d(train, test)) != n:
            raise ValueError("every fold model must be trained on all rows outside its fold; for "
                             "ordered data see block_units in the guide")
        if np.all(fold >= 0):
            rounds, fold = [*rounds, fold], np.full(n, -1)
    if not rounds or np.any(fold >= 0):
        raise ValueError("every row must be tested once")
    return rounds


def _one_size(fold, rng, grouped):
    """Take rows out of the larger folds, at random, until all folds have one size."""
    fold = fold.copy()
    count = np.bincount(fold)
    b, what = int(count.min()), "groups" if grouped else "rows"
    if len(count) < 2 or b < 2:
        raise ValueError(f"need at least two folds with at least two {what} each; instead of "
                         "leaving out one at a time, use for example cv=10")
    spare = int((count - b).sum())
    if spare >= max(len(count), 0.1 * len(fold)):
        raise ValueError(f"the folds have between {b} and {count.max()} {what}; the interval needs "
                         "folds of one size, for example those of cv=5")
    for k in np.flatnonzero(count > b):
        fold[rng.choice(np.flatnonzero(fold == k), count[k] - b, replace=False)] = -1
    return fold
