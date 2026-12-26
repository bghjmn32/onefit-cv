"""Rows that appear in several folds: the model that scores one of them was trained on the other.

Oversampling before the split, merged tables and repeated measurements leave such copies. The score
is then too good, and no error bar repairs that.
"""

from __future__ import annotations

import numpy as np

#: share of the scored rows that must have a copy in another fold before anything is said
SHARE = 0.02
#: larger tables are not searched, more columns or rows are not looked at for coincidences
MOST_ENTRIES, MOST_COLUMNS, SAMPLE = 50_000_000, 200, 2_000
#: letters per entry from which equal texts are taken for copies
LONG_TEXT = 20


def copies_between_folds(X, y, fold) -> int:
    """How many scored rows equal a row of another fold in every feature and in the target.

    Zero if there are few, or if so many would also coincide by chance, as in a table with two or
    three columns of whole numbers.
    """
    columns = _columns(X)
    if columns is None:
        return 0
    label = np.unique(np.asarray(y), return_inverse=True)[1].reshape(-1)
    key = _digest([*columns, label])
    _, row = np.unique(key, return_inverse=True)
    folds = np.unique(np.stack([row.reshape(-1), fold]), axis=1)  # the folds of every distinct row
    several = np.bincount(folds[0]) > 1
    count = int(np.sum(several[row.reshape(-1)] & (fold >= 0)))
    if count < max(3, SHARE * np.sum(fold >= 0)):
        return 0
    return 0 if not _long_texts(X) and _by_chance([*columns, label], key) else count


def _columns(X):
    """The features as a list of vectors of codes or numbers, or None if they are not compared."""
    if hasattr(X, "tocsr") or np.prod(np.shape(X), dtype=float) > MOST_ENTRIES:
        return None
    try:
        if hasattr(X, "iloc"):
            frame = X.to_frame() if hasattr(X, "to_frame") else X
            columns = [frame.iloc[:, j] for j in range(frame.shape[1])]
        else:
            X = np.asarray(X)
            columns = [X] if X.ndim == 1 else list(X.reshape(len(X), -1).T)
        return [_codes(column) for column in columns] or None
    except (TypeError, ValueError):  # entries that are no numbers or texts, or lists of any length
        return None


def _codes(column):
    """Numbers as they are, a number for every other distinct entry."""
    if hasattr(column, "factorize") and np.asarray(column).dtype.kind not in "biuf":
        return column.factorize()[0]
    column = np.asarray(column)
    if column.dtype.kind in "biuf":
        return column
    return np.unique(column.astype(str), return_inverse=True)[1].reshape(-1)


def _long_texts(X) -> bool:
    """One text per row, long enough that two equal ones are the same document."""
    if np.ndim(X) != 1 or not isinstance(next(iter(X)), str):
        return False
    return np.mean([len(str(text)) for text in X]) > LONG_TEXT


def _digest(columns):
    """One whole number per row that is the same for equal rows, and else different."""
    rng, total = np.random.default_rng(0), np.zeros(len(columns[0]), dtype=np.uint64)
    for column in columns:
        bits = (column.astype(np.float64) + 0.0).view(np.uint64)  # + 0.0 turns -0.0 into 0.0
        bits = (bits ^ (bits >> np.uint64(29))) * np.uint64(0xBF58476D1CE4E5B9)
        odd = rng.integers(0, 2**63, dtype=np.uint64) * np.uint64(2) + np.uint64(1)
        total += (bits ^ (bits >> np.uint64(32))) * odd  # wraps around
    return total


def _by_chance(columns, key) -> bool:
    """Whether independent columns with these values would give a good part of the equal pairs."""
    rng, n = np.random.default_rng(0), len(key)
    rows = rng.choice(n, SAMPLE, replace=False) if n > SAMPLE else np.arange(n)
    use = range(len(columns))
    if len(columns) > MOST_COLUMNS:
        use = rng.choice(len(columns), MOST_COLUMNS, replace=False)
    chance = 1.0
    for j in use:
        chance *= _equal_pairs(columns[j][rows])
    return chance > 0.1 * _equal_pairs(key)


def _equal_pairs(values) -> float:
    """Share of the pairs of rows that have the same value."""
    count = np.unique(values, return_counts=True)[1].astype(float)
    return float(np.sum(count * (count - 1))) / (len(values) * (len(values) - 1))
