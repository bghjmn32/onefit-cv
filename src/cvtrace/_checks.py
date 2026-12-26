"""Validation of statistical parameters, shared by every function that builds an interval."""

from __future__ import annotations

from math import isnan
from numbers import Integral, Real

import numpy as np


def check_level(level: float) -> float:
    """A confidence level strictly between 0 and 1."""
    if not 0 < check_scalar("level", level) < 1:
        raise ValueError(f"level must lie in (0, 1), got {level!r}")
    return float(level)


def check_bool(name: str, value) -> bool:
    """Accept Python and NumPy booleans without interpreting integer flags."""
    if not isinstance(value, bool | np.bool_):
        raise ValueError(f"{name} must be a boolean")
    return bool(value)


def check_count(name: str, value: int, least: int = 1) -> int:
    """An integer of at least ``least``."""
    if isinstance(value, bool | np.bool_) or not isinstance(value, Integral):
        raise ValueError(f"{name} must be an integer, got {value!r}")
    if value < least:
        word = "positive" if least == 1 else f"at least {least}"
        raise ValueError(f"{name} must be {word}, got {value}")
    return int(value)


def check_folds(fold) -> tuple[np.ndarray, int, int]:
    """Labels ``0, ..., K-1`` of folds of one size, with the number of folds and their size."""
    fold = np.asarray(fold)
    if fold.ndim != 1 or len(fold) == 0 or not np.issubdtype(fold.dtype, np.integer):
        raise ValueError("fold must hold one integer label per row")
    fold = fold.astype(np.int64, copy=False)  # older versions of NumPy do not count uint64
    if fold.min() < 0:
        raise ValueError("fold labels must be 0, ..., K-1")
    # a label such as 10**12 is no fold, and a count for each number up to it would fill the memory
    count = np.bincount(fold) if fold.max() < len(fold) else np.zeros(1, dtype=int)
    K, b = len(count), int(count[0])
    if K < 2 or b < 2 or np.any(count != b):
        raise ValueError("folds must be labelled 0..K-1 and have one size, two rows or more")
    return fold, K, b


def check_squares(*variances) -> None:
    """An error if the squares of the losses are beyond the largest floating point number."""
    if not all(np.isfinite(variance).all() for variance in variances):
        raise ValueError("the losses are too large to be squared; divide them by a constant, and "
                         "multiply the interval by it")


def check_response(y, *, scalar=False):
    """Native responses have one sample axis and at most one output axis."""
    y = np.asarray(y)
    if scalar and y.ndim != 1:
        raise ValueError("this learner needs a scalar response y with shape (n,)")
    if y.ndim not in (1, 2) or (y.ndim == 2 and y.shape[1] == 0):
        raise ValueError("y must be a vector or a matrix of responses")
    return y


def check_samples(X, y, *, scalar=False):
    y = check_response(y, scalar=scalar)
    if np.ndim(X) < 1 or len(X) != len(y) or len(y) == 0:
        raise ValueError("X and y need the same nonempty sample axis")


def nominal_count(nominal_size, X, y, *, scalar=True):
    """Use the actual training size only when no nominal size was supplied."""
    check_samples(X, y, scalar=scalar)
    if nominal_size is None:
        return len(y)
    return check_count("nominal_size", nominal_size)


def check_df(df: str | float) -> str | float:
    """``"satterthwaite"``, ``"normal"`` or a positive number."""
    if isinstance(df, str):
        if df not in ("satterthwaite", "normal"):
            raise ValueError(f"df must be 'satterthwaite', 'normal' or a number, got {df!r}")
        return df
    if isinstance(df, bool | np.bool_) or not isinstance(df, Real) or isnan(df) or df <= 0:
        raise ValueError(f"df must be a positive number of degrees of freedom, got {df!r}")
    return float(df)


def check_finite(name: str, values) -> np.ndarray:
    """Float array without NaN or infinite entries."""
    values = np.asarray(values, dtype=float)
    if not np.isfinite(values).all():
        raise ValueError(f"{name} contain NaN or infinite values")
    return values


def check_scalar(name: str, value) -> float:
    """A finite real scalar, including NumPy scalar inputs."""
    if isinstance(value, bool | np.bool_) or not isinstance(value, Real):
        raise ValueError(f"{name} must be a finite real scalar")
    try:
        value = float(value)
    except OverflowError as exc:
        raise ValueError(f"{name} must be finite") from exc
    if not np.isfinite(value):
        raise ValueError(f"{name} must be finite")
    return value


def check_variance(name, value):
    """Keep extended units for large or subnormal binary64 variances."""
    if isinstance(value, np.longdouble) and np.isfinite(value):
        if abs(value) > np.finfo(float).max or 0 < abs(value) < np.finfo(float).tiny:
            return value
    return check_scalar(name, value)


def normalize(values):
    """Return values in binary units and the exponent needed to restore them.

    Apply the shift directly, since the power above the largest finite value
    need not itself be representable.
    """
    values = np.asarray(values, dtype=np.longdouble)
    exponent = int(np.frexp(np.max(np.abs(values)))[1])
    with np.errstate(under="ignore"):
        return np.ldexp(values, -exponent), exponent


def variance_scale(*terms):
    """Power-of-two squared unit. Division by it preserves cancellation in D + C."""
    largest = max(abs(np.longdouble(x)) for x in terms)
    if not largest:
        return np.longdouble(1)
    return np.ldexp(np.longdouble(1), int(np.frexp(largest)[1]) - 1)


def variance_value(unit, scale):
    """Restore squared units for reporting, independently of the SE calculation."""
    with np.errstate(over="ignore"):
        value = np.longdouble(unit) * scale
    if np.isinf(value) and np.isfinite(unit) and np.isfinite(scale):
        # A binary64-only host may have no finite representation of the sum.
        return value
    return check_variance("variance", value)


def scaled_se(unit, scale, n):
    """Combine the binary scales before a single root, without forming the variance."""
    a, ea = np.frexp(max(np.longdouble(unit), 0))
    b, eb = np.frexp(np.longdouble(scale))
    power, odd = divmod(int(ea) + int(eb), 2)
    root = np.ldexp(np.sqrt(np.ldexp(a * b, odd) / n), power)
    return check_scalar("standard error", root)


def variance_mean(values):
    """Mean of squared-unit contributions without overflowing their sum."""
    values = np.asarray(values, dtype=np.longdouble)
    if abs(values).max() > np.finfo(np.longdouble).max / values.size:
        return (values / values.size).sum()
    return values.mean()


def check_labels(values) -> np.ndarray:
    """Reject nonfinite numeric labels without recoding categorical values."""
    labels = np.asarray(values)
    if labels.dtype.kind == "O":
        valid = all(not isinstance(v, float | complex | np.inexact) or np.isfinite(v)
                    for v in labels.flat)
    else:
        valid = labels.dtype.kind not in "fc" or np.isfinite(labels).all()
    if not valid:
        raise ValueError("numeric labels must be finite")
    return labels


def is_boolean(values) -> bool:
    """Whether an array holds booleans, which declares a 0-1 loss.

    The numbers 0 and 1 declare nothing.  A squared error can be 1 in every row, as for the
    prediction 0 with labels -1 and 1, and its range is still not ``[0, 1]``.
    """
    return np.asarray(values).dtype == bool


def check_pointwise(values, size: int) -> np.ndarray:
    """One finite loss per observation; an aggregated loss is an error, never broadcast."""
    values = np.asarray(values, dtype=float)
    if values.shape != (size,):
        raise ValueError(
            f"the loss must return one value per observation, shape ({size},), but returned shape "
            f"{values.shape}; it must not average over the observations"
        )
    return check_finite("losses", values)
