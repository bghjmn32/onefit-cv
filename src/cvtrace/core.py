r"""Cross-fold perturbation trace and the interval built from it.

Notation
--------
``n = K b`` observations are split into ``K`` folds of size ``b``; every fold is
predicted by a model trained on the other ``L = (K - 1) b`` observations.

``losses[i]``
    out-of-fold loss of observation ``i``.
``delta[i, j]``
    loss of observation ``i`` minus the loss it would have if training point ``j``
    were deleted from the fit that predicts ``i``.  It is zero when ``i`` and ``j``
    share a fold.
``B = P_b(delta)``
    ``delta`` after leave-one-out centring inside each validation fold.

The variance of ``sqrt(n) * (CV estimate - average risk of the K fitted models)`` is
estimated by ``D + C``, where ``D`` is the pooled within-fold variance and
``C = tr(B B) / n`` is the cross-fold trace.

The bounds in this module are statements about the *population* cross-fold part

    ``C* = n Var(CV estimate - average risk of the K fitted models) - E[D]``,

in which variances and expected values are taken over samples.  The computed ``C`` estimates ``C*``
(it is unbiased for the same quantity at training size ``L - 1``), and the computed ``D`` and ``C``
can violate the bounds in a given sample.
"""

from __future__ import annotations

import math
import warnings
from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from math import comb, fsum, isfinite, isqrt, nextafter, sqrt

import numpy as np
from scipy.special import expit, logit
from scipy.stats import norm
from scipy.stats import t as student_t

from ._checks import (
    check_bool,
    check_count,
    check_df,
    check_level,
    check_scalar,
    check_variance,
    normalize,
    scaled_se,
    variance_scale,
    variance_value,
)
from ._checks import check_finite as _finite
from .bridge import UNBOUNDED, ZeroBridge

__all__ = [
    "CVTraceResult",
    "IntervalReport",
    "chunked_trace",
    "clip_variance",
    "cross_fold_trace",
    "fold_indices",
    "instability_ratio",
    "loo_center",
    "mu_bound",
    "mu_limit",
    "overlap_floor",
    "satterthwaite_df",
    "studentized_interval",
    "within_fold_variance",
]

Links = ("identity", "log", "logit")


# --------------------------------------------------------------------------- folds
def fold_indices(n: int, K: int, rng: np.random.Generator | int | None = None) -> np.ndarray:
    """Return a ``(K, b)`` array of validation indices.

    Folds are contiguous when ``rng`` is ``None`` and a random partition otherwise.
    ``n`` must be a multiple of ``K`` and every fold needs at least two points.

    Examples
    --------
    >>> from cvtrace import fold_indices
    >>> fold_indices(6, 3).tolist()
    [[0, 1], [2, 3], [4, 5]]
    """
    n, K = check_count("n", n), check_count("K", K, 2)
    if n % K:
        raise ValueError(f"n={n} is not a multiple of K={K}; the estimator needs equal folds")
    if n // K < 2:
        raise ValueError("every fold needs at least two observations")
    order = np.arange(n) if rng is None else np.random.default_rng(rng).permutation(n)
    return order.reshape(K, n // K)


def _fold_table(folds: np.ndarray | int, n: int) -> np.ndarray:
    if np.isscalar(folds):
        folds = check_count("folds", folds, 2)
        return fold_indices(n, folds)
    folds = np.asarray(folds)
    if folds.ndim != 2 or not np.issubdtype(folds.dtype, np.integer):
        raise ValueError("folds must be a (K, b) array of integer indices")
    if folds.shape[0] < 2 or folds.shape[1] < 2:
        raise ValueError("need at least two folds with at least two observations each")
    if not np.array_equal(np.sort(folds, axis=None), np.arange(n)):
        raise ValueError("folds must be a (K, b) array that partitions range(n)")
    return folds


# --------------------------------------------------------------------------- pieces
def _loss_mean(losses):
    values, unit = _integer_array(losses)
    return sum(values.flat) / (unit * values.size)


def _check_clip(clip):
    if not isinstance(clip, str):
        return check_bool("clip", clip)
    if clip not in ("overlap", "proved"):
        raise ValueError("clip must be True, 'overlap', 'proved' or False")
    return clip


def _check_inference(K, clip, m, losses, bounds):
    """Check all options that do not depend on fitted predictions."""
    _check_clip(clip)
    if bounds is not None:
        ZeroBridge(bounds)
    if m is not None:
        m = check_count("finite_holdout", m)
    if losses is None:
        return None
    losses = _finite("holdout_losses", losses)
    if losses.ndim == 2 and losses.shape[0] != K:
        raise ValueError(f"holdout_losses must have one row per fold model, {K}")
    if losses.ndim not in (1, 2) or losses.shape[-1] < 2:
        raise ValueError("holdout_losses must have shape (K, m) or (m,) with m at least 2")
    if m is not None and m != losses.shape[-1]:
        raise ValueError("finite_holdout disagrees with the number of holdout_losses")
    return losses


def _noise_ratio(losses):
    """Sample variance of the shared losses divided by the number of cases."""
    values, unit = _integer_array(np.atleast_2d(losses))
    k, m = values.shape
    totals = values.sum(axis=0)
    # m * sum((g - mean(g))**2), still in units of 1/(k*unit)**2.
    scatter = m * (totals @ totals) - sum(totals)**2
    return Fraction(scatter, (m * k * unit)**2 * (m - 1))


def _mean_noise(losses):
    return check_variance("holdout variance", _ratio_value(_noise_ratio(losses)))


def _standard_error(variance, n):
    # Dividing a subnormal variance by n can round it to zero.
    return check_scalar("standard error", np.sqrt(max(variance, 0.)) / sqrt(n))


def _binary_units(column):
    """Align the power-of-two denominators of finite floats for exact integer sums."""
    ratios = [x.as_integer_ratio() for x in column]
    unit = max(d for _, d in ratios)
    return [n * (unit // d) for n, d in ratios], unit


_UNIT = 1 << 1074


def _dyadic(values):
    """Integer multiples of 2**-1074, including subnormals and both signed zeros."""
    if isinstance(values, _Dyadic):
        return values.data
    numbers, unit = _integer_array(values)
    # frexp normalises even the smallest subnormal to a 53-bit significand.
    # Any bits below 2**-1074 are trailing zeros, so this shift is exact.
    shift = _UNIT.bit_length() - unit.bit_length()
    return numbers << shift if shift >= 0 else numbers >> -shift


@dataclass(frozen=True)
class _Dyadic:
    """An internal block of binary64 sums/differences, still in integer units."""

    data: np.ndarray

    @property
    def shape(self):
        return self.data.shape

    def copy(self):
        return _Dyadic(self.data.copy())

    @classmethod
    def difference(cls, full, deleted):
        return cls(_dyadic(full) - _dyadic(deleted))

    def rounded(self):
        try:
            return np.asarray(self.data / _UNIT, dtype=float)
        except OverflowError as exc:
            raise ValueError("the reported difference exceeds the float64 range") from exc


def _scatter(values, unit):
    """Exact pooled sample variance for a rectangular array of integer observations."""
    k, b = values.shape
    totals = values.sum(axis=1)
    return Fraction(b * (values.ravel() @ values.ravel()) - totals @ totals,
                    k * b * (b - 1) * unit**2)


def _fractions(values):
    """Keep extended exponents from direct result constructors as well."""
    return np.array([Fraction(*x.as_integer_ratio()) for x in values.flat],
                    dtype=object).reshape(values.shape)


def _integer_array(values):
    """Represent a finite binary64 array as Python integers over one power of two."""
    if isinstance(values, _Dyadic):
        # Strip only common zero bits. This keeps reciprocal products small
        # without requiring the raw difference to be a representable float.
        occupied = np.bitwise_or.reduce(values.data.ravel(), initial=0)
        shift = (occupied & -occupied).bit_length() - 1 if occupied else 1074
        shift = min(shift, 1074)
        return values.data >> shift, 1 << (1074 - shift)
    values = _finite("values", values)
    mantissa, exponent = np.frexp(values)
    # Choose the smallest nonzero exponent to keep ordinary products compact.
    # Python integer shifts also cover subnormals and the entire exponent span.
    power = min(0, int(exponent[values != 0].min(initial=53)) - 53)
    shifts = np.where(values == 0, 0, exponent - 53 - power)
    significands = np.ldexp(mantissa, 53).astype(np.int64).astype(object)
    return significands << shifts, 1 << -power


def _ratio_value(value, *, root=False):
    """Round a rational once, taking an optional root before restoring its exponent."""
    n, d = value.numerator, value.denominator
    if not n:
        return np.longdouble(0)
    if not root and np.dtype(np.longdouble) == np.dtype(float):
        try:
            return n / d
        except OverflowError:
            return -np.inf if n < 0 else np.inf
    # Locate the leading bit, then compare the exact remainder with half an ulp.
    exponent = abs(n).bit_length() - d.bit_length()
    if abs(n) << max(0, -exponent) < d << max(0, exponent):
        exponent -= 1
    if root:
        exponent //= 2
    info = np.finfo(np.longdouble)
    power = max(exponent, info.minexp) - info.nmant
    shift = power * (2 if root else 1)
    numerator, denominator = abs(n) << max(0, -shift), d << max(0, shift)
    q = numerator // denominator
    if root:
        q = isqrt(q)
        remainder = 4 * numerator - (2 * q + 1)**2 * denominator
    else:
        remainder = 2 * numerator - (2 * q + 1) * denominator
    if remainder > 0 or (remainder == 0 and q % 2):
        q += 1
    with np.errstate(over="ignore", under="ignore"):
        return np.ldexp(np.longdouble(-q if n < 0 else q), power)


def _centered_units(block, rows=slice(None)):
    """Select rows only after computing the full validation-column sums."""
    values, unit = _integer_array(block)
    b = len(values)
    return b * values[rows] - values.sum(axis=0), unit * (b - 1)


def _center_columns(block, *, loo=False):
    """Round individual contrasts only when the caller needs floating entries."""
    b = len(block)
    divisor = b - int(loo)
    centered = np.empty(block.shape, dtype=np.result_type(np.float64, block.dtype))
    for j, column in enumerate(block.T):
        if not np.isfinite(column).all():
            centered[:, j] = np.nan
            continue
        values, unit = _binary_units(column)
        total = sum(values)
        denominator = unit * divisor
        if centered.dtype == np.float64:
            numerators = [b * v - total for v in values]
            if max(map(abs, numerators)) > int(np.finfo(float).max) * denominator:
                raise ValueError("centered shifts overflow float64")
            centered[:, j] = [v / denominator for v in numerators]
        else:
            centered[:, j] = [_ratio_value(Fraction(b * v - total, denominator)) for v in values]
    return centered


def within_fold_variance(losses: np.ndarray, folds: np.ndarray | int) -> float:
    """Average unbiased fold variance as float64 (may round to zero, rejects overflow).

    Result objects keep wider internal units for interval construction when available.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import within_fold_variance
    >>> within_fold_variance(np.array([0.0, 2.0, 1.0, 1.0]), 2)
    1.0
    """
    return check_scalar("within-fold variance", _pooled_variance(losses, folds))


def _pooled_variance(losses, folds):
    """Allow a representable standard error even if the variance needs wider units."""
    losses = _finite("losses", losses)
    if losses.ndim != 1:
        raise ValueError("losses must be a vector")
    values, unit = _integer_array(losses)
    variance = _scatter(values[_fold_table(folds, losses.size)], unit)
    return check_variance("within-fold variance", _ratio_value(variance))


def _fold_residuals(values, folds):
    """One row per fold, with the fold mean removed."""
    return _center_columns(values[folds].T.astype(np.longdouble)).T


def _centered_variance(centered, divisor=1):
    """Pooled second moment of already centred rows, with the sample correction."""
    scale = np.abs(centered).max()
    if not scale:
        return 0.
    unit = ((centered / scale)**2).sum(axis=1).mean() / (centered.shape[1] - 1)
    return check_variance("within-fold variance", (unit / divisor) * scale * scale)


def loo_center(block: np.ndarray) -> np.ndarray:
    """Subtract from each entry the mean of the *other* entries of its column."""
    block = _finite("block", block)
    if block.ndim != 2 or len(block) < 2:
        raise ValueError("loo_center needs a matrix with at least two rows")
    return _center_columns(block, loo=True)


class _BlockSums:
    """Exact row totals. Each block has a common denominator until row reduction."""

    def __init__(self, size):
        self.values = [Fraction()] * size

    def add_columns(self, indices, block):
        values, unit = _integer_array(block)
        self._add(indices, values.sum(axis=0), unit)

    def _add(self, indices, numerators, denominator):
        for row, value in zip(indices, numerators, strict=True):
            self.values[row] += Fraction(int(value), denominator)

    def add_pair(self, rows, cols, upper, lower, sign=1):
        """One reciprocal product contributes to both of its incident rows."""
        left, dx = upper
        right, dy = lower
        products = left * right.T
        denominator = sign * dx * dy
        self._add(rows, products.sum(axis=1), denominator)
        self._add(cols, products.sum(axis=0), denominator)

    def rows(self):
        return np.array([_ratio_value(value) for value in self.values], dtype=np.longdouble)

    def mean(self, weight=1):
        return _ratio_value(sum(self.values) * weight / len(self.values))


def cross_fold_trace(delta: np.ndarray, folds: np.ndarray | int) -> tuple[float, np.ndarray]:
    """Return ``(C, q)`` from a full ``n x n`` deletion table.

    Before rounding, ``q[k] = sum_j B[k, j] B[j, k]`` and ``C = q.sum() / n = tr(B B) / n``.
    Use the returned C. Summing the independently rounded rows can lose cancellation.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import cross_fold_trace
    >>> C, q = cross_fold_trace(np.random.default_rng(0).normal(size=(6, 6)), 3)
    >>> len(q), bool(abs(C - q.sum() / 6) < 1e-12)
    (6, True)
    """
    delta = np.asarray(delta, dtype=float)
    if delta.ndim != 2 or delta.shape[0] != delta.shape[1]:
        raise ValueError("delta must be an n x n table")
    n = delta.shape[0]
    folds = _fold_table(folds, n)
    totals, _ = _trace_sums(lambda t, s: delta[np.ix_(folds[t], folds[s])], folds)
    return check_variance("trace", totals.mean()), _extended("q", totals.rows())


def chunked_trace(
    block: Callable[[int, int], np.ndarray], folds: np.ndarray
) -> tuple[float, np.ndarray, np.ndarray]:
    r"""Compute the trace from ``b x b`` blocks without forming the ``n x n`` table.

    Parameters
    ----------
    block
        ``block(t, s)`` returns ``delta[folds[t], folds[s]]`` for ``t != s``, a finite
        ``(b, b)`` array; anything else is an error.  A pair of blocks and
        block-sized temporaries take O(b^2) working memory beyond the O(n) outputs
        and the fitted models.
    folds
        ``(K, b)`` index array.

    Returns
    -------
    C, q, column_sums
        ``column_sums[j]`` is the total *uncentred* effect of deleting point ``j``.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import chunked_trace, cross_fold_trace, fold_indices
    >>> table, folds = np.random.default_rng(0).normal(size=(6, 6)), fold_indices(6, 3)
    >>> C, q, sums = chunked_trace(lambda t, s: table[np.ix_(folds[t], folds[s])], folds)
    >>> abs(C - cross_fold_trace(table, folds)[0]) < 1e-12
    True
    """
    folds = _fold_table(np.asarray(folds), np.size(folds)).copy()
    totals, column_sums = _trace_sums(block, folds)
    return (check_variance("trace", totals.mean()), _extended("q", totals.rows()),
            _extended("column sums", column_sums.rows()))


def _digits(block, width):
    """Split a matrix into signed integer digits, highest occupied bits first."""
    residual = block.copy()
    with np.errstate(under="ignore"):
        while (peak := np.max(abs(residual))):
            power = max(-1074, int(np.frexp(peak)[1]) - width)
            digit = np.trunc(np.ldexp(residual, -power))
            # The extracted bits are a prefix of each significand. Tiny entries
            # that scaled to zero are still present in the original residual.
            residual -= np.ldexp(digit, power)
            yield digit.astype(np.int64), power


def _large_pair(totals, sums, rows, cols, upper, lower):
    """Stream exact digit products without a block of arbitrary-sized integers."""
    b = len(rows)
    # A centred digit is smaller than 2*b*2**width in absolute value.
    # Thus b products sum to less than 4*b**3*2**(2*width) <= 2**63.
    width = (61 - 3 * (b - 1).bit_length()) // 2

    def parts(block, indices, collect):
        column = np.zeros(b, dtype=object)
        for digit, power in _digits(block, width):
            total = digit.sum(axis=0)
            if collect:
                column += total.astype(object) << (power + 1074)
            digit *= b
            digit -= total
            yield digit, power
        if collect:
            sums._add(indices, column, 1 << 1074)

    # A zero upper block still needs the lower column sums.
    if not upper.any():
        upper, lower, rows, cols = lower, upper, cols, rows
    left_sum, right_sum = np.zeros((2, b), dtype=object)
    for i, (left, le) in enumerate(parts(upper, cols, True)):
        for right, re in parts(lower, rows, i == 0):
            products = left * right.T
            shift = le + re + 2148
            left_sum += products.sum(axis=1).astype(object) << shift
            right_sum += products.sum(axis=0).astype(object) << shift
    denominator = (b - 1)**2 << 2148
    totals._add(rows, left_sum, denominator)
    totals._add(cols, right_sum, denominator)


def _trace_sums(block, folds):
    K, b = folds.shape
    totals = _BlockSums(K * b)
    column_sums = _BlockSums(K * b)

    def checked(t, s):
        table = block(t, s)
        if not isinstance(table, _Dyadic):
            table = _finite("deletion effects", table)
        if table.shape != (b, b):
            raise ValueError(f"deletion blocks must have shape ({b}, {b}), got {table.shape}")
        return table

    for t in range(K):
        for s in range(t + 1, K):
            # The next callback may overwrite the first block's buffer.
            upper, lower = checked(t, s).copy(), checked(s, t)
            # Select by working memory alone. Both representations are exact.
            # Beyond 19 index bits even a one-bit digit may exceed the sum bound.
            if (b >= 128 and (b - 1).bit_length() <= 19
                    and not isinstance(upper, _Dyadic) and not isinstance(lower, _Dyadic)):
                _large_pair(totals, column_sums, folds[t], folds[s], upper, lower)
                continue
            column_sums.add_columns(folds[s], upper)
            column_sums.add_columns(folds[t], lower)
            totals.add_pair(folds[t], folds[s], _centered_units(upper), _centered_units(lower))
    return totals, column_sums


def _extended(name, values):
    sums = np.asarray(values, dtype=np.longdouble)
    if not np.isfinite(sums).all():
        raise ValueError(f"{name} must be finite")
    return sums


# --------------------------------------------------------------------------- bounds
def mu_bound(K: int, b: int, exact: bool = False) -> float | Fraction:
    r"""Sharp constant ``mu_{K,b}`` in the population bound ``C* <= mu_{K,b} (E[D] - D_0)``.

    .. math:: \mu_{K,b}=(K-1)\binom{(K-2)b}{K-2}\Big/\binom{(K-1)b-1}{K-2}.

    For finite ``K`` and ``b``, the sharp bound ``V* <= (1 + mu_{K,b}) E[D]`` requires a
    fold-blind learner with the same rule and seed across folds, invariant to permutations
    of the training rows. Without symmetry only ``V* <= K E[D]`` holds in general and
    ``C* / E[D] = K - 1`` is attainable. ``C*`` is the population cross-fold part,
    ``n Var(CV estimate - average fitted risk) - E[D]``, and ``D_0`` the part of ``E[D]`` that does
    not depend on the training set.  It is not an inequality between the ``C`` and ``D`` computed
    from one sample.

    With ``exact=True`` a :class:`fractions.Fraction` is returned.

    Examples
    --------
    How many times too short the usual error bar can be at most, for five folds of 40 rows:

    >>> from cvtrace import mu_bound
    >>> round((1 + mu_bound(5, 40)) ** 0.5, 2)
    1.65
    """
    K, b = check_count("K", K, 2), check_count("b", b)
    value = Fraction((K - 1) * comb((K - 2) * b, K - 2), comb((K - 1) * b - 1, K - 2))
    return value if check_bool("exact", exact) else float(value)


def mu_limit(K: int, exact: bool = False) -> float | Fraction:
    """Limit of :func:`mu_bound` as the fold size grows: ``(K-1) ((K-2)/(K-1))^(K-2)``.

    Examples
    --------
    >>> from cvtrace import mu_limit
    >>> mu_limit(5)
    1.6875
    """
    K = check_count("K", K, 2)
    value = (K - 1) * Fraction(K - 2, K - 1) ** (K - 2)
    return value if check_bool("exact", exact) else float(value)


def clip_variance(D: float, C: float, K: int, b: int, lower: float | None = None) -> float:
    r"""Project ``D + C`` on ``[lower * D, (1 + mu_{K,b}) D]``.

    This plugs ``D`` into the sharp population bound ``V* <= (1 + mu_{K,b}) E[D]`` of
    :func:`mu_bound`. It assumes a fold-blind learner invariant to training-row permutations
    with a shared rule and seed across folds. Without symmetry the general bound is
    ``V* <= K E[D]`` and ``C* / E[D] = K - 1`` is attainable. The projection always uses
    the sharper cap. Sample estimates need not lie in this range. For example, two folds
    ``(1, -1), (1, -1)`` and ridge with ``lam = 0.5`` on a constant feature give ``D = 0`` and
    ``C = 8``.  A positive ``lower`` is a regularising floor without a population counterpart.

    Examples
    --------
    >>> from cvtrace import clip_variance, mu_bound
    >>> clip_variance(1.0, 0.5, K=5, b=30)
    1.5
    >>> clip_variance(1.0, 9.0, K=5, b=30) == 1 + mu_bound(5, 30)
    True
    """
    D, C = check_variance("D", D), check_variance("C", C)
    if D < 0:
        raise ValueError("D must be non-negative")
    floor = 0.0 if lower is None else check_scalar("lower", lower)
    if not 0.0 <= floor <= 1.0:
        raise ValueError("lower must lie in [0, 1]")
    return variance_value(*_clip_units(D, C, K, b, floor))


def _clip_units(D, C, K, b, floor):
    """Return a multiplier and its variance unit. A saturated bound uses D alone."""
    cap = mu_bound(K, b)
    if D == 0:
        return 0., variance_scale(C)
    # cap >= 1. Compare by division at the top of the range and by
    # multiplication at the bottom, where C / cap could lose precision.
    if C >= D and (C >= cap * D if D < 1 else C / cap >= D):
        return 1 + cap, D
    if C <= -D or (C < 0 and floor > 0 and (D + C) / D <= floor):
        return floor, D
    scale = variance_scale(D, C)
    return D / scale + C / scale, scale


def overlap_floor(D: float, n: int) -> float:
    r"""Lower truncation ``tau_n = D / sqrt(n)`` of the default ``"overlap"`` rule.

    The floor keeps the standard error positive whenever ``D > 0`` and vanishes relative to ``D``,
    so it is inactive asymptotically whenever the limiting variance is positive.  The rate is a
    convention of this package, not a consequence of the variance bounds.

    Examples
    --------
    >>> from cvtrace import overlap_floor
    >>> overlap_floor(D=2.0, n=100)
    0.2
    """
    n = check_count("n", n)
    D = check_variance("D", D)
    if D < 0:
        raise ValueError("D must be non-negative")
    return check_variance("floor", np.longdouble(D) / sqrt(n))


def instability_ratio(D: float, C: float) -> float:
    """Diagnostic ``|C| / D``; large values mean the folds interact strongly.

    Undefined (``nan``) when ``D = 0``, where the losses carry no information about it.

    Examples
    --------
    >>> from cvtrace import instability_ratio
    >>> instability_ratio(D=2.0, C=-1.0)
    0.5
    """
    D, C = check_variance("D", D), check_variance("C", C)
    return abs(C) / D if D > 0 else float("nan")


def satterthwaite_df(
    losses: np.ndarray,
    q: np.ndarray,
    folds: np.ndarray | int,
    variance: float | None = None,
    truncate: bool = True,
) -> float:
    r"""Effective degrees of freedom of ``D + C`` from per-observation influence values.

    ``psi_k = b/(b-1) (e_k - fold mean)^2 - D + 2 (q_k - C)`` and
    ``nu = 2 V^2 / (sum psi_k^2 / (n (n-1)))``, truncated to ``[K-1, 1e6]``
    unless ``truncate=False``.  This is a moment-matching approximation, not an exact
    small-sample law.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import satterthwaite_df
    >>> losses = np.random.default_rng(0).normal(size=100)
    >>> 50 < satterthwaite_df(losses, np.zeros(100), 5) < 200
    True
    """
    losses, q = _finite("losses", losses), _extended("q", q)
    if losses.ndim != 1 or q.shape != losses.shape:
        raise ValueError("losses and q must be vectors of the same length")
    n = losses.size
    folds = _fold_table(folds, n)
    units = None if variance is None else (check_variance("variance", variance), 1.)
    return _influence_df(losses, q, folds, units, truncate)


def _scaled_sum(left, le, right, re):
    """Add two scalar or array terms with independent binary exponents."""
    x, xe = normalize(left)
    y, ye = normalize(right)
    xe += le
    ye += re
    if not x.any():
        return y, ye
    if not y.any():
        return x, xe
    exponent = max(xe, ye)
    with np.errstate(under="ignore"):
        return np.ldexp(x, xe - exponent) + np.ldexp(y, ye - exponent), exponent


def _influence_df(losses, q, folds, units, truncate):
    truncate = check_bool("truncate", truncate)
    K, b = folds.shape
    n = losses.size
    # Center each component in its own units. A constant trace, however
    # large, contributes exactly zero to the spread of the influence.
    qs, qe = normalize(q)
    dq = _center_columns(qs[:, None]).ravel()
    residual, ee = normalize(_fold_residuals(losses, folds))
    quadratic = residual**2 * b / (b - 1)
    psi_d = _center_columns(quadratic.reshape(-1, 1)).reshape(K, b)
    psi, pe = _scaled_sum(psi_d, 2 * ee, dq[folds], qe + 1)
    if units is None:
        # Retain the raw estimator's spread check when fluctuations dominate
        # the trace. A large common offset is not a measure of variation.
        mean_q = qs.mean()
        if np.max(abs(dq)) >= abs(mean_q):
            limit = sqrt(np.finfo(float).max) * sqrt(n * (n - 1)) / 2
            with np.errstate(over="ignore", under="ignore"):
                norm = np.ldexp(np.hypot.reduce(dq), qe - 2 * max(0, ee))
            if norm > limit:
                raise ValueError("influence spread exceeds the float64 range")
        v, ve = _scaled_sum(quadratic.mean(), 2 * ee, mean_q, qe)
    else:
        unit, scale = units
        multiplier, ue = np.frexp(np.longdouble(unit))
        mantissa, se = np.frexp(np.longdouble(scale))
        v, ve = multiplier * mantissa, int(ue) + int(se)
    peak = np.max(abs(psi))
    df = np.inf
    if peak:
        norm_sq = np.sum((psi / peak)**2)
        # Shift the final quotient only after taking its square in mantissa units.
        vm, vx = np.frexp(v)
        pm, px = np.frexp(peak)
        exponent = 2 * (int(ve) + int(vx) - pe - int(px))
        with np.errstate(over="ignore", under="ignore"):
            df = np.ldexp(2 * n * (n - 1) * (vm / pm)**2 / norm_sq, exponent)
    return float(np.clip(df, K - 1, 1e6)) if truncate else float(df)


def _log_interval(estimate, se, quantile):
    if estimate <= 0:
        raise ValueError("the log link needs a positive estimate")
    width = Fraction(float(se)) * Fraction(float(quantile)) / Fraction(float(estimate))
    if not width:
        return estimate, estimate
    try:
        half = float(width)
    except OverflowError:
        return 0., math.inf
    origin = math.log(estimate)
    upper = origin + half
    hi = math.inf if upper > math.log(np.finfo(float).max) else math.exp(upper)
    return min(estimate, math.exp(origin - half)), max(estimate, hi)


def studentized_interval(
    estimate: float, se: float, quantile: float, link: str = "identity"
) -> tuple[float, float]:
    """Interval that is symmetric on the ``identity``, ``log`` or ``logit`` scale.

    ``log`` suits non-negative losses and ``logit`` losses with values in ``[0, 1]``.
    The log link requires a positive estimate. Its endpoints are exponentiated
    separately in log coordinates and can round to zero or infinity.
    Both are delta-method transforms, so they agree with ``identity`` to first order.

    Examples
    --------
    >>> from cvtrace import studentized_interval
    >>> studentized_interval(0.5, se=0.125, quantile=2.0)
    (0.25, 0.75)
    """
    estimate = check_scalar("estimate", estimate)
    se, quantile = check_scalar("se", se), check_scalar("quantile", quantile)
    if se < 0 or quantile < 0:
        raise ValueError("need a finite estimate and non-negative se and quantile")
    if link == "log":
        return _log_interval(estimate, se, quantile)
    width = check_scalar("half-width", np.longdouble(quantile) * se)
    if link == "identity":
        # The closed interval contains exactly the floats in the centred band.
        # Move a rounded endpoint inward only if it overshot the exact sum.
        lo = check_scalar("lower", estimate - width)
        hi = check_scalar("upper", estimate + width)
        if fsum((lo, -estimate, width)) < 0:
            lo = nextafter(lo, estimate)
        if fsum((hi, -estimate, -width)) > 0:
            hi = nextafter(hi, estimate)
        return lo, hi
    if link == "logit":
        if not 0 < estimate < 1:
            raise ValueError("the logit link needs an estimate strictly between 0 and 1")
        half = check_scalar("logit half-width", width / (estimate * (1 - estimate)))
        return float(expit(logit(estimate) - half)), float(expit(logit(estimate) + half))
    raise ValueError(f"unknown link {link!r}; choose from {Links}")


# --------------------------------------------------------------------------- result
@dataclass(frozen=True)
class IntervalReport:
    """An interval together with how it was obtained.

    ``branch`` is ``"studentized"``, ``"zero_bridge"`` (finite-sample certificate for a rare
    bounded loss) or ``"undetermined"`` (zero within-fold variance and no loss range given).

    ``raw_variance`` is ``D + C`` before any truncation and ``cv_variance`` the value after it;
    ``truncated`` says which end of the range was hit, if any.  ``evaluation_variance`` is ``n``
    times the variance added by a finite evaluation set, and ``evaluation_source`` how it was
    obtained: ``"upper_bound"`` for ``D n / m``, ``"holdout_losses"`` for the direct estimate, or
    ``None``.  ``variance`` is the total ``cv_variance + evaluation_variance``.  The studentised
    half-width is ``quantile * sqrt(variance / n)``.  The other two branches do not use any of
    these variances (``uses_variance`` is false); there they are reported for information and
    ``truncated`` is ``None``.
    """

    lower: float
    upper: float
    level: float
    branch: str
    variance: float
    raw_variance: float
    truncated: str | None = None
    df: float | None = None
    cv_variance: float | None = None
    evaluation_variance: float = 0.0
    evaluation_source: str | None = None

    @property
    def uses_variance(self) -> bool:
        """Whether ``variance`` determined the width of the interval."""
        return self.branch == "studentized"

    @property
    def guarantee(self) -> str:
        """Kind of coverage statement behind the branch.

        ``"asymptotic"`` for the studentised interval, ``"finite_sample"`` for the certificate
        and ``"trivial"`` for an unbounded one.  The finite-sample statement concerns the
        certificate as a procedure, over the randomness of the whole sample.  It is not a
        statement given the training folds, nor given that this branch was chosen; the procedure
        that switches between the branches has asymptotic coverage.
        """
        return {"studentized": "asymptotic", "zero_bridge": "finite_sample"}.get(
            self.branch, "trivial"
        )

    @property
    def interval(self) -> tuple[float, float]:
        """``(lower, upper)``."""
        return self.lower, self.upper

    @property
    def width(self) -> float:
        """``upper - lower``."""
        return self.upper - self.lower


@dataclass(frozen=True)
class CVTraceResult:
    """Cross-validation estimate with its variance decomposition.

    ``D`` is the within-fold part, ``C`` the cross-fold trace, ``q`` the per-observation
    terms of the trace and ``column_sums`` the total effect of deleting each point.
    Use ``C`` directly. Its identity with the mean of ``q`` holds before output rounding.
    Results from the table and model APIs retain unrounded deletion totals when available.
    The four arrays (including ``folds``) are read-only snapshots. For extreme
    loss scales the variance can use extended precision where available.

    Fits are counted in two parts.  ``n_base_fits`` are the ones cross-validation needs anyway:
    ``K`` for one learner, ``2 K`` for a paired difference.  ``n_extra_fits`` are the refits made
    to estimate the variance or check a deletion formula. Analytic defaults need none.
    """

    losses: np.ndarray
    folds: np.ndarray
    D: float
    C: float
    q: np.ndarray
    column_sums: np.ndarray | None = None
    method: str = "analytic"
    n_base_fits: int = 0
    n_extra_fits: int = 0
    loss_bounds: tuple[float, float] | None = None
    info: dict = field(default_factory=dict)
    #: the deletions held training-fold preprocessing fixed, so ``column_sums`` misses its effect
    frozen_preprocessing: bool = False
    #: the K fitted models, kept on request
    fits: tuple | None = field(default=None, repr=False, compare=False)

    _default_clip: bool | str = field(default=True, repr=False, compare=False)
    _default_holdout: tuple = field(default=(None, None), repr=False, compare=False)
    _exact_columns: tuple | None = field(default=None, repr=False, compare=False)
    _exact_losses: tuple | None = field(default=None, repr=False, compare=False)
    _exact_q: tuple | None = field(default=None, repr=False, compare=False)

    def __post_init__(self):
        losses = _finite("losses", self.losses)
        if losses.ndim != 1:
            raise ValueError("losses must be a vector")

        def snapshot(name, values):
            owned = values.copy()
            owned.flags.writeable = False
            object.__setattr__(self, name, owned)

        snapshot("losses", losses)
        snapshot("folds", _fold_table(self.folds, losses.size))
        for name in ("q", "column_sums"):
            if name == "column_sums" and self.column_sums is None:
                continue
            values = _extended(name, getattr(self, name))
            if values.shape != losses.shape:
                raise ValueError(f"{name} must have the same shape as losses")
            snapshot(name, values)
        # dataclasses.replace may supply new observations or totals. Never reuse
        # exact data when the corresponding public snapshot has changed.
        for key, array in (("_exact_columns", self.column_sums), ("_exact_losses", losses),
                           ("_exact_q", self.q)):
            exact = getattr(self, key)
            if exact is None:
                continue
            if array is None or len(exact) != array.size or any(
                (float(x) if key == "_exact_losses" else _ratio_value(x)) != v
                for x, v in zip(exact, array, strict=True)
            ):
                object.__setattr__(self, key, None)
        object.__setattr__(self, "info", dict(self.info))
        object.__setattr__(self, "D", check_variance("D", self.D))
        object.__setattr__(self, "C", check_variance("C", self.C))
        if self.D < 0:
            raise ValueError("D must be non-negative")
        check_scalar("estimate", self.estimate)
        for name in ("n_base_fits", "n_extra_fits"):
            object.__setattr__(self, name, check_count(name, getattr(self, name), 0))
        frozen = check_bool("frozen_preprocessing", self.frozen_preprocessing)
        metadata = check_bool("frozen_preprocessing", self.info.get("frozen_preprocessing", False))
        object.__setattr__(self, "frozen_preprocessing", frozen or metadata)
        if self.loss_bounds is not None:
            object.__setattr__(self, "loss_bounds", self._bridge(self.loss_bounds, 0.95).bounds)

    def _observations(self):
        if self._exact_losses is None:
            return _fractions(self.losses)
        return np.asarray(self._exact_losses, dtype=object)

    def _effects(self):
        if self._exact_columns is None:
            return _fractions(self.column_sums)
        return np.asarray(self._exact_columns, dtype=object)

    def _bridge(self, bounds, level) -> ZeroBridge:
        bridge = ZeroBridge(bounds, level)
        bridge._check_bounds(self.losses)
        return bridge

    @classmethod
    def from_table(cls, losses, delta, folds, **kwargs) -> CVTraceResult:
        """Build a result from a full deletion table on a common user-supplied loss scale.

        Pass frozen_preprocessing=True if the table freezes learned transformations.
        Both fit counts default to zero. Supply n_base_fits and n_extra_fits to
        account for work done outside the library when building the table.
        """
        losses = _finite("losses", losses).copy()
        folds = _fold_table(folds, losses.size).copy()
        columns = np.array(delta, dtype=float)
        if columns.shape != (losses.size, losses.size):
            raise ValueError("delta must be an n x n table")
        for rows in folds:
            columns[np.ix_(rows, rows)] = 0.0
        totals, sums = _trace_sums(lambda t, s: columns[np.ix_(folds[t], folds[s])], folds)
        D = _pooled_variance(losses, folds)
        # Keep the same rational state as a model run. The rounded rows can agree
        # to the last bit even when their exact spread determines the calibration.
        return cls(losses, folds, D, totals.mean(), totals.rows(), sums.rows(),
                   _exact_columns=tuple(sums.values),
                   _exact_losses=tuple(_fractions(losses)),
                   _exact_q=tuple(totals.values), **kwargs)

    @property
    def K(self) -> int:
        """Number of folds."""
        return self.folds.shape[0]

    @property
    def b(self) -> int:
        """Rows per fold."""
        return self.folds.shape[1]

    @property
    def n(self) -> int:
        """Number of held-out losses."""
        return self.losses.size

    @property
    def n_fits(self) -> int:
        """All model fits, ``n_base_fits + n_extra_fits``."""
        return self.n_base_fits + self.n_extra_fits

    @property
    def zero_retrain(self) -> bool:
        """True when no extra fits were recorded. Manual tables default to zero
        recorded fits regardless of how the caller produced the table.
        """
        return self.n_extra_fits == 0

    @property
    def estimate(self) -> float:
        """Cross-validation estimate."""
        if self._exact_losses is not None:
            return float(sum(self._exact_losses) / self.n)
        return _loss_mean(self.losses)

    @property
    def fold_means(self) -> np.ndarray:
        """Mean held-out loss of every fold."""
        if self._exact_losses is not None:
            return np.array([float(sum(row) / self.b) for row in self._observations()[self.folds]])
        return np.array([_loss_mean(row) for row in self.losses[self.folds]])

    @property
    def instability(self) -> float:
        """Diagnostic ``|C| / D``, see :func:`instability_ratio`."""
        return instability_ratio(self.D, self.C)

    @property
    def raw_variance(self) -> float:
        """``D + C`` exactly as estimated; it can be negative."""
        scale = variance_scale(self.D, self.C)
        return variance_value(self.D / scale + self.C / scale, scale)

    def variance(self, clip: bool | str = ..., lower: float | None = None) -> float:
        r"""Estimate of ``n * Var(CV estimate - average fitted risk)``.

        Parameters
        ----------
        clip
            ``True`` or ``"overlap"`` (default)
                ``min(max(D + C, tau_n), (1 + mu_{K,b}) D)`` with ``tau_n = D / sqrt(n)``, see
                :func:`overlap_floor`. For ``method="subsample"`` use ``tau_n = D`` to keep
                sampling noise in a negative ``C`` from shortening the interval.
            ``"proved"``
                Projection on ``[0, (1 + mu_{K,b}) D]``, the range proved for the population
                quantities with ``D`` plugged in; see :func:`clip_variance`.
            ``False``
                ``D + C`` untouched, negative values included.
        lower
            Replaces the lower end by ``lower * D``.
        """
        return variance_value(*self._variance_units(clip, lower))

    def _variance_units(self, clip, lower=None):
        clip = _check_clip(self._default_clip if clip is ... else clip)
        if clip is False:
            scale = variance_scale(self.D, self.C)
            return self.D / scale + self.C / scale, scale
        if lower is not None:
            floor = check_scalar("lower", lower)
            if not 0 <= floor <= 1:
                raise ValueError("lower must lie in [0, 1]")
        elif clip == "proved":
            floor = 0.
        else:
            floor = 1. if self.method == "subsample" else 1 / sqrt(self.n)
        return _clip_units(self.D, self.C, self.K, self.b, floor)

    def truncation(self, clip: bool | str = ..., lower: float | None = None) -> str | None:
        """``"lower"`` or ``"upper"`` when :meth:`variance` moved ``D + C``, else ``None``."""
        used, scale = self._variance_units(clip, lower)
        common = variance_scale(self.D, self.C)
        used = used * (np.longdouble(scale) / common)
        raw = self.D / common + self.C / common
        return None if used == raw else ("lower" if used > raw else "upper")

    def expected_risk_variance(self, population: int | None = None) -> float:
        """Estimate of ``n * Var(CV estimate - mu_L)`` with ``mu_L`` the *expected* risk.

        Uses the within-fold variance of ``loss + total effect of deleting the point``.  Valid
        to first order for smooth learners in fixed dimension; for ridge in proportional
        dimension use :func:`cvtrace.fixed_risk_variance`.

        If the sample was drawn without replacement from ``population`` cases and ``mu_L``
        averages over such draws, the variance shrinks by ``1 - n / population``.

        The feature space must be fixed.  When features are standardised inside every training
        fold and the deletions hold the fold's means and scales fixed, each deletion misses a
        term of order ``1/L``.  Summed over a column these terms are of order one, so the result
        would be wrong in the limit; this case is an error.
        """
        if self.column_sums is None:
            raise ValueError("this needs the deletion effect of every point")
        if self.frozen_preprocessing:
            raise ValueError(
                "expected_risk_variance needs a fixed feature space, but the features were "
                "standardised in every training fold and the analytic deletions hold the means and "
                "scales fixed, which drops a first-order term; use method='refit', or "
                "standardise once with statistics that do not depend on the sample"
            )
        corrected = (self._observations() + self._effects())[self.folds]
        residuals = corrected - corrected.sum(axis=1, keepdims=True) / self.b
        variance = sum(x*x for x in residuals.flat) / (self.n - self.K)
        if population is not None:
            population = check_count("population", population, self.n)
            variance *= Fraction(population - self.n, population)
        return check_variance("expected risk", _ratio_value(variance))

    def evaluation_variance(self, m: int | None = None, losses=None) -> float:
        r"""``n`` times the variance added when the target is a mean loss over ``m`` new cases.

        All ``K`` models are scored on the same ``m`` cases, so given the models the noise is
        that of the fold-averaged loss ``g(Z) = mean_k loss(f_k, Z)``, namely ``Var(g) / m``.

        Parameters
        ----------
        m
            Number of held-out cases.  Without ``losses`` the result is ``D n / m``, a
            conservative approximation and not an identity: by Jensen's inequality
            ``Var(g) <= mean_k Var(loss(f_k, Z))``, and ``D`` is an unbiased estimate of the
            expected value of the right side.  The gap is
            ``sum_{s<t} Var(loss(f_s, Z) - loss(f_t, Z)) / K^2``.
        losses
            ``(K, m)`` losses of the ``K`` models on the held-out cases, or their average over the
            models with shape ``(m,)``.  The result is then the unbiased estimate
            ``n / m * Var_m(mean_k losses[k])``. Constant observations give zero
            estimated noise. ZeroBridge still accounts for sampling m independent
            cases because the population variance may be positive.
        """
        unit, factor = self._evaluation_terms(m, losses)
        return variance_value(unit, factor)

    def _evaluation_terms(self, m, losses):
        if losses is None:
            m = check_count("finite_holdout", m)
            return self.D, np.longdouble(self.n) / m
        losses = _check_inference(self.K, True, m, losses, None)
        noise = _noise_ratio(losses) * self.n
        evaluation = _ratio_value(noise)
        if not noise or np.finfo(np.longdouble).tiny <= evaluation < np.inf:
            return evaluation, 1
        # Split the exponent between two factors if their product leaves the host range.
        half = (noise.numerator.bit_length() - noise.denominator.bit_length()) // 2
        power = Fraction(2)**half
        return _ratio_value(noise / power), _ratio_value(power)

    def _total_units(self, clip, noise, factor):
        used, scale = self._variance_units(clip)
        if noise == 0:
            return used, scale
        if used == 0:
            return noise, factor
        # Sum the reported components so summaries agree down to the last bit.
        # When either one leaves the host range, keep both in normalized units.
        cv, evaluation = variance_value(used, scale), variance_value(noise, factor)
        tiny = np.finfo(np.longdouble).tiny
        if all(np.isfinite(x) and (abs(x) >= tiny or not unit)
               for x, unit in ((cv, used), (evaluation, noise))):
            common = variance_scale(cv, evaluation)
            return cv / common + evaluation / common, common
        common = max(scale, variance_scale(noise))
        return used * (scale / common) + (noise / common) * factor, common

    def holdout_variance(
        self, m: int | None = None, clip: bool | str = ..., losses=None
    ) -> float:
        """``n`` times the variance when the target is a mean loss over ``m`` further cases.

        This is ``variance(clip) + evaluation_variance(m, losses)``.  With ``m`` alone it is the
        conservative approximation ``V + D n / m``; with the held-out ``losses`` the noise of the
        shared evaluation set is estimated directly.  The cross-fold trace is unaffected.
        """
        return variance_value(*self._total_units(clip, *self._evaluation_terms(m, losses)))

    def standard_error(
        self, clip: bool | str = ..., finite_holdout: int | None = None, holdout_losses=None
    ) -> float:
        """Standard error; a negative untruncated variance counts as zero here."""
        if finite_holdout is None and holdout_losses is None:
            finite_holdout, holdout_losses = self._default_holdout
        if finite_holdout is None and holdout_losses is None:
            return scaled_se(*self._variance_units(clip), self.n)
        terms = self._evaluation_terms(finite_holdout, holdout_losses)
        return scaled_se(*self._total_units(clip, *terms), self.n)

    def df(self, clip: bool | str = ..., truncate: bool = True) -> float:
        """Degrees of freedom of the studentised interval."""
        units = self._variance_units(clip)
        if self._exact_losses is None and self._exact_q is None:
            return _influence_df(self.losses, self.q, self.folds, units, truncate)
        truncate = check_bool("truncate", truncate)
        e = self._observations()[self.folds]
        residual = e - e.sum(axis=1, keepdims=True) / self.b
        q = _fractions(self.q) if self._exact_q is None else np.array(self._exact_q)
        influence = residual**2 * Fraction(self.b, self.b - 1) + 2 * q[self.folds]
        influence -= sum(influence.flat) / self.n
        norm = sum(x*x for x in influence.flat)
        v = math.prod(Fraction(*x.as_integer_ratio()) for x in units)
        df = _ratio_value(2 * self.n * (self.n - 1) * v**2 / norm) if norm else math.inf
        return float(np.clip(df, self.K - 1, 1e6) if truncate else df)

    def interval(self, level: float = 0.95, **options) -> tuple[float, float]:
        """Two-sided interval for the average risk of the ``K`` fitted models.

        The options are those of :meth:`interval_report`, which also says how the interval was
        obtained.
        """
        return self.interval_report(level, **options).interval

    def interval_report(
        self,
        level: float = 0.95,
        link: str = "identity",
        df: str | float = "satterthwaite",
        clip: bool | str = ...,
        finite_holdout: int | None = None,
        loss_bounds: tuple[float, float] | None = None,
        holdout_losses=None,
    ) -> IntervalReport:
        """Interval for the average fitted risk, with its provenance.

        Parameters
        ----------
        link
            ``"identity"`` permits signed losses. ``"log"`` requires nonnegative losses and
            ``"logit"`` requires losses in ``[0, 1]``.
        df
            ``"satterthwaite"``, ``"normal"`` or a positive number of degrees of freedom.  The
            approximation describes ``D + C`` and ignores the noise of a finite evaluation set.
        clip
            Truncation of the variance, see :meth:`variance`.
        finite_holdout
            Number ``m`` of held-out cases when the target is a mean loss over ``m`` cases that
            were not used in cross-validation, instead of the exact risk.  Adds the conservative
            ``D n / m``; see :meth:`evaluation_variance`.
        loss_bounds
            Known range of the loss; overrides the attribute of the same name.  If the loss is
            so rare that ``n D <= a_n B^2``, or the estimate sits at an end of the range, the
            interval comes from :class:`cvtrace.ZeroBridge`. This also applies
            when the original variance underflows or is subnormal.
        holdout_losses
            The losses on those ``m`` cases, ``(K, m)`` or averaged over the models ``(m,)``.
            Replaces ``D n / m`` by a direct estimate; ``finite_holdout`` may then be omitted.
        """
        level, df = check_level(level), check_df(df)
        if link not in Links:
            raise ValueError(f"unknown link {link!r}; choose from {Links}")
        if link != "identity" and (
            self.losses.min() < 0 or (link == "logit" and self.losses.max() > 1)
        ):
            raise ValueError(f"link={link!r} needs losses in its range")
        raw, used = self.raw_variance, self.variance(clip)
        if finite_holdout is None and holdout_losses is None:
            finite_holdout, holdout_losses = self._default_holdout
        noise, source = 0.0, None
        total_units = self._variance_units(clip)
        if finite_holdout is not None or holdout_losses is not None:
            terms = self._evaluation_terms(finite_holdout, holdout_losses)
            noise = variance_value(*terms)
            total_units = self._total_units(clip, *terms)
            source = "upper_bound" if holdout_losses is None else "holdout_losses"
            if finite_holdout is None:
                finite_holdout = np.shape(holdout_losses)[-1]
        parts = dict(cv_variance=used, evaluation_variance=noise, evaluation_source=source)
        total = variance_value(*total_units)
        bounds = loss_bounds if loss_bounds is not None else self.loss_bounds
        if bounds is not None:
            bridge = self._bridge(bounds, level)
            ordered = self.losses[self.folds].ravel()
            rare = bridge.applies(ordered, self.D, self.n, K=self.K)
            # A subnormal D can also mean the trace products lost precision.
            # The range-based certificate needs neither C nor q.
            if rare or self.D < np.finfo(float).tiny:
                lo, hi = bridge.interval(ordered, self.D, self.K, self.b, finite_holdout)
                return IntervalReport(lo, hi, level, "zero_bridge", total, raw, **parts)
        elif self.D == 0:
            return IntervalReport(*UNBOUNDED, level, "undetermined", total, raw, **parts)
        tail = (1 - level) / 2
        if df == "normal":
            freedom, quantile = np.inf, norm.isf(tail)
        else:
            freedom = self.df(clip) if df == "satterthwaite" else df
            quantile = student_t.isf(tail, freedom)
        se = scaled_se(*total_units, self.n)
        if se == 0:
            warnings.warn(
                "the untruncated variance is not positive, so the interval has width zero; "
                "use clip='overlap'", RuntimeWarning, stacklevel=2,
            )
        lo, hi = studentized_interval(self.estimate, se, float(quantile), link)
        return IntervalReport(
            float(lo), float(hi), level, "studentized", total, raw, self.truncation(clip),
            float(freedom), **parts,
        )

    def summary(self, level: float = 0.95, **options) -> dict:
        """Strict JSON with null for nonfinite values and strings for finite extended values."""
        report = self.interval_report(level, **options)
        result = {
            "estimate": self.estimate, "lower": report.lower, "upper": report.upper,
            "level": float(report.level), "branch": report.branch, "D": self.D, "C": self.C,
            "raw_variance": report.raw_variance, "variance": report.variance,
            "cv_variance": report.cv_variance, "evaluation_variance": report.evaluation_variance,
            "truncated": report.truncated, "instability": self.instability,
            "mu": mu_bound(self.K, self.b), "df": report.df, "n": self.n, "K": self.K,
            "method": self.method, "n_base_fits": self.n_base_fits,
            "n_extra_fits": self.n_extra_fits, "n_fits": self.n_fits,
        }
        for name, value in result.items():
            if isinstance(value, float | np.floating):
                number = float(value)
                if np.isfinite(value) and (not isfinite(number) or (value and not number)):
                    result[name] = np.format_float_scientific(value, unique=True)
                else:
                    result[name] = number if isfinite(number) else None
        return result
