r"""Inference for the winner of a cross-validated grid search.

The candidate with the smallest cross-validation error is reported, and the interval is
corrected for that choice.  Conditioning on the winner truncates the normal law of the winning
estimate at the distances where a competitor would have won; competitors that nearly tie are
the ones that matter.

At an exact tie the conditional law is degenerate and the conditional interval has no finite
length.  The simultaneous band over all candidates remains valid there, and the ``"joint"``
interval, which intersects the two, reduces to it.
"""

from __future__ import annotations

import math
import warnings
from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction

import numpy as np
from scipy.optimize import brentq
from scipy.special import erfcx, ndtr, ndtri, ndtri_exp

from .._checks import (
    check_bool,
    check_count,
    check_finite,
    check_level,
    check_variance,
    scaled_se,
    variance_value,
)
from ..core import (
    CVTraceResult,
    _extended,
    _fold_table,
    _fractions,
    _ratio_value,
    _standard_error,
)

__all__ = [
    "GridSelection", "joint_quantiles", "select_winner", "simultaneous_quantile",
    "truncated_quantiles", "truncation_limits",
]

_SPAN = 1e8  # conditional limits beyond this many standard errors count as infinite


def _log_normal_mass(t: float, width: float) -> float:
    """``log`` of ``int_0^width exp(t x - x^2/2) dx``."""
    if t < 0:
        near = erfcx(-t / math.sqrt(2))
        far = 0.0
        if not math.isinf(width):
            far = math.exp(t * width - width * width / 2) * erfcx((width - t) / math.sqrt(2))
        if near - far <= 1e-9 * near:  # very short interval: the integrand is flat
            return math.log(width) + t * width / 2
        return 0.5 * math.log(math.pi / 2) + math.log(near - far)
    if width < t:
        return width * (t - width / 2) + _log_normal_mass(width - t, width)
    both = math.erf(t / math.sqrt(2)) + math.erf((width - t) / math.sqrt(2))
    return t * t / 2 + 0.5 * math.log(math.pi / 2) + math.log(both)


def _truncated_quantile(left: float, right: float, p: float) -> float:
    def excess(t):
        return _log_normal_mass(t, left) - _log_normal_mass(-t, right) - math.log(p / (1 - p))

    low, high = -4.0, 4.0
    while excess(low) > 0:
        low *= 2
        if low < -_SPAN:
            return -math.inf
    while excess(high) < 0:
        high *= 2
        if high > _SPAN:
            return math.inf
    return brentq(excess, low, high, xtol=1e-12)


def truncated_quantiles(left: float, right: float, level: float = 0.95) -> tuple[float, float]:
    """Pivot quantiles for a standard normal seen only within ``left`` below / ``right`` above.

    ``left`` and ``right`` are the non-negative distances from the observed value to the
    truncation points.  Both infinite gives the usual normal quantiles.  A distance of zero is an
    exact tie; no finite conditional interval exists and ``(-inf, inf)`` is returned.
    """
    tail = (1 - check_level(level)) / 2
    if math.isnan(left) or math.isnan(right) or min(left, right) < 0:
        raise ValueError("truncation distances must be non-negative")
    if math.isinf(left) and math.isinf(right):
        return float(ndtri(tail)), float(-ndtri(tail))
    if min(left, right) < 1 / _SPAN:
        return -math.inf, math.inf
    return _truncated_quantile(left, right, tail), -_truncated_quantile(right, left, tail)


def simultaneous_quantile(n_candidates: int, level: float = 0.95) -> float:
    """Bonferroni normal quantile that holds for all candidates at once."""
    n_candidates = check_count("n_candidates", n_candidates)
    return float(-ndtri((1 - check_level(level)) / (2 * n_candidates)))


def joint_quantiles(
    left: float, right: float, n_candidates: int, level: float = 0.95, split: float = 0.1
) -> tuple[float, float]:
    """Truncated quantiles intersected with a simultaneous normal band.

    A fraction ``split`` of the error is spent on a Bonferroni band over all candidates.  The
    result is never wider than that band, whereas the purely conditional interval can be
    arbitrarily long when a competitor nearly ties.  Just before a tie the truncated law pushes
    both quantiles to the same end of the band; the range is then extended to contain zero, so
    that the interval always contains the estimate, which can only raise its coverage.  At an
    exact tie the result is the band that spends the whole error,
    :func:`simultaneous_quantile`.
    """
    n_candidates = check_count("n_candidates", n_candidates)
    alpha = 1 - check_level(level)
    if math.isnan(left) or math.isnan(right) or min(left, right) < 0:
        raise ValueError("truncation distances must be non-negative")
    if not 0 < float(split) < 1:
        raise ValueError("split must lie in (0, 1)")
    split = float(split)
    if min(left, right) < 1 / _SPAN:
        whole = simultaneous_quantile(n_candidates, level)
        return -whole, whole
    first = split * alpha
    second = alpha * (1 - split) / (1 - first)
    log_tail = math.log(split) + math.log(alpha) - math.log(2 * n_candidates)
    band = float(-ndtri_exp(log_tail))

    def solve(left, right):
        p = second / 2

        def excess(t):
            lo, hi = max(-band, t - left), min(band, t + right)
            below = ndtr(t) - ndtr(lo) if t <= 0 else ndtr(-lo) - ndtr(-t)
            above = ndtr(-t) - ndtr(-hi) if t >= 0 else ndtr(hi) - ndtr(t)
            return (1 - p) * below - p * above

        return brentq(excess, -band, band, xtol=2e-14)

    return min(solve(left, right), 0.0), max(-solve(right, left), 0.0)


@dataclass(frozen=True)
class TruncationReport:
    """Truncation distances and how they were obtained."""

    limits: tuple[float, float]
    exact_tie: bool
    capped: tuple[int, ...]  #: candidates whose covariance slope exceeded the Cauchy-Schwarz bound


def truncation_limits(
    losses: np.ndarray, column_sums: np.ndarray, folds: np.ndarray, winner: int, variance: float,
    screen: bool = False,
) -> TruncationReport:
    """Standardised distances at which another candidate would overtake the winner.

    ``losses`` and ``column_sums`` have one row per candidate.  For a competitor with mean loss
    gap ``g`` and estimated covariance ``M`` between that gap and the winning estimate, the
    distance is ``g sqrt(n s^2) / |M|``, where ``s^2`` is ``variance``.

    ``M`` and the variances come from different plug-in estimates, so ``M^2 <= s^2 Var(gap)`` can
    fail in the sample.  It is enforced by reducing ``|M|``, with the variance of the gap taken
    from its loss differences corrected for deletions.  A competitor with the same mean loss but
    different losses is an exact tie and gives distance zero.  A competitor with identical losses
    and deletion effects is the same learner and is ignored.

    With ``screen=True`` candidates farther than ``log n`` standard errors are ignored.
    """
    screen = check_bool("screen", screen)
    variance = check_variance("variance", variance)
    sd = np.sqrt(np.longdouble(max(variance, 0.)))
    losses = check_finite("losses", losses)
    column_sums = _extended("column sums", column_sums)
    if losses.ndim != 2 or column_sums.shape != losses.shape:
        raise ValueError("losses and column sums must have matching candidate rows")
    return _truncation_limits(losses, column_sums, folds, winner, sd, screen)


def _truncation_limits(losses, column_sums, folds, winner, sd, screen):
    """Use exact corrected contrasts, taking the root only for the final distance."""
    if losses.dtype != object:
        losses = _fractions(losses)
    if column_sums.dtype != object:
        column_sums = _fractions(column_sums)
    winner = check_count("winner", winner, 0)
    if winner >= len(losses):
        raise ValueError("winner index out of range")
    n = losses.shape[1]
    folds = _fold_table(folds, n)
    K, b = folds.shape

    def center(values):
        rows = values[folds]
        return rows - rows.sum(axis=1, keepdims=True) / b

    centred = center(losses[winner])
    variance = Fraction(*sd.as_integer_ratio())**2
    left = right = math.inf
    tie, capped = False, []
    for g in range(len(losses)):
        if g == winner or (np.array_equal(losses[g], losses[winner]) and
                           np.array_equal(column_sums[g], column_sums[winner])):
            continue
        gaps = losses[g] - losses[winner]
        gap = sum(gaps) / n
        if gap <= 0:
            tie, left, right = True, 0.0, 0.0
            continue
        contrast = center(gaps + column_sums[g] - column_sums[winner])
        # covariance of the gap with the winning estimate, and its largest square by Cauchy-Schwarz
        slope = (contrast * centred).sum() / (n - K)
        bound_sq = variance * (contrast**2).sum() / (n - K)
        slope_sq = slope**2
        if slope_sq > bound_sq:
            slope_sq = bound_sq
            capped.append(g)
        if not slope_sq:
            continue
        distance = float(_ratio_value(gap**2 * n * variance / slope_sq, root=True))
        if screen and distance > math.log(n):
            continue
        if slope > 0:
            left = min(left, distance)
        else:
            right = min(right, distance)
    return TruncationReport((left, right), tie, tuple(capped))


@dataclass(frozen=True)
class GridSelection:
    """Winner of a grid search together with its selection-aware intervals.

    ``winner_locked`` says whether the winner stays the same after removing any single
    observation from the whole experiment, both as a training point and as a scored point, to
    first order in the deletions.  ``winner_locked_training`` keeps the scored points fixed.
    Both require the winner to be the only minimiser, before and after every removal: a tie for
    the smallest error is decided by the order of the candidates and counts as not locked.
    """

    results: tuple[CVTraceResult, ...]
    winner: int
    limits: tuple[float, float] | None
    winner_locked: bool | None
    winner_locked_training: bool | None
    #: variance of the winner used for the truncation limits and for every interval
    variance_used: float
    exact_tie: bool = False
    capped: tuple[int, ...] = field(default=())
    _se: float | None = field(default=None, repr=False)

    @property
    def result(self) -> CVTraceResult:
        """Cross-validation of the winner."""
        return self.results[self.winner]

    @property
    def estimate(self) -> float:
        """Cross-validation estimate of the winner, not corrected for the selection."""
        return self.result.estimate

    @property
    def n_base_fits(self) -> int:
        """Fits of cross-validation over the whole grid."""
        return sum(r.n_base_fits for r in self.results)

    @property
    def n_extra_fits(self) -> int:
        """Fits beyond cross-validation over the whole grid."""
        return sum(r.n_extra_fits for r in self.results)

    @property
    def standard_error(self) -> float:
        """Standard error of ``estimate`` from ``variance_used``."""
        if self._se is not None:
            return self._se
        return _standard_error(self.variance_used, self.result.n)

    @property
    def frozen_preprocessing(self) -> bool:
        """Frozen candidates leave both lock diagnostics and truncation limits unavailable."""
        return any(r.frozen_preprocessing for r in self.results)

    def _require_limits(self):
        if self.limits is None:
            raise ValueError(
                "conditional selection with frozen preprocessing misses first-order effects; "
                "use method='refit' or a simultaneous interval"
            )

    def interval(self, level: float = 0.95, kind: str = "joint") -> tuple[float, float]:
        """Interval for the average fitted risk of the winner.

        ``kind`` is ``"joint"`` (default), ``"truncated"`` (conditional on the winner, unbounded
        at an exact tie), ``"simultaneous"`` (Bonferroni over the grid) or ``"naive"`` (no
        correction for selection). These are normal approximations. They do not
        inherit the winner's single-model ZeroBridge certificate for rare losses.
        """
        check_level(level)
        if kind in ("joint", "truncated"):
            self._require_limits()
        if kind == "joint":
            lo, hi = joint_quantiles(*self.limits, len(self.results), level)
        elif kind == "truncated":
            lo, hi = truncated_quantiles(*self.limits, level)
        elif kind == "simultaneous":
            hi = simultaneous_quantile(len(self.results), level)
            lo = -hi
        elif kind == "naive":
            lo, hi = truncated_quantiles(math.inf, math.inf, level)
        else:
            raise ValueError("kind must be 'joint', 'truncated', 'simultaneous' or 'naive'")
        result = self.result
        if result.loss_bounds is not None:
            bridge = result._bridge(result.loss_bounds, level)
            ordered = result.losses[result.folds].ravel()
            rare = bridge.applies(ordered, result.D, result.n, K=result.K)
            if rare or result.D < np.finfo(float).tiny:
                warnings.warn(
                    "The winner qualifies for ZeroBridge. Grid intervals use a normal "
                    "approximation without the single-model certificate.",
                    UserWarning, stacklevel=2,
                )
        se = self.standard_error
        if self.result.D == 0 or se == 0:
            return -math.inf, math.inf
        return self.estimate - hi * se, self.estimate - lo * se

    def median_unbiased_estimate(self) -> float:
        """Estimate whose conditional median is the target, given the winner.

        Undefined (``nan``) at an exact tie.
        """
        self._require_limits()
        if self.exact_tie:
            return math.nan
        if all(map(math.isinf, self.limits)):
            return self.estimate
        return self.estimate - _truncated_quantile(*self.limits, 0.5) * self.standard_error


def select_winner(
    results: Sequence[CVTraceResult], clip: bool | str = "overlap", screen: bool = False,
    *, allow_custom_loss_mismatch: bool = False,
) -> GridSelection:
    """Select the candidate with the smallest CV error among results on common folds.

    ``clip`` is the truncation rule for the winner's variance; the same value is used for the
    truncation limits and for the intervals.

    Candidates must report the same loss.  Exactly equal errors go to the first candidate, as in
    ``numpy.argmin``.  The deletion effects of ``Standardized`` candidates hold the standardisation
    fixed unless refitted. Such results allow naive and simultaneous intervals only.
    For unknown custom scales, verify compatibility and set allow_custom_loss_mismatch=True.
    Untagged manual tables are assumed to share the same user-supplied scale.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import cv_trace, select_winner
    >>> from cvtrace.models import Ridge
    >>> rng = np.random.default_rng(0)
    >>> X = rng.normal(size=(100, 5))
    >>> y = 3 * X[:, 0] + rng.normal(size=100)
    >>> found = select_winner([cv_trace(Ridge(lam), X, y) for lam in (100.0, 0.01)])
    >>> low, high = found.interval()
    >>> found.winner, low < found.estimate < high
    (1, True)
    """
    allow_custom_loss_mismatch = check_bool(
        "allow_custom_loss_mismatch", allow_custom_loss_mismatch
    )
    screen = check_bool("screen", screen)
    results = tuple(results)
    if len(results) < 2:
        raise ValueError("need at least two candidates")
    folds = results[0].folds
    if any(not np.array_equal(r.folds, folds) for r in results):
        raise ValueError("all candidates must use the same folds")
    if any(r.column_sums is None for r in results):
        raise ValueError("selection needs the deletion effect of every point for every candidate")
    # A grid made solely of untagged manual tables has one caller-defined scale.
    # Mixing a manual table with tagged results requires a label or explicit opt-in.
    tagged = any("loss" in r.info for r in results)
    scales = {r.info.get("loss") for r in results} if tagged else set()
    if None in scales and not allow_custom_loss_mismatch:
        raise ValueError("unknown loss scale; verify it and set allow_custom_loss_mismatch=True")
    scales.discard(None)
    if len(scales) > 1:
        raise ValueError(f"the candidates report different losses: {sorted(scales)}")
    losses = np.stack([r._observations() for r in results])
    sums = np.stack([r._effects() for r in results])
    winner = min(range(len(results)), key=lambda g: sum(losses[g]))
    n = losses.shape[1]
    units, scale = results[winner]._variance_units(clip)
    variance = variance_value(units, scale)
    se = scaled_se(units, scale, n)
    if any(r.frozen_preprocessing for r in results):
        return GridSelection(results, winner, None, None, None, variance, _se=se)
    sd = np.sqrt(max(units, 0.)) * np.sqrt(scale)
    report = _truncation_limits(losses, sums, folds, winner, sd, screen)
    locked = training = True
    for g in range(len(results)):
        if g == winner:
            continue
        gaps = losses[g] - losses[winner]
        effects = sums[g] - sums[winner]
        total = sum(gaps)
        scale = np.abs(gaps).sum()
        tol = Fraction(n + 3, 1 << 52)
        if total <= tol * scale:
            locked = training = False
            break
        rounding = tol * (scale + np.abs(effects))
        training &= bool(np.all(total - effects > rounding))
        locked &= bool(np.all(total - gaps - effects > rounding))
    return GridSelection(
        results, winner, report.limits, locked, training, variance, report.exact_tie, report.capped,
        _se=se,
    )
