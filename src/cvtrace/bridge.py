r"""Finite-sample certificates for bounded losses that are rare or constant.

A studentised interval needs a variance estimate that has settled.  When every held-out loss is
zero, when every held-out loss is the largest possible one, or when only a handful of points differ
from the rest, the empirical variance says nothing about the risk and an interval of width zero
would be wrong.  For losses with a known range ``[lo, hi]`` of length ``B`` the following bounds
hold for every sample size and do not use the cross-fold trace at all.  Write ``b`` for the fold
size, ``R`` for the average risk of the ``K`` fitted models, ``r`` for the cross-validation estimate
and measure both from ``lo``.

The probabilities are over the whole sample.  For one fold, the ``b`` held-out losses are
independent given the training data *of that fold*, which gives a bound for that fold; the ``K``
bounds are then combined by convexity or a union bound, whatever the dependence between folds.
There is no statement given all training folds at once, because together they are the whole sample.

*Zero event.*  ``P(r = 0 and R > B log(1/a) / b) <= a``.

*Full event.*  ``P(r = B and R < B - B log(1/a) / b) <= a``.  This is the zero event of the loss
measured downwards from ``hi``.  A classifier that is wrong on every row has within-fold variance
zero like one that is right on every row, and gets the mirrored interval.

*Exponential moments.*  For each fixed ``s > 0``, with probability at least ``1 - a`` on each side,

.. math::
    R\le\frac{s r+B\log(1/a)/b}{1-e^{-s}},\qquad R\ge\frac{s r-B\log(1/a)/b}{e^{s}-1}.

*Empirical Bernstein* (Maurer and Pontil in each fold, a union bound over folds and sides,
Jensen for the average of the fold standard deviations):

.. math::
    |R-r|\le\sqrt{2D\ell/b}+\frac{7B\ell}{3(b-1)},\qquad \ell=\log(4K/a).

:class:`ZeroBridge` intersects them under one error budget.

Two statements have to be kept apart.

*The certificate.*  The interval of :meth:`ZeroBridge.interval`, computed whatever the data, misses
with probability at most :meth:`ZeroBridge.error`, for every ``n``.

*The two-branch procedure.*  :meth:`cvtrace.CVTraceResult.interval` looks at the data and returns
the certificate when the loss is rare and the studentised interval otherwise.  The event that it
returns the certificate and misses still has probability at most :meth:`ZeroBridge.error`, but the
studentised branch is only asymptotically valid.  The procedure as a whole therefore has
asymptotic, not finite-sample, coverage, and nothing is claimed given the branch that was taken.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import e, exp, inf, log, sqrt

import numpy as np

from ._checks import check_count, check_finite, check_level, check_scalar, check_variance

__all__ = ["ZeroBridge", "bernstein_half_width", "bridge_threshold"]

#: fixed grid of exponential tilts; it must not depend on the data
TILTS = (0.125, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0)
#: the same for the sampling error of a finite evaluation set, which is usually much larger
HOLDOUT_TILTS = tuple(2.0**k for k in range(-7, 3))


def bridge_threshold(n: int) -> float:
    r"""Slowly growing threshold ``a_n = (log log(e^e + n))^2``.

    The studentised interval is used only when ``n D > a_n B^2``.
    """
    n = check_count("n", n)
    return log(log(e**e + n)) ** 2


def bernstein_half_width(D: float, K: int, b: int, B: float, error: float) -> float:
    """Two-sided empirical Bernstein half-width that fails with probability at most ``error``."""
    K, b = check_count("K", K, 2), check_count("b", b, 2)
    error = check_scalar("error", error)
    if not 0 < error < 1:
        raise ValueError("error must lie in (0, 1)")
    D, B = check_variance("D", D), check_scalar("B", B)
    if D < 0 or B <= 0:
        raise ValueError("need D >= 0 and B > 0")
    ell = log(4 * K) - log(error)
    half = np.sqrt(D) * sqrt(2 * ell / b) + B * (7 * ell / (3 * (b - 1)))
    return check_scalar("Bernstein half-width", half)


@dataclass(frozen=True)
class ZeroBridge:
    """Certified interval for the average fitted risk of a loss with values in ``[lo, hi]``.

    The certificate holds unconditionally in finite samples; see the module description for what
    this does and does not say about :meth:`cvtrace.CVTraceResult.interval`.

    Both ends of the range are treated alike.  The interval is ``[lo, lo + (hi - lo) u]`` if every
    loss equals ``lo`` and ``[hi - (hi - lo) u, hi]`` if every loss equals ``hi``, with
    ``u = log(4 / error(n)) / b``.  Where this exceeds 0.8, in folds of a few rows, the other bounds
    can make ``u`` a little smaller.

    Parameters
    ----------
    bounds
        Known range ``(lo, hi)`` of the loss.  It must be a property of the loss, not the range
        seen in the data.
    level
        Nominal level of the studentised interval that the certificate accompanies.

    Examples
    --------
    No error in 200 rows and five folds. The error rate of the models can still be a few percent:

    >>> import numpy as np
    >>> from cvtrace import ZeroBridge
    >>> low, high = ZeroBridge((0, 1)).interval(np.zeros(200), 0.0, 5, 40)
    >>> low, 0 < high < 0.3
    (0.0, True)
    """

    bounds: tuple[float, float]
    level: float = 0.95

    def __post_init__(self):
        try:
            lo, hi = (check_scalar("loss bound", x) for x in self.bounds)
        except (ValueError, TypeError) as exc:
            raise ValueError("loss_bounds must be finite with lo < hi") from exc
        object.__setattr__(self, "bounds", (lo, hi))
        if not (np.isfinite(self.B) and self.B > 0):
            raise ValueError("loss_bounds must be finite with lo < hi")
        object.__setattr__(self, "level", check_level(self.level))

    @property
    def B(self) -> float:
        """Width ``hi - lo`` of the range of the loss."""
        return float(self.bounds[1] - self.bounds[0])

    def _check_bounds(self, values):
        lo, hi = self.bounds
        slack = 1e-9 * self.B
        if np.min(values) < lo - slack or np.max(values) > hi + slack:
            raise ValueError(f"losses fall outside loss_bounds={self.bounds}")

    def _relative_mean(self, estimate, n):
        """Normalize before averaging. Only actual endpoint events get zero-event bounds."""
        lo, hi = self.bounds
        if np.ndim(estimate) == 0:
            value = check_scalar("estimate", estimate)
            self._check_bounds(value)
            return (min(max(value, lo), hi) - lo) / self.B
        losses = check_finite("losses", estimate)
        if losses.shape != (n,):
            raise ValueError(f"expected {n} losses")
        self._check_bounds(losses)
        if np.all(losses <= lo):
            return 0.0
        if np.all(losses >= hi):
            return 1.0
        r = np.clip((losses - lo) / self.B, 0., 1.).mean()
        return float(np.clip(r, np.nextafter(0., 1.), np.nextafter(1., 0.)))

    def _relative_variance(self, estimate, D, K):
        """Pooled sample variance in range units, before any squaring in loss units."""
        D = check_variance("D", D)
        if D < 0:
            raise ValueError("D must be non-negative")
        if K is not None and np.ndim(estimate):
            folds = np.asarray(estimate, dtype=float).reshape(K, -1)
            # Centre (loss - lo) / B about each fold's first entry. Cancel lo
            # algebraically to retain small contrasts far from the lower bound.
            relative = (folds - folds[:, :1]) / self.B
            return float(relative.var(axis=1, ddof=1).mean())
        # A scalar zero cannot distinguish constant losses from underflow.
        if D == 0 and self.B < 1e-140:
            return 0.25
        deviation = np.sqrt(D)
        return (deviation / self.B)**2 if deviation <= self.B else inf

    def applies(self, estimate: float | np.ndarray, D: float, n: int, *,
                K: int | None = None) -> bool:
        """Test the rarity threshold.

        Supply K and a vector in fold order to compute the variance directly
        in range units. Without a partition only the supplied D is available.
        """
        n = check_count("n", n)
        r = self._relative_mean(estimate, n)
        if K is not None:
            K = check_count("K", K, 2)
            if n % K or n // K < 2:
                raise ValueError("need equal folds with at least two losses each")
        relative = self._relative_variance(estimate, D, K)
        return r in (0., 1.) or n * relative <= bridge_threshold(n)

    def error(self, n: int) -> float:
        """Error budget ``(1 - level) / max(a_n, 1)``, which tends to zero with ``n``."""
        return (1 - self.level) / max(bridge_threshold(n), 1.0)

    def interval(
        self, estimate: float | np.ndarray, D: float, K: int, b: int,
        finite_holdout: int | None = None,
    ) -> tuple[float, float]:
        """Interval that misses with probability at most ``error(K b)`` over the whole sample.

        Pass the vector of K b losses in fold order as ``estimate`` to compute the
        mean and variance in range units. With a scalar mean the supplied D is used,
        with a conservative relative variance of 1/4 for a zero D on tiny ranges.
        With ``finite_holdout = m`` the target is the mean loss of the ``K`` models over ``m``
        further independent cases instead of their exact risk.
        """
        K, b = check_count("K", K, 2), check_count("b", b, 2)
        r = self._relative_mean(estimate, K * b)
        relative = self._relative_variance(estimate, D, K)
        return self._interval(self.error(K * b), r, relative, K, b, finite_holdout)

    def p_value(
        self, null: float, estimate: float | np.ndarray, D: float, K: int, b: int,
        finite_holdout: int | None = None,
    ) -> float:
        """Smallest ``1 - level`` at which :meth:`interval` excludes ``null``.

        As in :meth:`interval`, a vector of losses must be in fold order.
        The intervals are nested in the level, so ``p_value < 1 - level`` exactly when ``null``
        lies outside the interval at that level.  The value does not depend on ``self.level``.
        """
        K, b = check_count("K", K, 2), check_count("b", b, 2)
        # Validate every argument before the shortcut for an impossible null.
        null = check_scalar("null", null)
        r = self._relative_mean(estimate, K * b)
        relative = self._relative_variance(estimate, D, K)
        if finite_holdout is not None:
            finite_holdout = check_count("finite_holdout", finite_holdout)
        if not self.bounds[0] <= null <= self.bounds[1]:
            return 0.0
        scale = max(bridge_threshold(K * b), 1.0)

        def contains(log_alpha):
            lo, hi = self._interval(exp(log_alpha) / scale, r, relative, K, b, finite_holdout)
            return lo <= null <= hi

        low, high = -700.0, log(np.nextafter(1.0, 0.0))
        if contains(high):
            return 1.0
        if not contains(low):
            return exp(low)
        for _ in range(60):
            middle = (low + high) / 2
            low, high = (middle, high) if contains(middle) else (low, middle)
        return exp(high)

    def _interval(self, budget, r, relative, K, b, finite_holdout):
        if not 0 < budget < 1:
            raise ValueError("error budget must lie in (0, 1)")
        lo, hi = self.bounds
        if finite_holdout is not None:
            budget /= 2
        # Work in units of the range so the tilt products cannot overflow.
        # A deviation above one range is already beyond the possible sample
        # standard deviation for bounded data. Use a vacuous Bernstein bound.
        half = (bernstein_half_width(relative, K, b, 1.0, budget / 4)
                if relative <= 1 else 1.0)
        low, high = r - half, r + half
        # Both ends of the range are treated alike: r measured from lo, 1 - r from hi.
        for value, mirrored in ((r, False), (1 - r, True)):
            below, above = self._tilted(value, b, budget / 8)
            if value == 0:
                above = min(above, (log(4) - log(budget)) / b)
            if mirrored:
                below, above = 1 - above, 1 - below
            low, high = max(low, below), min(high, above)
        low, high = max(low, 0.0), min(high, 1.0)
        if finite_holdout is not None:
            low, high = self._holdout(low, high, finite_holdout, budget)
        low, high = low * self.B, high * self.B
        # Adding back the origin need not invert subtraction, even at a known endpoint.
        if not (np.isfinite(low) and np.isfinite(high) and low <= high):
            raise ValueError("invalid bounded-loss interval")
        lower = lo if low <= 0 else max(lo, np.nextafter(lo + low, -np.inf))
        upper = hi if high >= self.B else min(hi, np.nextafter(lo + high, np.inf))
        return float(lower), float(upper)

    def _tilted(self, r, b, error):
        cost = (log(2 * len(TILTS)) - log(error)) / b
        s = np.array(TILTS)
        return (
            max(0.0, float(np.max((s * r - cost) / np.expm1(s)))),
            float(np.min((s * r + cost) / -np.expm1(-s))),
        )

    def _holdout(self, low, high, m, error):
        """Widen ``[low, high]`` for the mean over ``m`` cases, by the reverse inequalities."""
        m = check_count("finite_holdout", m)
        s = np.array(HOLDOUT_TILTS)
        cost = (log(4 * len(s)) - log(error)) / m  # two sides, two orientations

        def above(risk):
            return float(np.min((risk * np.expm1(s) + cost) / s))

        def below(risk):
            return float(np.max((risk * -np.expm1(-s) - cost) / s))

        lower = max(below(low), 1 - above(1 - low))
        upper = min(above(high), 1 - below(1 - high))
        return max(lower, 0.0), min(upper, 1.0)


UNBOUNDED = (-inf, inf)
