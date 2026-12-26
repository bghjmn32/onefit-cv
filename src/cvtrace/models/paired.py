"""Paired comparison of two learners on the same folds."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import numpy as np
from scipy.stats import t as student_t

from .._checks import (
    check_bool,
    check_count,
    check_df,
    check_finite,
    check_level,
    check_pointwise,
    check_samples,
    check_scalar,
)
from ..core import (
    CVTraceResult,
    _check_inference,
    _Dyadic,
    _dyadic,
    _fold_table,
    _ratio_value,
)
from .base import FoldFit, Model

__all__ = ["LossDifference", "PairedTestResult", "paired_cv_test"]


class _DifferenceFit(FoldFit):
    def __init__(self, first: FoldFit, second: FoldFit):
        self.first, self.second = first, second

    @property
    def extra_fits(self):
        return sum(check_count("extra_fits", m.extra_fits, 0) for m in (self.first, self.second))

    def _loss_units(self, X, y):
        a = self.first._loss_units(X.copy(), y.copy())
        b = self.second._loss_units(X.copy(), y.copy())
        # Preserve both source vectors for this evaluation. FoldRun retains
        # their exact contrast independently of any later calls to losses().
        self._loss_pair = (a, b)
        return a - b

    def losses(self, X, y):
        return check_pointwise(_Dyadic(self._loss_units(X, y)).rounded(), len(y))

    def _delta_block(self, X, y, cols):
        def checked(fit):
            effects = fit._delta_block(X.copy(), y.copy(), cols.copy())
            if not isinstance(effects, _Dyadic):
                effects = check_finite("deletion effects", effects)
            if effects.shape != (len(X), len(cols)):
                raise ValueError(f"deletion blocks must have shape ({len(X)}, {len(cols)})")
            return _dyadic(effects)

        return _Dyadic(checked(self.first) - checked(self.second))

    def delta(self, X, y, cols):
        return check_finite("paired deletion effects", self._delta_block(X, y, cols).rounded())


class LossDifference(Model):
    """The pointwise loss of ``first`` minus that of ``second``, treated as one model.

    Both loss vectors enter the fold statistics in exact binary units. The public
    loss vector rounds the pointwise differences for display.
    Every fold needs both fits, so ``K``-fold cross-validation costs ``2 K`` base fits.
    """

    loss_bounds = None

    def __init__(self, first: Model, second: Model):
        self.first, self.second = first, second
        self.has_deletion = first.has_deletion and second.has_deletion
        self.deletion_kind = f"{first.deletion_kind} / {second.deletion_kind}"
        self.fit_units = sum(check_count("fit_units", m.fit_units, 0) for m in (first, second))
        self.frozen_preprocessing = first.frozen_preprocessing or second.frozen_preprocessing

    def loss_scale(self, y):
        scales = [m.loss_scale(y) for m in (self.first, self.second)]
        return None if None in scales else f"difference({', '.join(scales)})"

    def as_control(self):
        return LossDifference(self.first.as_control(), self.second.as_control())

    def diagnostics(self, fits):
        parts = {
            "first": self.first.diagnostics([fit.first for fit in fits]),
            "second": self.second.diagnostics([fit.second for fit in fits]),
        }
        return {name: value for name, value in parts.items() if value}

    def _validate_response(self, y):
        self.first._validate_response(y)
        self.second._validate_response(y)

    def fit(self, X, y, nominal_size=None):
        check_samples(X, y)
        self._validate_response(y)
        if nominal_size is not None:
            nominal_size = check_count("nominal_size", nominal_size)
        return _DifferenceFit(
            self.first.fit(X.copy(), y.copy(), nominal_size),
            self.second.fit(X.copy(), y.copy(), nominal_size),
        )


@dataclass(frozen=True)
class PairedTestResult:
    """Outcome of :func:`paired_cv_test`; negative differences favour the first learner.

    ``branch`` says how ``p_value`` and ``interval`` were obtained: ``"studentized"``,
    ``"zero_bridge"`` (certificate for rare loss differences of known range) or
    ``"undetermined"``.  ``statistic`` and ``df`` always describe the studentised difference.
    """

    trace: CVTraceResult
    null: float
    statistic: float
    df: float
    p_value: float
    interval: tuple[float, float]
    branch: str = "studentized"

    @property
    def difference(self) -> float:
        """Cross-validated loss of the first learner minus that of the second."""
        return self.trace.estimate


def _resolve(interval, null, gap, half):
    """Endpoints that agree with the exact comparison of ``gap`` and ``half``.

    The displayed estimate is rounded, so an endpoint may lie on the wrong side of a null of
    much larger size than the interval.  Returns whether the null is inside and the endpoints.
    """
    lower, upper = interval
    inside = abs(gap) <= half
    if inside:
        lower, upper = min(lower, null), max(upper, null)
    elif lower <= null <= upper:
        if gap < 0:
            upper = float(np.nextafter(null, -np.inf))
            lower = min(lower, upper)
        else:
            lower = float(np.nextafter(null, np.inf))
            upper = max(upper, lower)
    return inside, (lower, upper)


def paired_cv_test(
    first, second, X, y, K: int = 5, *, null: float = 0.0, level: float = 0.95,
    df: str | float = "satterthwaite", clip: bool | str = True,
    finite_holdout: int | None = None, loss_bounds: tuple[float, float] | None = None,
    holdout_losses=None, allow_custom_loss_mismatch: bool = False, **kwargs,
) -> PairedTestResult:
    """Two-sided test that two learners have the same average fitted risk.

    The loss differences and their deletion tables are subtracted before the trace is formed, so
    the variance accounts for the dependence between the two learners as well as between folds:
    ``C = Q(A, A) + Q(B, B) - 2 Q(A, B)``.

    ``interval`` inverts the test: ``null`` lies outside it exactly when ``p_value < 1 - level``.
    The statistic subtracts ``null`` from the exact mean difference before rounding.  If ``null``
    is so large that float64 cannot separate it from the mathematical endpoint, the endpoint
    moves to the neighbouring float on the side given by the exact comparison.
    If the standard error is zero the data carry no information about the sampling error; the
    test then returns ``p_value = 1`` and an unbounded interval, never a certainty.

    Both learners must report the same loss on the same scale, otherwise the difference has no
    meaning and an error is raised.  In particular squared error on labels coded ``{-1, 1}`` is
    four times the Brier score of a classifier; code the labels ``{0, 1}`` to compare the two.

    Parameters
    ----------
    allow_custom_loss_mismatch
        Set explicitly to accept an unknown custom loss scale after checking compatibility.
    loss_bounds
        Known range of the loss *difference*, ``(-1, 1)`` for two losses in ``[0, 1]``.  When the
        learners differ on so few points that ``n D <= a_n B^2``, the interval and the p-value then
        both come from :class:`cvtrace.ZeroBridge`, as in
        :meth:`cvtrace.CVTraceResult.interval_report`.
    finite_holdout, holdout_losses
        Account for a target measured on held-out cases, see
        :meth:`cvtrace.CVTraceResult.interval_report`.  ``holdout_losses`` are loss differences.

    ``kwargs`` are passed to :func:`cvtrace.cv_trace` (``loss``, ``method``, ``m``, ``folds``,
    ``seed``).  ``loss`` applies to wrapped learners only; models of this package carry their own.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import paired_cv_test
    >>> from cvtrace.models import Ridge
    >>> rng = np.random.default_rng(0)
    >>> X = rng.normal(size=(100, 5))
    >>> test = paired_cv_test(Ridge(0.01), Ridge(100.0), X, 3 * X[:, 0] + rng.normal(size=100))
    >>> test.p_value < 0.05
    True
    """
    from ..api import as_model, cv_trace

    allow_custom_loss_mismatch = check_bool(
        "allow_custom_loss_mismatch", allow_custom_loss_mismatch
    )
    level, df, null = check_level(level), check_df(df), check_scalar("null", null)
    folds = kwargs.get("folds")
    k = K if folds is None else _fold_table(folds, len(y)).shape[0]
    _check_inference(k, clip, finite_holdout, holdout_losses, loss_bounds)
    loss = kwargs.pop("loss", None)
    if loss is not None and isinstance(first, Model) and isinstance(second, Model):
        raise ValueError("set the loss on the models themselves")
    models = [m if isinstance(m, Model) else as_model(m, loss) for m in (first, second)]
    scales = [m.loss_scale(np.asarray(y)) for m in models]
    if None in scales and not allow_custom_loss_mismatch:
        raise ValueError("unknown loss scale; verify it and set allow_custom_loss_mismatch=True")
    if None not in scales and scales[0] != scales[1]:
        raise ValueError(
            f"the learners report different losses, {scales[0]!r} and {scales[1]!r}, so their "
            "difference is not a difference of risks; give both the same loss, and code binary "
            "labels {0, 1} to compare a squared error with a Brier score"
        )
    trace = cv_trace(LossDifference(*models), X, y, K, **kwargs)
    if df == "satterthwaite":
        freedom = trace.df(clip)
    else:
        freedom = np.inf if df == "normal" else df
    report = trace.interval_report(level=level, df=df, clip=clip, finite_holdout=finite_holdout,
                                   holdout_losses=holdout_losses, loss_bounds=loss_bounds)
    se = trace.standard_error(clip, finite_holdout, holdout_losses)
    gap = sum(trace._observations()) / trace.n - Fraction(null)
    statistic = float(_ratio_value(gap / Fraction(se))) if se > 0 else 0.0
    interval = report.interval
    if report.branch == "zero_bridge":
        bridge = trace._bridge(loss_bounds, level)
        m = finite_holdout if holdout_losses is None else np.shape(holdout_losses)[-1]
        ordered = trace.losses[trace.folds].ravel()
        p_value = bridge.p_value(null, ordered, trace.D, trace.K, trace.b, m)
    elif report.branch == "undetermined" or se == 0:
        return PairedTestResult(
            trace, null, 0.0, freedom, 1.0, (-np.inf, np.inf), "undetermined"
        )
    else:
        p_value = float(2 * student_t.sf(abs(statistic), freedom))
    # Quantile and tail evaluations may differ at the last bit. Resolve a
    # boundary disagreement using membership in the returned closed interval.
    alpha = 1 - level
    if report.branch == "studentized":
        half = Fraction(float(student_t.isf(alpha / 2, freedom))) * Fraction(se)
        inside, interval = _resolve(interval, null, gap, half)
    else:
        inside = report.lower <= null <= report.upper
    if inside:
        p_value = max(p_value, alpha)
    elif p_value >= alpha:
        p_value = float(np.nextafter(alpha, 0.0))
    return PairedTestResult(trace, null, float(statistic), float(freedom), p_value,
                            interval, report.branch)
