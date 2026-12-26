"""Reference implementations of the interval methods used for comparison.

Methods that only read a table of fold losses take ``losses`` of shape ``(K, b)``.  Methods that
fit extra models take ``evaluate(train, test)``, a function returning the pointwise losses on the
index array ``test`` of a model trained on ``train``; :func:`make_evaluator` builds one from any
learner accepted by :func:`cvtrace.cv_trace`.

The methods do not all aim at the same quantity.  ``BaselineInterval.target`` names it:

``"average_fitted_risk"``
    average risk of the ``K`` fitted models, a random quantity;
``"expected_risk"``
    expected risk over training sets of the size used by the method;
``"half_sample_risk"``
    risk of models trained on half of the sample;
``"full_sample_risk"``
    risk of the model trained on all ``n`` observations, given that sample.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import combinations

import numpy as np
from scipy.stats import norm
from scipy.stats import t as student_t

from ._checks import (
    check_count,
    check_level,
    check_pointwise,
    check_response,
    check_samples,
    check_scalar,
    check_variance,
)
from .core import _Dyadic, _integer_array, _ratio_value, _scatter, mu_bound

__all__ = [
    "BaselineInterval", "austern_zhou_half_sample", "austern_zhou_within", "bates_nested_cv",
    "bayle_all_pairs", "bayle_within", "corrected_resampled_t", "dietterich_5x2", "fava_brs",
    "five_x_two_cv", "make_evaluator", "nadeau_bengio_t", "naive_fold_t", "naive_fold_z",
    "naive_point_z", "nested_cv", "table_only_worst_case_mu",
]

Evaluator = Callable[[np.ndarray, np.ndarray], np.ndarray]


@dataclass(frozen=True)
class BaselineInterval:
    """A symmetric interval ``center +- half_width`` and the number of fits it needed."""

    center: float
    half_width: float
    n_fits: int
    name: str
    target: str = "average_fitted_risk"
    quantile: float = field(default=float("nan"), compare=False)

    def __post_init__(self):
        object.__setattr__(self, "n_fits", check_count("n_fits", self.n_fits, 0))

    def with_noise(self, variance: float) -> BaselineInterval:
        """Same interval with an independent ``variance`` added to its squared standard error."""
        variance = check_variance("variance", variance)
        if variance < 0:
            raise ValueError("variance must be non-negative")
        if variance == 0:
            return self
        half = float(np.hypot(self.half_width, self.quantile * np.sqrt(variance)))
        return replace(self, half_width=half)

    @property
    def interval(self) -> tuple[float, float]:
        """``(center - half_width, center + half_width)``."""
        return self.center - self.half_width, self.center + self.half_width

    @property
    def width(self) -> float:
        """Full length, twice ``half_width``."""
        return 2 * self.half_width

    def covers(self, target: float) -> bool:
        """Whether ``target`` lies in the closed interval."""
        return abs(target - self.center) <= self.half_width


def _t(level, df):
    return float(student_t.isf((1 - level) / 2, df))


def _z(level):
    return float(norm.isf((1 - level) / 2))


def _from_variance(center, quantile, variance, fits, name, target="average_fitted_risk", *,
                   evaluate=None):
    """Round the half-width after multiplying the exact variance by the squared quantile."""
    units = check_count("fit_units", getattr(evaluate, "fit_units", 1), 0)
    fits = check_count("fits", fits, 0) * units
    width = _ratio_value(variance * Fraction(float(quantile))**2, root=True)
    return BaselineInterval(
        check_scalar("center", center), check_scalar("half-width", width),
        int(fits), name, target, float(quantile)
    )


def _table(losses, least: int = 2) -> np.ndarray:
    """Checked ``(K, b)`` table with at least two folds of at least ``least`` losses."""
    e = np.asarray(losses, dtype=float)
    if e.ndim != 2 or e.shape[0] < 2 or e.shape[1] < least or not np.isfinite(e).all():
        raise ValueError(f"losses must be a finite (K, b) table with K >= 2 and b >= {least}")
    return e


def _units(values):
    """Integers over one denominator, from floats or from exact paired differences."""
    return _integer_array(_Dyadic(values) if values.dtype == object else values)


def _mean(values):
    data, unit = _units(values)
    return Fraction(sum(data.flat), unit * data.size)


def _fold_means(e):
    data, unit = _integer_array(e)
    return [Fraction(total, unit * e.shape[1]) for total in data.sum(axis=1)]


def _sample_variance(values):
    n = len(values)
    return (sum(v*v for v in values) - sum(values)**2 / n) / (n - 1)


def _point_variance(e, ddof=1):
    values, unit = _units(e.ravel())
    n = values.size
    return Fraction(n * (values @ values) - sum(values)**2, n * (n - ddof) * unit**2)


def naive_fold_z(losses, level: float = 0.95) -> BaselineInterval:
    """Fold means treated as independent, with a normal quantile."""
    level = check_level(level)
    e = _table(losses, 1)
    means = _fold_means(e)
    K = len(means)
    return _from_variance(sum(means) / K, _z(level), _sample_variance(means) / K,
                          K, "naive_fold_z")


def naive_fold_t(losses, level: float = 0.95) -> BaselineInterval:
    """Fold means treated as independent, with a Student quantile on ``K - 1`` df."""
    level = check_level(level)
    e = _table(losses, 1)
    means = _fold_means(e)
    K = len(means)
    return _from_variance(sum(means) / K, _t(level, K - 1), _sample_variance(means) / K,
                          K, "naive_fold_t")


def nadeau_bengio_t(
    losses, level: float = 0.95, inflation: float | None = None
) -> BaselineInterval:
    """Corrected fold t interval (doi:10.1023/A:1024068626366) for one K-fold run.

    The fold-mean variance is multiplied by ``1/K + n_test/n_train = 1/K + 1/(K-1)`` instead of
    ``1/K``, following Bouckaert and Frank (2004).  Relative to the naive ``1/K`` the inflation is
    ``1 + K/(K-1)``, that is 2.25 for five folds.

    ``inflation`` overrides that factor; the result is then named ``fold_t_inflated``, because it
    is no longer the published correction.  In particular ``K/(K-1)``, 1.25 for five folds, drops
    the leading ``1`` and is too small.
    """
    level = check_level(level)
    e = _table(losses, 1)
    means = _fold_means(e)
    K = len(means)
    factor = (1 + Fraction(K, K - 1) if inflation is None
              else Fraction(check_scalar("inflation", inflation)))
    if not 0 < factor < np.inf:
        raise ValueError("inflation must be positive")
    variance = _sample_variance(means) * factor / K
    name = "nadeau_bengio_t" if inflation is None else "fold_t_inflated"
    return _from_variance(sum(means) / K, _t(level, K - 1), variance, K, name, "expected_risk")


def naive_point_z(losses, level: float = 0.95) -> BaselineInterval:
    """All ``n`` losses treated as one independent sample, with a normal quantile."""
    level = check_level(level)
    e = _table(losses)
    return _from_variance(_mean(e), _z(level), _point_variance(e) / e.size,
                          len(e), "naive_point_z")


def _within(losses, level, name, *, worst_case=False):
    e = _table(losses)
    K, b = e.shape
    factor = 1 + mu_bound(K, b, exact=True) if worst_case else 1
    pooled = _scatter(*_integer_array(e))
    return _from_variance(_mean(e), _z(level), pooled * factor / e.size, K, name)


def bayle_within(losses, level: float = 0.95) -> BaselineInterval:
    """Normal interval with the pooled within-fold variance (arXiv:2007.12671, Theorem 4)."""
    level = check_level(level)
    return _within(losses, level, "bayle_within")


def bayle_all_pairs(losses, level: float = 0.95) -> BaselineInterval:
    """Normal interval with the all-pairs variance of arXiv:2007.12671, Theorem 5."""
    level = check_level(level)
    e = _table(losses)
    return _from_variance(_mean(e), _z(level), _point_variance(e, ddof=0) / e.size,
                          len(e), "bayle_all_pairs")


def austern_zhou_within(losses, level: float = 0.95) -> BaselineInterval:
    """Within-fold variance of Austern and Zhou (2020, Proposition 1).

    Their estimator for the average fitted risk is the mean over folds of the unbiased
    within-fold variance, the same statistic as :func:`bayle_within`; the two papers differ in the
    conditions under which it is shown to be consistent.  Their interval for the *expected* risk
    is :func:`austern_zhou_half_sample`.
    """
    level = check_level(level)
    return _within(losses, level, "austern_zhou_within")


def table_only_worst_case_mu(losses, level: float = 0.95) -> BaselineInterval:
    """Within-fold variance inflated by the largest cross-fold share, ``(1 + mu_{K,b}) D``.

    The sharp population bound ``V* <= (1 + mu_{K,b}) E[D]`` assumes a fold-blind learner
    with the same rule and seed across folds and invariance to training-row permutations.
    Without symmetry only ``V* <= K E[D]`` holds in general and ``C* / E[D] = K - 1`` is
    attainable. This baseline uses the sharper bound without checking these assumptions.
    """
    level = check_level(level)
    return _within(losses, level, "table_only_worst_case_mu", worst_case=True)


# ------------------------------------------------------------------ methods with extra fits
def make_evaluator(learner, X, y, loss=None, log: list | None = None) -> Evaluator:
    """Turn a learner into the ``evaluate(train, test)`` function used below.

    Every fitted model is appended to ``log`` if a list is given. Resampling methods
    count ``evaluate.fit_units`` learner fits per call (two for a pair). Custom
    evaluators without this attribute count as one fit per call.

    For a :class:`~cvtrace.models.LossDifference` the function returns the rounded
    differences. The methods below read the exact ones, so a contrast smaller than the
    rounding error of the two losses is kept.
    """
    from .api import as_model
    from .models.paired import LossDifference

    model = as_model(learner, loss)
    check_samples(X, y)
    model._validate_response(check_response(y))
    X, y = np.array(X, copy=True), np.array(y, copy=True)

    def fitted(train):
        fit = model.fit(X[train], y[train])
        if log is not None:
            log.append(fit)
        return fit

    def evaluate(train, test):
        losses = fitted(train).losses(X[test].copy(), y[test].copy())
        return check_pointwise(losses, len(test)).copy()

    def exact(train, test):
        return fitted(train)._loss_units(X[test], y[test])

    if isinstance(model, LossDifference):
        evaluate.exact_units = exact
    evaluate.fit_units = check_count("fit_units", getattr(model, "fit_units", 1), 0)
    return evaluate


def _evaluate(evaluate, train, test):
    # Object arrays hold integer units of exact paired differences.
    if hasattr(evaluate, "exact_units"):
        return evaluate.exact_units(train.copy(), test.copy())
    # Custom evaluators may return narrow arrays or reuse their output buffers.
    return check_pointwise(evaluate(train.copy(), test.copy()), len(test)).astype(np.longdouble)


def _splits(order: np.ndarray, K: int):
    parts = order.reshape(K, -1)
    for t in range(K):
        yield np.delete(parts, t, axis=0).ravel(), parts[t]


def _check(n, divisor, least=1):
    n = check_count("the sample size", n, least)
    if n % divisor:
        raise ValueError(f"the sample size must be a multiple of {divisor}")
    return n


def dietterich_5x2(evaluate: Evaluator, n: int, rng=0, level: float = 0.95) -> BaselineInterval:
    """5x2 cross-validation t interval (doi:10.1162/089976698300017197); 10 fits on half samples."""
    level = check_level(level)
    n = _check(n, 2)
    rng = np.random.default_rng(rng)
    return _five_pairs(evaluate, n, rng, level, first=True)


def _five_pairs(evaluate, n, rng, level, first):
    pairs = [[_mean(_evaluate(evaluate, train, test))
              for train, test in _splits(rng.permutation(n), 2)] for _ in range(5)]
    variance = sum((x - y)**2 for x, y in pairs) / 10
    center = pairs[0][0] if first else sum(x + y for x, y in pairs) / 10
    name = "dietterich_5x2" if first else "five_x_two_cv"
    return _from_variance(center, _t(level, 5), variance, 10, name, "half_sample_risk",
                          evaluate=evaluate)


def five_x_two_cv(evaluate: Evaluator, n: int, rng=0, level: float = 0.95) -> BaselineInterval:
    """5x2 cross-validation interval centred at the mean of all ten half-sample estimates.

    It uses the variance of :func:`dietterich_5x2`, which centres at the first of the ten means.
    The variance of a single mean is kept, so the interval is conservative for the average.
    """
    level = check_level(level)
    n = _check(n, 2)
    rng = np.random.default_rng(rng)
    return _five_pairs(evaluate, n, rng, level, first=False)


def austern_zhou_half_sample(
    evaluate: Evaluator, n: int, K: int = 5, rng=0, level: float = 0.95
) -> BaselineInterval:
    """Interval for the expected risk of Austern and Zhou (2020, Proposition 2).

    The variance is ``(n/4) sum_i (R(X) - R(X with point i replaced))^2`` with ``R`` the K-fold
    estimate on one half of the sample and the replacements taken from the other half.  It costs
    ``K + K + (n/2) K`` fits, so it is only practical for small samples.

    The displayed formula (27) of the paper has the factor ``n/2``.  For losses that do not
    depend on the training set its mean is twice the variance, because each squared replacement
    difference carries two independent draws; ``n/4`` removes that factor of two.
    """
    level = check_level(level)
    K = check_count("K", K, 2)
    n = _check(n, 2 * K, 2)
    half_size = n // 2
    order = np.random.default_rng(rng).permutation(n)

    def half_sample(points):
        return sum(_mean(_evaluate(evaluate, tr, te)) for tr, te in _splits(points, K)) / K

    estimate = half_sample(order)
    base = half_sample(order[:half_size])
    variance = Fraction()
    for i in range(half_size):
        points = order[:half_size].copy()
        points[i] = order[half_size + i]
        variance += (base - half_sample(points))**2 / 4
    return _from_variance(estimate, _z(level), variance, K * (2 + half_size),
                          "austern_zhou_half_sample", "expected_risk", evaluate=evaluate)


def corrected_resampled_t(
    evaluate: Evaluator, n: int, K: int = 5, repeats: int = 5, rng=0, level: float = 0.95
) -> BaselineInterval:
    """Corrected resampled t interval over ``repeats`` runs of K-fold cross-validation."""
    level = check_level(level)
    K = check_count("K", K, 2)
    n = _check(n, K, 2)
    repeats = check_count("repeats", repeats)
    rng = np.random.default_rng(rng)
    means = [
        _mean(_evaluate(evaluate, train, test))
        for _ in range(repeats) for train, test in _splits(rng.permutation(n), K)
    ]
    B = len(means)
    variance = _sample_variance(means) * (Fraction(1, B) + Fraction(1, K - 1))
    return _from_variance(sum(means) / B, _t(level, B - 1), variance, B,
                          "corrected_resampled_t", "expected_risk", evaluate=evaluate)


def bates_nested_cv(
    evaluate: Evaluator, n: int, K: int = 10, repeats: int = 200, rng=0, level: float = 0.95
) -> BaselineInterval:
    """Nested cross-validation interval of arXiv:2104.00673.

    Each repeat needs ``K + K(K-1)/2`` fits, because the inner fit that omits folds ``s`` and
    ``t`` serves both.  The standard error is restricted to between one and ``sqrt(K)`` times
    the naive one and the centre includes their bias correction.

    The target is ``"full_sample_risk"``, the error of the model trained on all ``n`` observations.
    The inner fits use ``n (K-2)/K`` observations and the outer ones ``n (K-1)/K``; the centre
    extrapolates their difference to ``n``.  It is neither the expected risk at a fixed training
    size nor the average risk of the ``K`` fold models.
    """
    level = check_level(level)
    K = check_count("K", K, 3)
    n = _check(n, K, 2 * K)
    repeats = check_count("repeats", repeats)
    rng = np.random.default_rng(rng)
    b = n // K
    # For each outer fold t, store its inner validation folds in addition
    # to its own held-out losses. A single fit serves both orders of a pair.
    block = np.empty((K, K, b), dtype=object if hasattr(evaluate, "exact_units") else float)
    gap = inner_sum = inner_square = outer_sum = Fraction()
    count = (K - 1) * b
    for _ in range(repeats):
        parts = rng.permutation(n).reshape(K, b)
        for s, t in combinations(range(K), 2):
            train = np.delete(parts, [s, t], axis=0).ravel()
            e = _evaluate(evaluate, train, parts[[s, t]].ravel()).reshape(2, b)
            block[t, s], block[s, t - 1] = e
        for t, (train, test) in enumerate(_splits(parts.ravel(), K)):
            block[t, -1] = _evaluate(evaluate, train, test)

        values, unit = _units(block)
        for fold in values:
            inner, outer = fold[:-1].ravel(), fold[-1]
            total = sum(inner)
            inner_sum += Fraction(total, unit)
            inner_square += Fraction(inner @ inner, unit**2)
            outer_sum += Fraction(sum(outer), unit)
            # Sum ordered off-diagonal products in linear time, in integer units.
            differences = total - count * outer
            cross = sum(differences)**2 - differences @ differences
            gap += Fraction(cross, b * (b - 1) * (count * unit)**2)

    folds = repeats * K
    observations = folds * count
    inner_mean = inner_sum / observations
    outer_mean = outer_sum / (folds * b)
    naive = (inner_square - inner_sum * inner_mean) / ((observations - 1) * n)
    nested = gap * (K - 1) / (K * folds)
    variance = min(max(nested, naive), K * naive)
    center = outer_mean + Fraction(K - 2, K) * (outer_mean - inner_mean)
    fits = repeats * (K + K * (K - 1) // 2)
    return _from_variance(center, _z(level), variance, fits, "bates_nested_cv",
                          "full_sample_risk", evaluate=evaluate)


#: short name of the same method
nested_cv = bates_nested_cv


def fava_brs(
    evaluate: Evaluator, n: int, repeats: int = 500, rng=0, level: float = 0.95
) -> BaselineInterval:
    """Two-fold interval with a resampled cross-fold correlation (Fava, 2026).

    The two half-sample fits give the estimate.  Their correlation is measured by training on
    random quarter samples and comparing the two quarters of the opposite half, which costs
    ``2 + 2 * repeats`` fits in total.
    """
    level = check_level(level)
    n = _check(n, 4, 8)
    repeats = check_count("repeats", repeats)
    rng = np.random.default_rng(rng)
    halves, m = np.arange(n).reshape(2, -1), n // 4
    e = np.stack([_evaluate(evaluate, halves[i], halves[1 - i]) for i in (0, 1)])
    a, b = map(_point_variance, e)
    products = Fraction()
    for _ in range(repeats):
        parts = np.stack([rng.permutation(h) for h in halves])
        contrast = Fraction(1)
        scale = Fraction(m*m)
        for i in (0, 1):
            inner = _evaluate(evaluate, parts[i, :m], parts[1 - i])
            values, unit = _units(inner)
            contrast *= Fraction(sum(values[:m]) - sum(values[m:]), unit)
            scale *= _point_variance(inner)
        if scale:
            magnitude = _ratio_value(contrast**2 / scale, root=True)
            signed = Fraction(*magnitude.as_integer_ratio())
            products += -signed if contrast < 0 else signed
    rho = min(max(products / repeats, -1), 1)
    # Rationalise the difference of the two standard deviations near rho = -1.
    total = a + b
    if a and b:
        ratio = _ratio_value(4 * a * b / total**2, root=True)
        cross = total * Fraction(*ratio.as_integer_ratio())
        total = (a - b)**2 / (total + cross) + (1 + rho) * cross
    return _from_variance(_mean(e), _z(level), total / (2 * n), 2 + 2 * repeats,
                          "fava_brs", "half_sample_risk", evaluate=evaluate)
