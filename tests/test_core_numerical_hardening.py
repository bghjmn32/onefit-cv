"""Numerical and ownership contracts for fold statistics and learner adapters."""

import warnings

import numpy as np
import pytest
from sklearn.base import BaseEstimator, RegressorMixin

import cvtrace as cv
from cvtrace import baselines
from cvtrace.models import LossDifference, one_step_trace
from cvtrace.models.neural import _refit_agreement
from cvtrace.models.selection import joint_quantiles, truncation_limits

HAS_EXTENDED_LONGDOUBLE = np.finfo(np.longdouble).maxexp > np.finfo(float).maxexp


@pytest.mark.parametrize("scale", [1e-20, 1e-24, 1e20])
def test_products_are_promoted_before_reduction(scale):
    folds = cv.fold_indices(6, 2)
    x = np.arange(6, dtype=np.float32) * np.float32(scale)
    delta = x[:, None] * np.arange(1, 7, dtype=np.float32)
    reference = cv.cross_fold_trace(delta.astype(float), folds)
    assert reference[0] > 0
    for result in (cv.cross_fold_trace(delta, folds),
                   cv.chunked_trace(lambda i, j: delta[np.ix_(folds[i], folds[j])], folds)):
        np.testing.assert_allclose(result[1], reference[1], atol=0, rtol=1e-14)
    psi = x[:, None]
    v = np.ones_like(psi)
    actual = one_step_trace(psi, v, np.float32(0.5), 1, folds)
    expected = one_step_trace(psi.astype(float), v.astype(float), .5, 1, folds)
    assert actual == pytest.approx(expected, rel=1e-14, abs=0)
    assert cv.within_fold_variance(x, folds) == cv.within_fold_variance(x.astype(float), folds)


def test_chunk_callback_reuses_storage():
    folds = cv.fold_indices(6, 2)
    buffer = np.empty((3, 3))
    table = np.random.default_rng(42).normal(size=(6, 6))

    def block(i, j):
        buffer[:] = table[np.ix_(folds[i], folds[j])]
        return buffer

    _, expected = cv.cross_fold_trace(table, folds)
    np.testing.assert_allclose(cv.chunked_trace(block, folds)[1], expected)


def test_floating_callbacks_receive_promoted_buffers():
    X = np.full((6, 1), 1e-24, dtype=np.float32)
    y = np.zeros(6, dtype=np.float32)

    def learner(A, b):
        assert A.dtype == b.dtype == np.float64
        return lambda Z: Z[:, 0]

    fit = cv.BlackBox(learner, lambda p, target: (p - target)**2).fit(X, y)
    np.testing.assert_array_equal(fit.losses(X, y), X[:, 0].astype(float)**2)
    kernel = cv.KernelRidge(lambda a, b: a @ b.T).fit(X, y)
    np.testing.assert_array_equal(kernel._cross(X), X.astype(float) @ X.astype(float).T)


@pytest.mark.parametrize("method", [
    baselines.dietterich_5x2, baselines.five_x_two_cv, baselines.corrected_resampled_t,
    baselines.austern_zhou_half_sample, baselines.bates_nested_cv, baselines.fava_brs,
])
def test_evaluator_outputs_promoted_before_means_and_contrasts(method):
    values = np.tile([1e8, 1., -1e8, -2.], 5).astype(np.float32)
    kwargs = {"repeats": 3} if method in (
        baselines.bates_nested_cv, baselines.fava_brs, baselines.corrected_resampled_t
    ) else {}
    a = method(lambda train, test: values[test], len(values), **kwargs)
    b = method(lambda train, test: values[test].astype(float), len(values), **kwargs)
    assert a.interval == b.interval


class _FixedFit(cv.models.FoldFit):
    def __init__(self, values):
        self.values = values

    def losses(self, X, y):
        return self.values

    def delta(self, X, y, cols):
        return np.tile(self.values[:, None], (1, len(cols)))


class _FixedModel(cv.models.Model):
    def __init__(self, values):
        self.values = values

    def fit(self, X, y, nominal_size=None):
        return _FixedFit(self.values)


@pytest.mark.parametrize("a,b", [
    (np.array([1. + 1e-7, 1e8], np.float32), np.array([1., -1.], np.float32)),
    (np.array([0, 3], np.uint8), np.array([1, 0], np.uint8)),
])
def test_paired_contrasts_promote_each_operand(a, b):
    model = LossDifference(_FixedModel(a), _FixedModel(b))
    X, y = np.zeros((2, 1)), np.zeros(2)
    fit = model.fit(X, y)
    expected = a.astype(float) - b.astype(float)
    np.testing.assert_array_equal(fit.losses(X, y), expected)
    np.testing.assert_array_equal(fit.delta(X, y, [0]), expected[:, None])


def test_unsigned_candidate_gap():
    losses = np.array([[1, 2, 1, 2], [4, 1, 4, 1]], dtype=np.uint8)
    sums = np.zeros_like(losses)
    folds = cv.fold_indices(4, 2)
    assert truncation_limits(losses, sums, folds, 0, .5) == truncation_limits(
        losses.astype(float), sums.astype(float), folds, 0, .5
    )


def test_result_owns_read_only_snapshots():
    inputs = [np.arange(6.), cv.fold_indices(6, 2), np.arange(6.), np.arange(6.)]
    result = cv.CVTraceResult(*inputs[:2], 1., 2.5, *inputs[2:])
    before = result.interval()
    for source, stored in zip(inputs, (result.losses, result.folds, result.q, result.column_sums),
                              strict=True):
        expected = source.copy()
        source[:] = 0
        np.testing.assert_array_equal(stored, expected)
        assert not stored.flags.writeable
    assert result.interval() == before


@pytest.mark.parametrize("model", [
    cv.Ridge(form="primal"), cv.Ridge(form="dual"), cv.Lasso(.1, deletion_policy="hybrid"),
    cv.Logistic(), cv.NearestNeighbors(2), cv.OneStepNet(), cv.TrajectoryNet(check_refits=2),
    cv.KernelRidge(lambda X, Y: X @ Y.T),
])
def test_fit_survives_training_array_reuse(model):
    X = np.random.default_rng(1).normal(size=(12, 2))
    y = np.tile([-1., 1.], 6)
    Z, u, cols = X[:4].copy(), y[:4].copy(), np.arange(12)
    expected = model.fit(X, y).delta(Z, u, cols)
    fit = model.fit(X, y)
    X.fill(0)
    y.fill(0)
    np.testing.assert_array_equal(fit.delta(Z, u, cols), expected)


def test_snapshot_precedes_first_fit_and_covers_refits():
    X = np.arange(8.)[:, None]
    y = np.arange(8.)[::-1].copy()
    folds = cv.fold_indices(8, 2)

    def learn(A, b):
        return lambda Z: Z[:, 0] + A[:, 0].mean() - b.mean()

    def reuse(A, b):
        X.fill(0)
        y.fill(0)
        folds.fill(0)
        return learn(A, b)

    ref = cv.cv_trace(learn, X, y, folds=folds, method="refit")
    evaluate = baselines.make_evaluator(learn, X, y)
    direct = cv.BlackBox(learn).fit(X[:4], y[:4])
    result = cv.cv_trace(reuse, X, y, folds=folds, method="refit")
    np.testing.assert_array_equal(result.losses, ref.losses)
    np.testing.assert_array_equal(result.q, ref.q)
    np.testing.assert_array_equal(result.folds, ref.folds)
    np.testing.assert_array_equal(evaluate(*ref.folds), ref.losses[4:])
    np.testing.assert_array_equal(direct.losses(np.arange(4., 8.)[:, None], np.arange(3., -1., -1)),
                                  ref.losses[4:])


class _Tied(RegressorMixin, BaseEstimator):
    def __init__(self, a, b):
        self.a, self.b = a, b

    def fit(self, X, y):
        assert self.a is self.b
        self.a.append(len(y))
        return self

    def predict(self, X):
        return np.full(len(X), sum(self.b))


class _Fresh(_Tied):
    def __sklearn_clone__(self):
        shared = []
        return type(self)(shared, shared)


class _Same(_Tied):
    def __sklearn_clone__(self):
        return self


class _Shared(_Tied):
    def __sklearn_clone__(self):
        return type(self)(self.a, self.b)


def test_clone_rejects_split_ties_and_reused_estimators():
    shared = []
    X, y = np.ones((6, 1)), np.zeros(6)
    for cls, reason in ((_Tied, "shared parameter"), (_Same, "fresh instance"),
                        (_Shared, "mutable parameter")):
        with pytest.raises(ValueError, match=reason):
            cv.BlackBox(cls(shared, shared)).fit(X, y)
    result = cv.cv_trace(_Fresh(shared, shared), X, y, K=2, method="refit")
    np.testing.assert_array_equal(result.losses, np.full(6, 9.))
    assert shared == [] and result.n_extra_fits == 6


@pytest.mark.parametrize("scale", [1e-160, 1e-100, 1e100, 1e160])
def test_extreme_losses_have_scale_free_df_and_finite_intervals(scale):
    if not HAS_EXTENDED_LONGDOUBLE and scale in (1e-160, 1e160):
        pytest.skip("needs extended squared units")
    losses = np.tile([-1., 0., 1., 1.], 2)
    q = np.zeros(8)
    table = np.zeros((8, 8))
    ref = cv.CVTraceResult.from_table(losses, table, 2)
    with np.errstate(over="raise", divide="raise", invalid="raise"):
        result = cv.CVTraceResult.from_table(losses * scale, table, 2)
        assert cv.satterthwaite_df(losses * scale, q, 2) == pytest.approx(ref.df())
        assert result.df() == pytest.approx(ref.df())
        assert np.isfinite(result.D)
        assert result.standard_error() / scale == pytest.approx(ref.standard_error())
        assert np.array(result.interval()) / scale == pytest.approx(ref.interval())
        bounded = cv.ZeroBridge((-scale, scale)).interval(losses * scale, result.D, 2, 4)
        assert np.isfinite(bounded).all()
        assert np.isfinite(baselines.bayle_within((losses * scale).reshape(2, 4)).interval).all()


def test_shifted_residuals_and_level_boundaries():
    x = 1e12 + 1e-4 * np.array([1., -2., 0., 3., 1., -2., 0., -1.])
    # Compare against the actual representable contrasts after translation.
    y = x - 1e12
    a, b = [cv.CVTraceResult.from_table(z, np.zeros((8, 8)), 2) for z in (x, y)]
    assert a.D == b.D and a.df() == b.df()
    assert baselines.naive_fold_t(x.reshape(2, 4)).half_width == pytest.approx(
        baselines.naive_fold_t(y.reshape(2, 4)).half_width
    )
    level = np.nextafter(1., 0.)
    assert np.isfinite(b.interval(level)).all()
    assert np.isfinite(b.interval(level, df="normal")).all()
    assert np.isfinite(joint_quantiles(1., 2., 3, level)).all()
    assert np.isfinite(joint_quantiles(1., 2., 3, level, np.nextafter(0., 1.))).all()
    with pytest.raises(ValueError, match="level"):
        b.interval(1. - 1e-17)


@pytest.mark.parametrize("tau", [0., 1e-16])
def test_negligible_refit_changes_are_not_disagreement(tau):
    X = np.random.default_rng(3).normal(size=(12, 3))
    y = np.tile([-1., 1.], 6)
    with warnings.catch_warnings():
        warnings.simplefilter("error", RuntimeWarning)
        result = cv.cv_trace(cv.TrajectoryNet(tau=tau, check_refits=2), X, y, K=3)
    assert result.n_extra_fits == 6
    for check in result.info["linearization_checks"]:
        assert not check["linearization_informative"]
        assert check["linearization_correlation"] == check["linearization_slope"] == 1.


@pytest.mark.parametrize("scale", [1e-160, 1e160])
def test_refit_slope_is_not_a_correlation(scale):
    x = np.arange(6.).reshape(3, 2) * scale
    correlation, slope, informative = _refit_agreement(3 * x, x)
    assert informative and 0.999999 < correlation <= 1.
    assert slope == pytest.approx(3.)


def test_joint_rescaling_of_losses_and_deletion_effects():
    rng = np.random.default_rng(42)
    x, delta = rng.normal(size=8), rng.normal(size=(8, 8))
    reference = cv.CVTraceResult.from_table(x, delta, 2)
    for scale in (1e-70, 1e100):
        result = cv.CVTraceResult.from_table(x * scale, delta * scale, 2)
        assert result.df() == pytest.approx(reference.df())
        assert result.standard_error() / scale == pytest.approx(reference.standard_error())
