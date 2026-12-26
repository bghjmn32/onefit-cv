"""Results must not depend on differences or exponents that were rounded away on the way."""

import math
from fractions import Fraction

import numpy as np
import pytest
from sklearn.base import BaseEstimator
from sklearn.linear_model import LinearRegression

import cvtrace as cv
from cvtrace import baselines as B
from cvtrace.models import BaggedEnsemble, LossDifference
from cvtrace.models.ridge import _add, _product, _restore


@pytest.fixture(autouse=True, params=["native", "binary64"])
def precision(request, monkeypatch):
    if request.param == "binary64":
        monkeypatch.setattr(np, "longdouble", np.float64)


def linear_kernel(a, b):
    return a @ b.T


# ------------------------------------------------------------------------ tables and calibration
def table_with_hidden_spread():
    A = 2.**200
    delta = np.zeros((4, 4))
    delta[:2, 2:] = [[A, -A], [1., 0.]]
    delta[2:, :2] = [[A, -A], [0., 0.]]
    return np.array([0., 1., 0., 1.]), delta, A


def test_table_keeps_the_spread_of_the_trace_rows():
    losses, delta, A = table_with_hidden_spread()
    r = cv.CVTraceResult.from_table(losses, delta, 2)
    assert len(set(r.q)) == 1  # the rounded rows show no spread
    a = int(A)
    assert r._exact_q == (2*a*a - a, 2*a*a - a, 2*a*a - 2*a, 2*a*a)
    assert r._exact_losses == tuple(map(Fraction, losses))
    assert r.df() == 1.
    assert r.df(truncate=False) == pytest.approx(3 / A**2, rel=1e-12)
    lower, upper = r.interval()
    assert (upper - lower) / 2 == pytest.approx(12.706204736 * r.standard_error())


def test_exact_rows_survive_a_change_of_the_losses():
    from dataclasses import replace

    losses, delta, _ = table_with_hidden_spread()
    r = replace(cv.CVTraceResult.from_table(losses, delta, 2), losses=losses + 1)
    assert r._exact_losses is None and r._exact_q is not None and r.df() == 1.


def test_table_and_model_run_agree():
    rng = np.random.default_rng(3)
    X, y = rng.normal(size=(12, 2)), rng.normal(size=12)
    run = cv.cv_trace(cv.Ridge(), X, y, K=3, keep_fits=True)
    delta = np.zeros((12, 12))
    for t, rows in enumerate(run.folds):
        train = np.delete(np.arange(12), rows)
        delta[np.ix_(rows, train)] = run.fits[t].delta(X[rows], y[rows], np.arange(8))
    table = cv.CVTraceResult.from_table(run.losses, delta, 3)
    for name in ("D", "C", "estimate", "_exact_losses", "_exact_q"):
        assert getattr(table, name) == getattr(run, name)
    assert table.df() == run.df() and table.interval() == run.interval()


@pytest.mark.parametrize("scale", [2.**-537, 2.**-530, 1.])
def test_zero_holdout_noise_changes_nothing(scale):
    delta = np.zeros((4, 4))
    delta[0, 2], delta[2, 0] = scale, -2 * scale
    r = cv.CVTraceResult.from_table([0., 2 * scale, 0., 0.], delta, 2)
    plain = r.standard_error()
    assert plain == pytest.approx(scale / math.sqrt(8), rel=1e-14, abs=0)
    assert r.standard_error(holdout_losses=np.zeros(2)) == plain
    assert r.interval(df="normal", holdout_losses=np.zeros(2)) == r.interval(df="normal")


def test_tiny_components_add_before_they_are_restored():
    t = 2.**-538
    r = cv.CVTraceResult.from_table([0., 4 * t, 0., 0.], np.zeros((4, 4)), 2)
    noise = [0., t]  # its variance over two cases is t**2 / 4
    expected = t * math.sqrt((4 + 1) / 4)  # D = 4 * t**2, and n times the noise is t**2
    assert r.standard_error(holdout_losses=noise) == pytest.approx(expected, rel=1e-12, abs=0)
    # The noise alone, when the folds have no spread at all.
    flat = cv.CVTraceResult.from_table(np.zeros(4), np.zeros((4, 4)), 2)
    assert flat.standard_error(holdout_losses=noise) == pytest.approx(t / 2, rel=1e-12, abs=0)


# ------------------------------------------------------------------------------------------ ridge
RIDGES = {
    "primal": lambda lam: cv.Ridge(lam, "primal"), "dual": lambda lam: cv.Ridge(lam, "dual"),
    "kernel": lambda lam: cv.KernelRidge(linear_kernel, lam),
}


@pytest.mark.parametrize("name", RIDGES)
def test_training_residual_below_the_float_range(name):
    t, x = 2.**-1074, 2.**-500
    X, y, Z, u = np.array([[x], [x]]), np.array([t, t]), np.array([[2.**574]]), np.zeros(1)
    model = RIDGES[name](2.**-1001)
    fit, cold = model.fit(X, y), model.fit(X[1:], y[1:], nominal_size=2)
    refit = (fit.losses(Z, u) - cold.losses(Z, u))[0]
    assert refit == pytest.approx(7 / 36, rel=1e-13)
    assert fit.delta(Z, u, np.array([0]))[0, 0] == pytest.approx(7 / 36, rel=1e-13)


@pytest.mark.parametrize("name", RIDGES)
def test_small_coordinate_with_a_large_partner(name):
    X, y = np.eye(2), np.array([0., 2.**600])
    Z, u = np.array([[2.**500, 2.**-600]]), np.zeros(1)
    fit = RIDGES[name](.5).fit(X, y)
    assert fit.predict(Z)[0, 0] == pytest.approx(.5, rel=1e-14)
    np.testing.assert_allclose(fit.delta(Z, u, np.arange(2)), [[0., .25]], rtol=1e-14)


@pytest.mark.parametrize("form", ["primal", "dual"])
def test_features_of_very_different_size(form):
    """The same data in other units: rescaling a feature and its penalty changes no prediction."""
    X = np.diag([2.**600, 2.**-600])
    y = np.array([3., 2.**600])
    fit = cv.Ridge(.5, form).fit(X, y)
    np.testing.assert_allclose(
        fit.predict(np.array([[2.**600, 0.], [0., 1.]]))[:, 0], [3., 1.], rtol=1e-14)
    change = fit.delta(np.array([[0., 1.]]), np.zeros(1), np.array([1]))
    np.testing.assert_allclose(change, [[1.]], rtol=1e-14)


def test_banded_products_match_rational_arithmetic():
    rng = np.random.default_rng(0)
    for _ in range(20):
        a, b = (np.ldexp(rng.normal(size=shape), rng.integers(-900, 900, size=shape))
                * (rng.random(shape) < .7) for shape in ((3, 6), (6, 2)))
        ea, eb = rng.integers(-700, 700, size=(3, 1)), rng.integers(-700, 700, size=(1, 2))
        values, exponent = _product((a, ea), (b, eb))
        exponent = np.broadcast_to(exponent, values.shape)
        for i in range(3):
            for j in range(2):
                unit = Fraction(2)**int(ea[i, 0] + eb[0, j])
                terms = [Fraction(x) * Fraction(z) * unit for x, z in zip(
                    a[i], b[:, j], strict=True)]
                got = Fraction(float(values[i, j])) * Fraction(2)**int(exponent[i, j])
                assert abs(got - sum(terms)) <= sum(map(abs, terms)) / 2**49


def test_ordinary_products_are_one_blas_call():
    rng = np.random.default_rng(1)
    a, b = rng.normal(size=(5, 4)), rng.normal(size=(4, 3))
    np.testing.assert_array_equal(_restore(*_product((a, 0), (b, 0))), a @ b)
    np.testing.assert_array_equal(_restore(*_add((a, 0), (-a / 3, 0))), a - a / 3)
    np.testing.assert_array_equal(_restore(*_product((np.zeros((2, 4)), 0), (b, 0))), 0)


# ---------------------------------------------------------------------------------- clone contract
class Rebinding(BaseEstimator):
    def __init__(self, config):
        self.config = config

    def __sklearn_clone__(self):
        self.config = self.config.copy()
        return type(self)(self.config)

    def fit(self, X, y):
        return self

    def predict(self, X):
        return np.zeros(len(X))


@pytest.mark.parametrize("config", [[], {}, np.zeros(3)])
def test_a_clone_hook_cannot_rebind_the_original_to_shared_state(config):
    with pytest.raises(ValueError, match="clone (reused|shares)"):
        cv.BlackBox(Rebinding(config)).fit(np.ones((4, 1)), np.zeros(4))


def test_a_clone_hook_may_keep_private_records():
    class Counting(Rebinding):
        def __sklearn_clone__(self):
            self._clones = getattr(self, "_clones", 0) + 1
            return type(self)(self.config.copy())

    estimator = Counting([1])
    r = cv.cv_trace(estimator, np.ones((8, 1)), np.arange(8.) % 3, K=2, method="refit")
    assert estimator._clones == r.n_fits and estimator.config == [1]


class Views(BaseEstimator):
    """Two array parameters and a hook that decides how their copies share storage."""

    def __init__(self, first, second, rebuild="deepcopy"):
        self.first, self.second, self.rebuild = first, second, rebuild

    def __sklearn_clone__(self):
        if self.rebuild == "deepcopy":
            return type(self)(self.first.copy(), self.second.copy(), self.rebuild)
        buffer = np.zeros(8)
        start = {"tied": 1, "shifted": 2, "separate": 4}[self.rebuild]
        return type(self)(buffer[:3], buffer[start:start + 3], self.rebuild)

    fit, predict = Rebinding.fit, Rebinding.predict


@pytest.mark.parametrize("overlapping,rebuild,accepted", [
    (True, "tied", True), (True, "deepcopy", False), (True, "shifted", False),
    (True, "separate", False), (False, "deepcopy", True), (False, "separate", True),
    (False, "tied", False),
])
def test_views_keep_their_overlap(overlapping, rebuild, accepted):
    buffer = np.arange(4.)
    second = buffer[1:] if overlapping else np.arange(3.)
    model = cv.BlackBox(Views(buffer[:-1], second, rebuild))
    if accepted:
        model.fit(np.ones((4, 1)), np.zeros(4))
    else:
        with pytest.raises(ValueError, match="share storage"):
            model.fit(np.ones((4, 1)), np.zeros(4))


# -------------------------------------------------------------------------- checks before training
class Untrainable(LinearRegression):
    def fit(self, X, y):
        raise AssertionError("the input must be refused before training")


@pytest.mark.parametrize("loss", ["squared", "absolute", "zero_one", "brier"])
def test_named_losses_need_scalar_responses(loss):
    X, y = np.arange(8.)[:, None], np.ones((8, 1))
    with pytest.raises(ValueError, match="scalar response"):
        cv.cv_trace(Untrainable(), X, y, K=2, loss=loss)
    with pytest.raises(ValueError, match="scalar response"):
        B.make_evaluator(Untrainable(), X, y, loss=loss)


def test_a_custom_loss_may_reduce_several_outputs():
    X, y = np.arange(8.)[:, None], np.ones((8, 2))
    r = cv.cv_trace(LinearRegression(), X, y, K=2, method="refit",
                    loss=lambda p, z: ((p - z)**2).sum(axis=1))
    assert r.estimate == pytest.approx(0, abs=1e-20)


def test_sample_axes_are_checked_by_every_entry_point():
    X, y = np.ones((5, 1)), np.zeros(4)
    with pytest.raises(ValueError, match="sample axis"):
        cv.models.subsample_trace(cv.Ridge(), X, y, cv.fold_indices(4, 2), m=1)
    with pytest.raises(ValueError, match="sample axis"):
        B.make_evaluator(cv.Ridge(), X, y)


def test_sign_loss_of_a_regression_forest_needs_binary_labels():
    from sklearn.ensemble import RandomForestRegressor

    class Forest(RandomForestRegressor):
        fit = Untrainable.fit

    y = np.array([0., 1., -1., 1.] * 2)
    with pytest.raises(ValueError, match="binary labels"):
        cv.cv_trace(BaggedEnsemble(Forest(), "zero_one"), np.ones((8, 1)), y, K=2)


@pytest.mark.parametrize("D,m", [(-1., None), (0., 0), (0., 1.5), (math.nan, None)])
def test_impossible_null_does_not_hide_invalid_arguments(D, m):
    bridge = cv.ZeroBridge((0., 1.))
    with pytest.raises(ValueError):
        bridge.p_value(2., 0., D, 2, 2, finite_holdout=m)
    assert bridge.p_value(2., 0., 0., 2, 2, finite_holdout=3) == 0.


@pytest.mark.parametrize("hard", [False, True])
def test_one_step_overflow_has_the_message_of_the_package(hard):
    task, loss = ("classification", "zero_one") if hard else ("regression", "squared")
    model = cv.OneStepNet(tau=2.**1000, task=task, loss=loss, init=(np.zeros((1, 1)), np.ones(1)))
    with pytest.raises(ValueError, match="float64 range"):
        model.fit(np.full((2, 1), 2.**100), np.ones(2))


# --------------------------------------------------------------------------- very large null values
LARGE = 2.**60


def constant(X, y):
    return lambda Z: np.zeros(len(Z))


def shifted_pair():
    first = cv.BlackBox(constant, lambda p, y: np.full(len(y), LARGE))
    return first, cv.BlackBox(constant, "absolute")


@pytest.mark.parametrize("null,sign", [(LARGE, -1), (LARGE - 128, 1), (0., 1)])
def test_null_contrast_is_formed_before_rounding(null, sign):
    y, X = np.array([1., 3.] * 4), np.zeros((8, 1))
    r = cv.paired_cv_test(*shifted_pair(), X, y, K=2, null=null, method="refit", df="normal",
                          allow_custom_loss_mismatch=True)
    assert r.difference == LARGE  # rounds the mean LARGE - 2
    se = math.sqrt(4 / 3 / 8)
    assert r.statistic == pytest.approx((LARGE - null - 2) / se, rel=1e-14)
    assert math.copysign(1, r.statistic) == sign and r.p_value < 1e-5
    assert not r.interval[0] <= null <= r.interval[1]


def test_null_at_the_exact_mean_is_kept():
    y, X = np.array([1., 3.] * 4), np.zeros((8, 1))
    r = cv.paired_cv_test(cv.BlackBox(constant, lambda p, y: y + 1.), cv.BlackBox(constant,
                          lambda p, y: 0 * y), X, y, K=2, null=3., method="refit",
                          allow_custom_loss_mismatch=True)
    assert (r.statistic, r.p_value) == (0., 1.) and r.interval == r.trace.interval()


def test_reference_methods_read_exact_paired_differences():
    y, X = np.array([1., 3.] * 4), np.zeros((8, 1))
    large = B.make_evaluator(LossDifference(*shifted_pair()), X, y)
    plain = B.make_evaluator(LossDifference(cv.BlackBox(constant, lambda p, y: 0 * y),
                                            cv.BlackBox(constant, "absolute")), X, y)
    assert set(large(np.arange(4), np.arange(4, 8))) == {LARGE}  # rounded for display
    for method, options in (
        (B.dietterich_5x2, {}), (B.five_x_two_cv, {}), (B.corrected_resampled_t, {"K": 2}),
        (B.austern_zhou_half_sample, {"K": 2}), (B.bates_nested_cv, {"K": 4, "repeats": 3}),
        (B.fava_brs, {"repeats": 10}),
    ):
        a, b = method(large, 8, **options), method(plain, 8, **options)
        assert a.half_width == b.half_width > 0 and a.n_fits == b.n_fits
        assert a.center == b.center + LARGE
