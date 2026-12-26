"""Regression cases for deletion ownership, contrast precision and probe records."""

import copy
import math

import numpy as np
import pytest
from sklearn.base import BaseEstimator, ClassifierMixin
from sklearn.linear_model import LinearRegression

import cvtrace as cv
from cvtrace import baselines
from cvtrace._checks import check_variance
from cvtrace.core import chunked_trace, loo_center
from cvtrace.models.base import FoldFit, Model
from cvtrace.models.paired import LossDifference

HAS_EXTENDED_LONGDOUBLE = np.finfo(np.longdouble).maxexp > np.finfo(float).maxexp


def _data():
    return np.array([[1.], [2.], [1.], [2.]]), np.zeros(4)


def test_fixed_mutating_predictor_and_loss():
    X, y = _data()

    def learner(A, b):
        def predict(Z):
            Z[:, 0] *= 2
            return Z[:, 0]
        return predict

    result = cv.cv_trace(learner, X, y, K=2, method="refit")
    assert result.C == 0
    np.testing.assert_array_equal(result.losses, [4, 16, 4, 16])
    shared = np.array([3., 7.])

    def loss(prediction, target):
        target += 1
        prediction += target
        return prediction

    model = cv.BlackBox(lambda A, b: lambda Z: shared, loss)
    result = cv.cv_trace(model, X, y, K=2, method="refit")
    np.testing.assert_array_equal(result.losses, [4, 8, 4, 8])
    np.testing.assert_array_equal(result.column_sums, 0)
    np.testing.assert_array_equal(shared, [3, 7])
    np.testing.assert_array_equal(X, _data()[0])
    np.testing.assert_array_equal(y, 0)


class _Classifier(ClassifierMixin, BaseEstimator):
    def fit(self, X, y):
        self.classes_ = np.arange(2)
        return self

    def decision_function(self, X):
        X[:, 0] *= 0.25
        return X[:, 0]

    def predict_proba(self, X):
        p = self.decision_function(X)
        return np.column_stack((1 - p, p))

    def predict(self, X):
        return self.decision_function(X) >= 0.5


def test_private_classifier_prediction_inputs():
    X, y = _data()
    for loss in ("squared", "zero_one"):
        fit = cv.BlackBox(_Classifier(), loss).fit(X, y)
        np.testing.assert_array_equal(fit.losses(X, y), fit.losses(X, y))
        np.testing.assert_array_equal(X, _data()[0])


class _Writer(Model, FoldFit):
    def fit(self, X, y, nominal_size=None):
        return self

    def losses(self, X, y):
        X *= 2
        y += 1
        return X[:, 0] + y

    def delta(self, X, y, cols):
        return self.losses(X, y)[:, None] + cols


def test_custom_fit_cannot_mutate_another_evaluation():
    X, y = _data()
    pair = LossDifference(_Writer(), _Writer())
    for method in ("analytic", "refit"):
        r = cv.cv_trace(pair, X, y, K=2, method=method)
        np.testing.assert_array_equal(r.losses, 0)
        np.testing.assert_array_equal(r.column_sums, 0)
    r = cv.cv_trace(_Writer(), X, y, K=2, method="refit")
    np.testing.assert_array_equal(r.column_sums, 0)
    evaluate = baselines.make_evaluator(_Writer(), X, y)
    for _ in range(2):
        np.testing.assert_array_equal(evaluate([0, 1], [2, 3]), [3, 5])


def test_nested_trainable_clone_must_be_fresh():
    class Wrapper(BaseEstimator):
        def __init__(self, nested):
            self.nested = nested

        def __sklearn_clone__(self):
            return Wrapper(self.nested)

        def fit(self, X, y):
            return self

        def predict(self, X):
            return np.zeros(len(X))

    with pytest.raises(ValueError, match="reused"):
        cv.BlackBox(Wrapper(LinearRegression())).fit(*_data())


@pytest.mark.parametrize("offset,step", [(0., 1.), (1e12, np.spacing(1e12))])
def test_constant_deletion_shift_preserves_variance_and_selection(offset, step):
    e = step * np.array([0., 1., 0., 1.])
    delta = np.zeros((4, 4))
    delta[:2, 2:] = delta[2:, :2] = -(2.**54)
    result = cv.CVTraceResult.from_table(offset + e, delta, 2)
    assert result.D == result.expected_risk_variance() == step**2 / 2
    assert result.C == 0
    a = cv.CVTraceResult.from_table(offset + e, np.zeros_like(delta), 2)
    b = cv.CVTraceResult.from_table(offset + 2 * e, delta, 2)
    assert cv.select_winner([a, b]).limits == pytest.approx((math.sqrt(2), math.inf))


def test_fixed_risk_centring_precedes_squaring():
    # A zero design reduces the estimator to the population variance of y squared.
    anchor = 1e12
    y = anchor + np.spacing(anchor) * np.array([1., 0., 3., 1., 2., -3., -3., 2.])
    expected = ((y - anchor) * (y + anchor)).var()
    actual = cv.fixed_risk_variance(np.zeros((len(y), 1)), y, 2)
    assert actual == pytest.approx(expected, rel=1e-14)


@pytest.mark.skipif(not HAS_EXTENDED_LONGDOUBLE, reason="needs extended squared units")
@pytest.mark.parametrize("scale", [1e-160, 1e-200])
def test_core_tiny_interval_and_holdout(scale):
    unit = np.tile([0., 1., 2.], 2)
    reference, small = [cv.CVTraceResult.from_table(unit * s, np.zeros((6, 6)), 2)
                        for s in (1., scale)]
    assert check_variance("D", np.longdouble(scale)**2) > 0
    assert small.D > 0
    for use_holdout in (False, True):
        widths = [r.interval_report(holdout_losses=r.losses if use_holdout else None).width
                  for r in (reference, small)]
        assert widths[1] / scale == pytest.approx(widths[0], rel=1e-13)


@pytest.mark.skipif(not HAS_EXTENDED_LONGDOUBLE, reason="needs extended squared units")
def test_tiny_nonzero_trace_keeps_its_interval_width():
    rng = np.random.default_rng(42)
    losses, delta = rng.normal(size=8), rng.normal(size=(8, 8))
    ref, small = [cv.CVTraceResult.from_table(s * losses, s * delta, 2)
                  for s in (1., 1e-160)]
    assert small.C != 0
    assert small.C / small.D == pytest.approx(ref.C / ref.D, rel=1e-13)
    assert small.interval_report().width / 1e-160 == pytest.approx(ref.interval_report().width)


def _probe(scale=1., rows=(0., 1., 0., 1.)):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, sgd

    x = torch.tensor(rows, dtype=torch.float64)
    return CVProbe(x.new_tensor(0.), lambda p, x, y: -p * x,
                   lambda p, x, y: scale * p * x, sgd(1.), x, x.clone(), 1, 2)


@pytest.mark.parametrize("offset,step", [(float(2**52), 1.), (1e12, np.spacing(1e12))])
def test_probe_translation_and_exhaustive_refit(offset, step):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, _moments, sgd

    x = torch.ones(4, dtype=torch.float64)
    y = torch.tensor([offset, offset + step] * 2, dtype=torch.float64)
    probe = CVProbe(x.new_tensor(-2.), lambda p, x, y: -p * x,
                    lambda p, x, y: (y - offset) + p * y, sgd(2.), x, y, 1, 2)
    assert probe._centre(y[:2]).tolist() == [-step, step]
    assert _moments(y.reshape(2, 2))[1] == step**2 / 2
    assert probe.refit_cross_term(2) == 0.
    z = torch.tensor([1., -2., 0., 3., 1., -2., 0., -1.], dtype=torch.float64)
    shifted = (1e12 + 1e-4 * z).reshape(2, 4)
    assert _moments(shifted)[1] == _moments(shifted - 1e12)[1]


@pytest.mark.parametrize("mode", ["pairs", "pooled", "ring"])
def test_nonzero_monte_carlo_error_in_extreme_units(mode):
    pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe

    for magnitude in (1e-200, 1e200, 1e160, 1e-160):
        error = CVProbe._monte_carlo_error([0., 0.5 * magnitude], 2, mode)
        assert error / magnitude == pytest.approx(0.25, rel=1e-14)
    assert CVProbe._monte_carlo_error([2**52, 2**52 + 1], 2, mode) == 0.5


@pytest.mark.skipif(not HAS_EXTENDED_LONGDOUBLE, reason="needs extended squared units")
@pytest.mark.parametrize("scale", [1e160, 1e-160])
def test_probe_interval_and_adaptive_rounds_rescale(scale):
    pytest.importorskip("torch")
    from cvtrace.cvprobe import compare

    def results(s):
        probe = _probe(s)
        yield probe.run(rounds=6, check=0)
        yield compare(probe.record(0, rounds=6, check=0))
        yield _probe(s, (-1., 2., -2., 3.)).run(check=0, tol=0.25)

    for unit, scaled in zip(results(1.), results(scale), strict=True):
        assert unit.C_se > 0 and np.isfinite(scaled.C_se)
        assert scaled.C_se / np.longdouble(scale)**2 == pytest.approx(unit.C_se, rel=1e-12)
        assert scaled.rounds == unit.rounds
        np.testing.assert_allclose(np.array(scaled.interval()) / scale, unit.interval(), rtol=1e-12)


def test_record_refit_budget_counts_distinct_influential_rows():
    probe = _probe()
    from cvtrace.cvprobe import compare

    for check, expected in ((0, 0), (2, 4), (5, 7)):
        record = probe.record(0, rounds=1, h=1, check=check)
        assert compare(record).n_extra_fits == expected


def test_record_validation_is_symmetric():
    first = _probe().record(0, check=0)
    other = _probe(rows=(1., 0., 1., 0.)).record(0, check=0)
    from cvtrace.cvprobe import compare

    def refused(bad):
        for args in ((bad,), (bad, other), (other, bad)):
            with pytest.raises(ValueError):
                compare(*args)

    for key in first["meta"]:
        bad = copy.deepcopy(first)
        del bad["meta"][key]
        refused(bad)
    for key, value in (("seed", -1), ("mode", "ring"), ("format", 2.), ("K", 0), ("n", 5),
                       ("h", 3), ("rounds", True), ("rows", "bad"), ("design", None)):
        refused({**first, "meta": {**first["meta"], key: value}})
    good = _probe().record(0, check=1)
    for key in ("loss", "alpha", "beta", "check_linear", "check_true"):
        bad = copy.deepcopy(good)
        bad[key].flatten()[0] = math.inf
        refused(bad)
        refused({**good, key: good[key][None]})
    for key, value in (("rounding", [math.nan]), ("refits", -1), ("exchangeable", 1),
                       ("growth", math.inf), ("adjoint", math.nan), ("agreement", (1., math.inf))):
        refused({**good, "learner": {**good["learner"], key: value}})
    for args in ((first, other), (other, first)):
        with pytest.raises(ValueError, match="rows"):
            compare(*args)


def test_public_boundaries():
    for bad in (-1, np.nan, np.inf):
        with pytest.raises(ValueError):
            cv.Standardized(cv.Ridge(), clip=bad)
    with pytest.raises(ValueError):
        loo_center(np.ones((1, 3)))
    with pytest.raises(ValueError):
        chunked_trace(lambda t, s: np.zeros((2, 2)), np.array([[0, 1], [1, 3]]))
    with pytest.raises(ValueError):
        cv.ZeroBridge((0., 1.)).applies(0., 0., True)


def test_probe_detects_overlapping_parameter_storage_and_replaced_data():
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import _own

    data = np.arange(6.)
    params = [torch.from_numpy(data[:4]), torch.from_numpy(data[2:])]
    with pytest.raises(ValueError, match="share memory"):
        _own(params, params[0].device)
    probe = _probe()
    probe.X = probe.X.flip(0)
    with pytest.raises(RuntimeError, match="changed"):
        probe.run()


def test_probe_boundaries():
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import covariance_cap

    probe = _probe()
    r = probe.run(check=0)
    mask = torch.tensor([False, False, True, False])
    for bad in (math.inf, math.nan):
        with pytest.raises(ValueError):
            probe.forward(0, torch.tensor([0., 0., bad, 0.]), mask)
        with pytest.raises(ValueError):
            probe.reverse(0, torch.tensor([bad, 0.]), mask)
        with pytest.raises(ValueError):
            r.p_value(bad)
    for args in ((True, 2), (1, 4), (2, 0), (3, 2.5)):
        with pytest.raises(ValueError):
            covariance_cap(*args)
