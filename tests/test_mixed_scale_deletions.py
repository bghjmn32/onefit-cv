"""Cancellation, fold scaling and independent estimator state."""

import json
from enum import Enum
from pathlib import Path
from unittest.mock import patch

import numpy as np
import pytest
from scipy.stats import norm
from sklearn.base import BaseEstimator
from sklearn.dummy import DummyClassifier
from sklearn.linear_model import LinearRegression
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import FunctionTransformer

import cvtrace as cv
from cvtrace.core import loo_center
from cvtrace.models import FoldFit, Model

SCALE = 8e153


@pytest.fixture(params=["native", "binary64"])
def precision(request, monkeypatch):
    if request.param == "binary64":
        monkeypatch.setattr(np, "longdouble", np.float64)
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        yield


def _table(b):
    table = np.zeros((2 * b, 2 * b))
    if b == 3:
        table[:3, 3] = [2.**60, -2.**60, 1.]
        table[3:, 2] = [1., 0., 0.]
        return table, [0., 0., 1., 1., 0., 0.]
    table[:2, 2:] = table[2:, :2] = SCALE * np.array([[1., 1.], [-1., -1.]])
    return table, np.zeros(4)


class _TableModel(Model):
    def __init__(self, table):
        self.table = table

    def fit(self, X, y, nominal_size=None):
        table = self.table
        train = X.ravel()
        b = len(table) // 2

        class Fit(FoldFit):
            def losses(self, Z, u):
                if len(train) == b:
                    return np.zeros(b)
                missing = np.setdiff1d(np.arange(2 * b), np.r_[train, Z.ravel()])
                return -table[Z.ravel(), missing]

            def delta(self, Z, u, cols):
                return table[np.ix_(Z.ravel(), train[cols])]

        return Fit()


@pytest.mark.parametrize("b", [2, 3])
def test_reciprocal_trace_all_paths(precision, b):
    table, expected = _table(b)
    folds = cv.fold_indices(2 * b, 2)
    result = cv.cv_trace(_TableModel(table), np.arange(2 * b)[:, None], np.zeros(2 * b),
                         K=2, method="refit")
    for value, rows in (cv.cross_fold_trace(table, folds),
                        cv.chunked_trace(lambda i, j: table[np.ix_(folds[i], folds[j])], folds)[:2],
                        (result.C, result.q)):
        np.testing.assert_array_equal(rows, expected)
        assert value == pytest.approx(np.mean(expected))


def test_column_totals_before_and_after_cancellation(precision):
    folds = np.arange(8).reshape(2, 4)
    table = np.zeros((8, 8))
    table[:4, 4] = [1e308, 1e308, -1e308, -1e308]
    table[:4, 5] = [2.**60, 1., -2.**60, 0.]
    expected = np.eye(8)[5]
    dense = cv.CVTraceResult.from_table(np.zeros(8), table, folds)
    chunked = cv.chunked_trace(lambda i, j: table[np.ix_(folds[i], folds[j])], folds)
    refit = cv.cv_trace(_TableModel(table), np.arange(8)[:, None], np.zeros(8),
                        K=2, method="refit")
    for sums in (dense.column_sums, chunked[2], refit.column_sums):
        np.testing.assert_array_equal(sums, expected)


def test_cancellation_between_separate_fold_pairs(precision):
    folds = np.arange(8).reshape(4, 2)
    table = np.zeros((8, 8))
    block = SCALE * np.array([[1., -1.], [-1., 1.]])
    for i, j, sign in [(0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 0, -1)]:
        table[np.ix_(folds[i], folds[j])] = block
        table[np.ix_(folds[j], folds[i])] = sign * block
    value, rows, _ = cv.chunked_trace(lambda i, j: table[np.ix_(folds[i], folds[j])], folds)
    np.testing.assert_array_equal(rows, 0.)
    assert value == 0.


def test_sampled_control_difference_before_restoring_units(precision):
    signs = np.tile([1., -1., 1., -1.], 2)
    table = np.repeat((1.5 * SCALE * signs)[:, None], 8, axis=1)
    result = cv.cv_trace(_TableModel(table), np.arange(8)[:, None], np.zeros(8),
                         K=2, method="subsample", m=2)
    np.testing.assert_array_equal(result.q, 0)
    assert result.info["C_subsample_se"] == 0


def test_center_small_remainders_and_overflowing_totals(precision):
    large = 2.**60
    block = np.array([[large, large, 1., -large, -large],
                      [large, -large, large, 1., 2.]]).T
    assert loo_center(block)[2, 0] == 1.
    np.testing.assert_array_equal(loo_center(np.array([[1e308], [1e308], [0.]]))[:, 0],
                                  [5e307, 5e307, -1e308])


def _probe(n):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, sgd

    x = torch.arange(n, dtype=torch.float64)
    return CVProbe(x.new_tensor(0.), lambda p, x, y: -p * x, lambda p, x, y: p * x,
                   sgd(1.), x, x.clone(), 1, 2)


@pytest.mark.parametrize("b", [2, 3])
def test_probe_refit_uses_same_contrasts(precision, b, monkeypatch):
    torch = pytest.importorskip("torch")
    table, expected = _table(b)
    probe = _probe(2 * b)
    monkeypatch.setattr(probe, "_change", lambda k, j: torch.from_numpy(table[k*b:(k+1)*b, j]))
    assert probe.refit_cross_term(b) == pytest.approx(np.mean(expected))


def test_probe_trace_cancels_even_when_row_sums_exceed_float_range(precision, monkeypatch):
    torch = pytest.importorskip("torch")
    probe = _probe(4)
    table, _ = _table(2)
    table[2:, 1] *= -1.
    monkeypatch.setattr(probe, "_change", lambda k, j: torch.from_numpy(table[2*k:2*k+2, j]))
    assert probe.refit_cross_term(2) == 0.


def test_underflowed_operands_can_change_a_decision(precision):
    z = 2.**-537
    X = np.array([[-.375 * z, 0.], [z, 1.]])
    y = np.ones(2)
    W = np.array([[0., np.arctanh(.5)], [-2.**99 * z, 0.]])
    model = cv.OneStepNet(width=2, tau=2.**101, loss="zero_one", init=(W, np.array([2.**-99, .5])))
    Z = np.array([[z, 0.]])
    fit = model.fit(X, y)
    cold = model.fit(X[1:], y[1:], nominal_size=2)
    score = fit.deleted_predictions(Z, np.array([0]))[0, 0]
    assert score == cold.predict(Z)[0] > 0
    assert fit.extra_fits == 0


@pytest.mark.parametrize("loss", ["brier", "log_loss", "log", "logistic", "squared", "zero_one"])
def test_dominant_gradient_deletion(precision, loss):
    X = np.array([[2.**60], [1.]] * 2)
    y = np.ones(4)
    task = "regression" if loss == "squared" else "classification"
    net = cv.OneStepNet(tau=4., task=task, loss=loss, init=(np.zeros((1, 1)), np.ones(1)))
    with patch.object(net, "fit", wraps=net.fit) as fit:
        result = cv.cv_trace(net, X, y, K=2)
        assert fit.call_count == 2 and result.n_extra_fits == 0
    reference = cv.cv_trace(net, X, y, K=2, method="refit")
    for name in ("q", "C", "column_sums"):
        np.testing.assert_allclose(getattr(result, name), getattr(reference, name),
                                   rtol=1e-12, atol=1e-15)


@pytest.mark.parametrize("model", [cv.Ridge(.5), cv.KernelRidge(lambda x, y: x @ y.T, lam=.5)])
@pytest.mark.parametrize("power", [-600, 600])
def test_scaled_prediction_displacement(precision, model, power):
    X, y = np.ones((2, 1)), np.full(2, 2.**power)
    Z, u = np.array([[2.**-power]]), np.array([2 / 3])
    fit = model.fit(X, y)
    cold = model.fit(X[1:], y[1:], nominal_size=2)
    actual = fit.delta(Z, u, np.array([0]))[0, 0]
    assert actual == pytest.approx(-1 / 36, abs=1e-12)
    assert actual == pytest.approx((fit.losses(Z, u) - cold.losses(Z, u))[0])


def test_linearized_ridge_balances_three_factors(precision):
    fit = cv.Ridge(.5, linearized=True).fit(np.ones((2, 1)), np.full(2, 2.**-600))
    Z = np.array([[2.**600]])
    actual = fit.delta(Z, np.array([5 / 3]), np.array([0]))[0, 0]
    assert actual == pytest.approx(-2 / 9)


def test_feature_and_row_scaling(precision):
    y = np.tile([-1., 1.], 4)
    model = cv.Standardized(cv.Ridge(.5))
    ordinary = cv.cv_trace(model, y[:, None], y, K=2)
    large = cv.cv_trace(model, (SCALE * y)[:, None], y, K=2)
    np.testing.assert_allclose(large.losses, ordinary.losses)
    fit = cv.Standardized(cv.Ridge(), row_norm=True).fit(np.zeros((8, 4)), y)
    np.testing.assert_allclose(fit.transform(np.full((1, 4), SCALE)), 1.)


def test_nested_interval_retains_inner_floor(precision):
    def evaluate(train, test):
        scale = 1e-20 if len(train) == 2 else SCALE
        return np.tile([-scale, scale], len(test) // 2)

    result = cv.baselines.bates_nested_cv(evaluate, n=6, K=3, repeats=1, rng=0)
    np.testing.assert_allclose(result.half_width, norm.isf(.025) * np.sqrt(2 / 11) * 1e-20,
                               rtol=1e-12, atol=0.)


class _Configured(BaseEstimator):
    def __init__(self, token):
        self.token = token

    def __sklearn_clone__(self):
        return type(self)(self.token)

    def fit(self, X, y):
        return self

    def predict(self, X):
        return np.zeros(len(X))


def _fit(model):
    return cv.BlackBox(model).fit(np.ones((4, 1)), np.ones(4))


@pytest.mark.parametrize("scalar", [str, float, int, bytes, complex, np.float64])
def test_scalar_subclasses_with_state(scalar):
    class Token(scalar):
        pass

    token = Token(1)
    token.history = []
    with pytest.raises(ValueError, match="mutable"):
        _fit(_Configured(token))
    assert token.history == []


def test_slotted_scalar_and_structured_views():
    class Token(str):
        __slots__ = ("history",)

    token = Token("option")
    token.history = []
    class Option(Enum):
        DEFAULT = token

    for value in (token, Option.DEFAULT, np.zeros(1, dtype=[("item", object)])[0]):
        with pytest.raises(ValueError, match="clone"):
            _fit(_Configured(value))


def test_distinct_scalar_views_cannot_share_record_storage():
    records = np.zeros(1, dtype=[("x", float)])

    class View(_Configured):
        def __sklearn_clone__(self):
            return type(self)(records[0])

    with pytest.raises(ValueError, match="storage"):
        _fit(View(records[0]))


def test_live_estimators_of_different_types_cannot_share_state():
    shared = []

    class First(_Configured):
        def __sklearn_clone__(self):
            return type(self)(shared)

    class Second(First):
        pass

    live = _fit(First([]))
    with pytest.raises(ValueError, match="previous fit"):
        _fit(Second([]))
    assert live is not None


def test_numpy_function_parameter():
    pipe = make_pipeline(FunctionTransformer(np.nan_to_num), LinearRegression())
    result = cv.cv_trace(pipe, np.arange(8.)[:, None], np.arange(8.), K=2, seed=3)
    assert result.n_fits == 10


def test_extreme_selection_gap(precision):
    one, large = (cv.CVTraceResult.from_table(np.full(4, v), np.zeros((4, 4)), 2)
                  for v in (1., 1e308))
    grid = cv.select_winner([large, one])
    assert grid.winner == 1 and grid.winner_locked and grid.winner_locked_training


def test_callable_loss_with_a_string_base():
    class Loss(str):
        def __call__(self, prediction, target):
            return np.full(len(target), 7.)

    learner = cv.as_model(DummyClassifier(), loss=Loss("zero_one"))
    y = np.tile([0, 1], 4)
    assert not learner.scores_classes and learner.loss_scale(y) is None
    assert learner.loss_bounds is None
    result = cv.cv_trace(learner, y[:, None], y, K=2)
    np.testing.assert_array_equal(result.losses, 7.)


def test_record_integer_identity():
    record = _probe(4).record(0, h=1, rounds=1, check=0)
    from cvtrace.cvprobe import _checked_record, compare

    record["meta"].update(seed=np.uint64(2**63), format=np.uint8(2))
    meta = _checked_record(record)["meta"]
    assert type(meta["seed"]) is type(meta["format"]) is int
    other = dict(record, meta=dict(record["meta"], seed=np.int64(2**63 - 1)))
    with pytest.raises(ValueError, match="different seed"):
        compare(record, other)


def test_data_alias_warning():
    pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe

    assert ".data" in CVProbe.__doc__
    assert "`.data`" in (Path(__file__).parents[1] / "docs/ONE_MODEL.md").read_text()


def test_repeated_neighbor_deletions():
    fit = cv.NearestNeighbors(1).fit(np.arange(3.)[:, None], np.arange(3.))
    actual = fit.delta(np.zeros((1, 1)), np.zeros(1), np.array([0, 0]))
    np.testing.assert_array_equal(actual, [[-1., -1.]])


def test_eager_validation():
    with pytest.raises(ValueError, match="form"):
        cv.Ridge(form="unknown")
    for cls in (cv.TrajectoryNet, cv.OneStepNet):
        with pytest.raises(ValueError, match="loss"):
            cls(loss="unknown")
        with pytest.raises(ValueError, match="tau"):
            cls(tau=-.1)
        assert cls(tau=0.).tau == 0.


def test_extended_summary_preserves_finite_values():
    if np.finfo(np.longdouble).maxexp <= np.finfo(float).maxexp:
        pytest.skip("needs extended squared units")
    for scale in (1e160, 1e-180):
        result = cv.CVTraceResult.from_table(np.tile([-scale, scale], 2), np.zeros((4, 4)), 2)
        data = json.loads(json.dumps(result.summary()))
        assert np.longdouble(data["D"]) == result.D
