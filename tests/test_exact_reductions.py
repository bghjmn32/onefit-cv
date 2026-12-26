"""Independent references for reciprocal products, surviving sums and public contracts."""

import json
from enum import Enum
from fractions import Fraction
from types import SimpleNamespace
from unittest.mock import Mock

import numpy as np
import pytest
from scipy.stats import norm
from sklearn.base import BaseEstimator
from sklearn.ensemble import RandomForestRegressor

import cvtrace as cv
from benchmarks import simulation
from cvtrace import baselines
from cvtrace.core import loo_center
from cvtrace.models import FoldFit, Model


@pytest.fixture(params=["native", "binary64"])
def precision(request, monkeypatch):
    if request.param == "binary64":
        monkeypatch.setattr(np, "longdouble", np.float64)
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        yield


class Table(Model):
    def __init__(self, table, proxy=None):
        self.table = table
        self.proxy = table if proxy is None else proxy

    def fit(self, X, y, nominal_size=None):
        train = X[:, 0]
        table, proxy = self.table, self.proxy

        class Fit(FoldFit):
            def losses(self, Z, u):
                missing = np.setdiff1d(np.arange(len(table)), np.r_[train, Z[:, 0]])
                return -table[Z[:, 0], missing] if missing.size else np.zeros(len(Z))

            def delta(self, Z, u, cols):
                return proxy[np.ix_(Z[:, 0], train[cols])]

        return Fit()


def trace_cases(b):
    if b == 3:
        large = 2.**60
        table = np.zeros((6, 6))
        table[:3, 3] = [large, -large, 1.]
        table[3, :3] = 1.
        half = np.longdouble(.5)
        return table, [1.5 * large - half, -1.5 * large - half, 1., 0., 0., 0.], 0.
    large = 2.**200
    table = np.zeros((8, 8))
    table[0, 2::2] = 1.
    table[2::2, 0] = [large, 1., -large]
    return table, [1., 0., large, 0., 1., 0., -large, 0.], .25


@pytest.mark.parametrize("b", [2, 3])
def test_unrounded_reciprocal_trace(precision, b):
    table, expected, target = trace_cases(b)
    n = len(table)
    folds = cv.fold_indices(n, n // b)
    result = cv.cv_trace(Table(table), np.arange(n)[:, None], np.zeros(n),
                         folds=folds, method="refit")
    dense = cv.CVTraceResult.from_table(np.arange(n), table, folds)
    chunk = cv.chunked_trace(lambda i, j: table[np.ix_(folds[i], folds[j])], folds)
    for value, rows in (cv.cross_fold_trace(table, folds), chunk[:2], (result.C, result.q),
                        (dense.C, dense.q)):
        assert value == target
        np.testing.assert_array_equal(rows, expected)
    if b == 2:
        assert chunk[2][0] == dense.column_sums[0] == result.column_sums[0] == 1.
    assert result.n_extra_fits == n * (len(folds) - 1)


def test_large_fold_digit_products(precision):
    b = 128
    table = np.zeros((2 * b, 2 * b))
    table[:3, b] = [2.**200, -2.**200, 1.]
    table[b, :b] = 1.
    table[0, b+1] = 2.**-1074
    table[b+1, 0] = 1.
    value, rows = cv.cross_fold_trace(table, 2)
    # One changed reciprocal entry contributes the first centered value times -1/(b-1).
    assert rows[b] == pytest.approx(-2.**200 * b / (b - 1)**2)
    assert value == pytest.approx(-2.**200 / (b - 1)**2)


def test_control_correction_retains_exact_fold_mean(precision):
    table, _, _ = trace_cases(3)
    # With one sampled pair the centered entry has a half-unit remainder.
    seed = next(i for i in range(100) if np.random.default_rng(i).integers(3, size=2).sum() == 0)
    proxy = table.copy()
    proxy[2, 3] = 0.
    result = cv.cv_trace(Table(table, proxy), np.arange(6)[:, None], np.zeros(6),
                         folds=cv.fold_indices(6, 2), method="subsample", m=1, seed=seed)
    assert result.info["control_trace"] == 0.
    assert result.C == -1.5


def probe_for(n, k, scale=1.):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, sgd

    x = torch.tensor([-1., 1.] * (n // 2), dtype=torch.float64)
    return CVProbe(x.new_tensor(1.125), lambda p, x, y: -p * x, lambda p, x, y: scale * p * x,
                   sgd(1.), x, torch.zeros_like(x), steps=1, K=k)


@pytest.mark.parametrize("b", [2, 3])
def test_probe_refits_contract_original_entries(precision, monkeypatch, b):
    torch = pytest.importorskip("torch")
    table, _, target = trace_cases(b)
    probe = probe_for(len(table), len(table) // b)
    monkeypatch.setattr(probe, "_change", lambda k, j: torch.from_numpy(table[k*b:(k+1)*b, j]))
    assert probe.refit_cross_term(b) == target


def test_probe_round_average_and_error_precede_unit_restoration(precision, monkeypatch):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import compare

    scale = 8e153
    probe = probe_for(4, 2, scale)
    mixed = torch.tensor([-1., 1.], dtype=torch.float64)
    draws = iter([mixed, mixed.abs(), mixed, mixed, mixed.abs(), mixed.abs()])
    monkeypatch.setattr(probe, "_draw_signs", lambda h: next(draws))
    live = probe.run(h=2, rounds=2, check=0)
    recorded = compare(probe.record(0, h=2, rounds=2, check=0))
    assert (live.method, recorded.method) == ("trajectory", "records")
    for result in (live, recorded):
        assert result.C_raw == result.C == result.C_se == 2 * scale**2
        assert result.se / scale == pytest.approx(np.sqrt((2 * 1.125**2 + 2) / 4))
        assert result.n_extra_fits == 0


def test_record_products_and_paired_contrasts(precision):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import _product_totals, compare

    probe = probe_for(4, 2)
    record = probe.record(0, h=2, rounds=2, check=0)
    large = 2.**200
    a = torch.tensor([[large, 1., -large, 0.], [large, 3., -large, 0.]], dtype=torch.float64)
    record.update(alpha=a, beta=torch.ones_like(a))
    totals, support = _product_totals(a[None], record["beta"][None], 1.)
    assert list(totals) == [1, 3] and support == (6, 8)
    result = compare(record)
    assert result.C_raw == .5 and result.C_se == .25
    other = dict(record, alpha=torch.zeros_like(a), beta=torch.zeros_like(a))
    other["alpha"][:, 0] = 1.
    assert compare(record, other).C_raw == .25


@pytest.mark.parametrize("task,loss,tau,power,target,activation", [
    ("regression", "squared", 2.**-600, 550, 2.**-500, .5),
    ("classification", "zero_one", 2.**-1073, 538, 1., 2.),
])
def test_gradient_products(precision, task, loss, tau, power, target, activation):
    model = cv.OneStepNet(tau=tau, task=task, loss=loss, init=(np.zeros((1, 1)), np.ones(1)))
    X, y = np.array([[2.**power], [0.]]), np.full(2, target)
    fit = model.fit(X, y)
    assert fit.predict(X)[0] == np.tanh(activation)
    np.testing.assert_array_equal(fit.deleted_predictions(X[:1], np.arange(2)),
                                  [[0., np.tanh(activation)]])
    if loss == "zero_one":
        assert fit.losses(X, y)[0] == 0.


def test_second_layer_before_exclusion(precision):
    X = np.ones((3, 1))
    y = np.array([2.**60, 1., -2.**60])
    model = cv.OneStepNet(tau=3., task="regression", loss="squared",
                          init=(np.array([[np.arctanh(.5)]]), np.zeros(1)))
    fit = model.fit(X, y)
    assert fit.a[0] == np.tanh(np.arctanh(.5))  # one half, up to the rounding of tanh here
    assert fit.deleted_predictions(X[:1], np.array([1]))[0, 0] == 0.


@pytest.mark.parametrize("container", [tuple, frozenset])
@pytest.mark.parametrize("singleton", [False, True])
def test_state_on_immutable_container_subclasses(precision, container, singleton):
    class Token(container):
        pass

    token = Token()
    token.count = 0

    class Option(Enum):
        DEFAULT = token

    class Estimator(BaseEstimator):
        def __init__(self, setting):
            self.setting = setting

        def __sklearn_clone__(self):
            return type(self)(self.setting)

        def fit(self, X, y):
            token.count += 1
            return self

        def predict(self, X):
            return np.zeros(len(X))

    estimator = Estimator(Option.DEFAULT if singleton else token)
    with pytest.raises(ValueError, match="mutable"):
        cv.cv_trace(estimator, np.ones((4, 1)), np.zeros(4), K=2, method="refit")
    assert token.count == 0


def test_shared_evaluation_across_chunks(precision, monkeypatch):
    large = 2.**200
    losses = np.array([[large, 1.], [0., large]])
    result = cv.CVTraceResult.from_table(np.arange(4.), np.zeros((4, 4)), 2)
    assert result.evaluation_variance(losses=losses) == .25
    monkeypatch.setattr(simulation, "CHUNK", 1)
    pool = SimpleNamespace(y=np.zeros(2), rows=lambda idx: losses.T[idx])
    fits = [SimpleNamespace(losses=lambda x, y, j=j: x[:, j]) for j in range(2)]
    held = simulation.mean_losses(fits, pool, np.arange(2))
    np.testing.assert_array_equal(held.shared, [0., .5])
    np.testing.assert_array_equal(held.risks, [large / 2, large / 2])
    assert result.evaluation_variance(losses=held.shared) == .25
    assert result.evaluation_variance(losses=[0., 2.**-537]) == 2.**-1074


def test_nested_off_diagonal_products(precision):
    def evaluate(train, test):
        return np.tile([0., 2.], 2) if len(train) == 2 else np.array([8e153, 2.])

    out = baselines.bates_nested_cv(evaluate, n=6, K=3, repeats=1)
    assert out.half_width == pytest.approx(np.sqrt(6/11) * norm.isf(.025))


def test_surviving_neighbor_means(precision):
    X = np.arange(4.)[:, None]
    y = np.array([2.**60, 1., -2.**60, 0.])
    model = cv.NearestNeighbors(3)
    fit = model.fit(X, y)
    cold = model.fit(X[[0, 2, 3]], y[[0, 2, 3]])
    query = X[:1], np.zeros(1)
    assert cold.losses(*query)[0] == 0.
    assert fit.losses(*query)[0] == 1 / 9
    assert fit.delta(*query, np.array([1]))[0, 0] == 1 / 9


def test_missing_member_prediction(precision):
    model = cv.BaggedEnsemble(RandomForestRegressor(n_estimators=1, random_state=0),
                              oob_missing="mean")
    fit = model.fit(np.arange(2.)[:, None], np.array([2.**60, 1.]))
    assert 0 in fit.oob_missing
    assert fit._mean_without[0] == 1.


def test_strict_json_summary(precision):
    result = cv.CVTraceResult.from_table(np.zeros(4), np.zeros((4, 4)), 2)
    summary = json.loads(json.dumps(result.summary(Fraction(19, 20)), allow_nan=False))
    assert summary["level"] == .95
    assert summary["lower"] is summary["upper"] is summary["instability"] is None
    ordinary = cv.CVTraceResult.from_table(np.arange(4.), np.zeros((4, 4)), 2)
    assert json.loads(json.dumps(ordinary.summary(df="normal"), allow_nan=False))["df"] is None


@pytest.mark.parametrize("network", [cv.OneStepNet, cv.TrajectoryNet])
def test_shared_initial_weights(network):
    with pytest.raises(ValueError, match="seed"):
        network(seed=None)
    for W, a in [(np.zeros((2, 1)), np.ones(1)), (np.zeros((1, 1)), np.ones(2)),
                 (np.zeros(1), np.ones(1)), (np.zeros((1, 1)), np.ones((1, 1)))]:
        with pytest.raises(ValueError, match="init"):
            network(init=(W, a))
    net = network(init=(np.zeros((1, 1)), np.ones(1)), seed=None)
    with pytest.raises(ValueError, match="feature"):
        net.fit(np.zeros((2, 2)), np.ones(2))


def test_balanced_standardized_directions(precision):
    for clip in (None, 2.):
        fit = cv.Standardized(cv.Ridge(), row_norm=True, clip=clip).fit(
            np.array([[-1e-200], [1e-200]]), np.zeros(2))
        np.testing.assert_array_equal(fit.transform([[1e200], [-1e200], [0.]]),
                                      [[1.], [-1.], [0.]])


@pytest.mark.parametrize("function", [
    baselines.dietterich_5x2, baselines.five_x_two_cv, baselines.austern_zhou_half_sample,
    baselines.corrected_resampled_t, baselines.bates_nested_cv, baselines.fava_brs,
])
def test_invalid_level_precedes_evaluation(function):
    evaluate = Mock(side_effect=AssertionError)
    for level in (True, np.bool_(False), 0., 1., np.nan, np.inf):
        with pytest.raises(ValueError, match="level"):
            function(evaluate, n=40, level=level)
    evaluate.assert_not_called()


def test_invalid_loss_precedes_training():
    def learner(X, y):
        raise AssertionError

    for loss in ("unknown", "log_loss"):
        with pytest.raises(ValueError, match="loss"):
            cv.BlackBox(learner, loss)
        with pytest.raises(ValueError, match="loss"):
            cv.cv_trace(learner, np.ones((4, 1)), np.zeros(4), K=2, loss=loss)
    with pytest.raises(ValueError, match="loss"):
        cv.as_model(RandomForestRegressor(), loss="unknown")


@pytest.mark.parametrize("model", [
    cv.Ridge(), cv.KernelRidge(lambda x, y: x @ y.T), cv.NearestNeighbors(), cv.OneStepNet(),
])
def test_response_rank(model):
    X, y = np.ones((4, 1)), np.ones((4, 1, 2))
    with pytest.raises(ValueError, match="y"):
        model.fit(X, y)
    with pytest.raises(ValueError, match="y"):
        model.loss_scale(y)
    with pytest.raises(ValueError, match="y"):
        cv.cv_trace(model, X, y, K=2)


def test_centered_shift_range(precision):
    for values in ([1.7e308, -1.7e308], [np.finfo(float).max, -1.]):
        with pytest.raises(ValueError, match="centered shifts overflow float64"):
            loo_center(np.array(values)[:, None])


def test_method_and_fit_count_documentation():
    pytest.importorskip("torch")
    from cvtrace.cvprobe import ProbeResult

    assert 'Applies only to ``method="subsample"``' in cv.cv_trace.__doc__
    assert "logical" in ProbeResult.__doc__ and "checkpoint" in ProbeResult.__doc__
