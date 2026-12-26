"""Numerical, solver and reporting regressions."""

import numpy as np
import pytest

import cvtrace as cv
from benchmarks import datasets, reproduce_tables, simulation
from cvtrace import baselines
from cvtrace.core import loo_center
from cvtrace.models.base import FoldFit, Model, class_loss


@pytest.mark.parametrize("x", [0.3, -0.3, 0.1 * 2**56])
@pytest.mark.parametrize("upper", [False, True])
def test_constant_narrow_endpoint(x, upper):
    width = 2 * abs(np.spacing(x))
    bounds = (x - width, x) if upper else (x, x + width)
    result = cv.CVTraceResult(np.full(1000, x), 2, 0., 0., np.zeros(1000), loss_bounds=bounds)
    assert result.estimate == x
    lo, hi = result.interval()
    assert lo <= x <= hi


class _ColumnFit(FoldFit):
    def __init__(self, value, bad=None):
        self.value, self.bad = value, bad

    def losses(self, X, y):
        return X[:, 0] * self.value

    def delta(self, X, y, cols):
        if len(cols) < len(y) and self.bad is not None:
            return self.bad
        return np.full((len(y), len(cols)), self.value)


class _Columns(Model):
    loss = "column"

    def __init__(self, value, bad=None):
        self.value, self.bad = value, bad

    def fit(self, X, y, nominal_size=None):
        return _ColumnFit(self.value if nominal_size is None else 0., self.bad)


def test_paired_inversion_uses_raw_differences():
    x = 0.3
    lo = x - 8 * np.spacing(x)
    losses = np.full(1000, x)
    losses[0] = lo
    # The normalized sample is near 1 but the rounded mean can lose several spacings.
    for null in (x, lo, x - 2 * np.spacing(x)):
        pair = cv.paired_cv_test(_Columns(1.), _Columns(0.), losses[:, None], np.zeros(1000),
                                 K=2, null=null, loss_bounds=(lo, x))
        assert pair.branch == "zero_bridge"
        assert pair.interval[0] <= x <= pair.interval[1]
        assert (pair.p_value < 0.05) == (null < pair.interval[0] or null > pair.interval[1])
        assert (pair.p_value == 1) == (null == x)


def test_constant_columns_and_translation():
    x = 0.1 * 2**56
    folds = cv.fold_indices(6, 2)
    delta = np.tile([x, -x, 0.3, x, -x, 0.1], (6, 1))
    assert np.array_equal(loo_center(delta[:3]), np.zeros((3, 6)))
    block = np.arange(9.).reshape(3, 3)
    np.testing.assert_array_equal(loo_center(block + x), loo_center(block))
    shifted = np.arange(36.).reshape(6, 6)
    np.testing.assert_array_equal(cv.cross_fold_trace(shifted + x, folds)[1],
                                  cv.cross_fold_trace(shifted, folds)[1])
    sampled = cv.cv_trace(_Columns(x), np.ones((6, 1)), np.zeros(6), K=2, method="subsample", m=2)
    for C, q in (cv.cross_fold_trace(delta, folds),
                 cv.chunked_trace(lambda t, s: delta[np.ix_(folds[t], folds[s])], folds)[:2],
                 (sampled.C, sampled.q)):
        assert C == 0.
        np.testing.assert_array_equal(q, np.zeros(6))
    assert np.isinf(cv.satterthwaite_df(np.full(6, x), np.full(6, x), 2, truncate=False))


@pytest.mark.parametrize("eps", [2.**-28, 2.**-26])
def test_hybrid_refits_ambiguous_cold_support(eps):
    X = np.array([[1., 1 + eps], [0., 0.], [-1., 1.]])
    y = np.array([2., 0., 2.])
    model = cv.Lasso(1/3, tol=1e-8, kkt_tol=1e-5, deletion_policy="hybrid")
    fit = model.fit(X, y)
    Z, u = np.array([[1., 0.]]), np.zeros(1)
    cold = model.fit(X[:2], y[:2], nominal_size=3)
    expected = fit.losses(Z, u) - cold.losses(Z, u)
    assert not fit.exact[2] and fit.to_refit[2]
    for _ in range(2):
        np.testing.assert_allclose(fit.delta(Z, u, np.array([2]))[:, 0], expected, atol=1e-7)
    assert fit.extra_fits == 1


def test_distinct_candidates_at_large_offset():
    e = np.array([1e13, 1e13 + 2] * 2)
    a, b = (cv.CVTraceResult.from_table(v, np.zeros((4, 4)), 2) for v in (e, e[::-1]))
    assert a.estimate == b.estimate
    assert not cv.select_winner([a, a]).exact_tie
    chosen = cv.select_winner([a, b])
    assert chosen.exact_tie and chosen.limits == (0., 0.)
    assert chosen.interval(kind="truncated") == (-np.inf, np.inf)
    assert chosen.interval() == chosen.interval(kind="simultaneous")
    assert np.isnan(chosen.median_unbiased_estimate())


def test_tiny_units_preserve_winner_lock():
    a = np.tile([1e-15, 2e-15], 10)
    runs = [cv.CVTraceResult.from_table(v, np.zeros((20, 20)), 5) for v in (a, a + 1e-14)]
    chosen = cv.select_winner(runs)
    assert chosen.winner_locked and chosen.winner_locked_training


def test_satterthwaite_tiny_units():
    e = np.array([0., 0., 1.] * 2)
    assert cv.satterthwaite_df(e * 1e-90, np.zeros(6), 2, truncate=False) == 20.


def test_constant_holdout_noise_and_independent_certificate():
    shared = np.full(3, 0.1 * 2**56)
    result = cv.CVTraceResult(np.zeros(100), 2, 0., 0., np.zeros(100), loss_bounds=(0., 1.))
    assert result.evaluation_variance(losses=shared) == 0.
    assert result.evaluation_variance(losses=np.tile(shared, (2, 1))) == 0.
    record = simulation.Record(result, shared)
    record.baseline("base", baselines.naive_fold_z(record.table), 2)
    record.target("constant", shared)
    assert record.data["target_noise"]["constant"] == 0.
    assert record.data["target_intervals"]["constant"]["base"] == record.data["intervals"]["base"]
    assert result.interval(holdout_losses=np.zeros(3))[1] > result.interval()[1]


@pytest.mark.parametrize("bad", [np.nan, np.inf, -np.inf, -1., 0.])
@pytest.mark.parametrize("model, key", [(cv.Logistic, "tol"), (cv.ElasticNet, "tol"),
                                        (cv.Lasso, "tol"), (cv.Lasso, "kkt_tol"),
                                        (cv.ElasticNet, "kkt_tol")])
def test_invalid_solver_tolerance(model, key, bad):
    with pytest.raises(ValueError):
        model(**{key: bad})


@pytest.mark.parametrize("bad", [np.nan, np.inf, -np.inf, -1.])
def test_invalid_variance(bad):
    with pytest.raises(ValueError):
        cv.clip_variance(bad, 0., 2, 2)
    with pytest.raises(ValueError):
        baselines.naive_fold_z(np.ones((2, 2))).with_noise(bad)
    if not np.isfinite(bad):
        with pytest.raises(ValueError):
            cv.clip_variance(1., bad, 2, 2)
        X, y = np.ones((4, 1)), np.arange(4.)
        with pytest.raises(ValueError):
            cv.fixed_risk_variance(X, np.array([bad, 1., 2., 3.]), 2)
        X[0] = bad
        with pytest.raises(ValueError):
            cv.fixed_risk_variance(X, y, 2)


def test_fixed_risk_rejects_nonfinite_output():
    with np.errstate(over="ignore", invalid="ignore"), pytest.raises(ValueError):
        cv.fixed_risk_variance(np.zeros((4, 1)), np.arange(4.) * 1e100, 2)


@pytest.mark.parametrize("bad", [np.zeros((3, 1)), np.full((3, 2), np.nan)])
def test_bad_sampled_control(bad):
    with pytest.raises(ValueError, match="control"):
        cv.cv_trace(_Columns(1., bad), np.ones((6, 1)), np.zeros(6), K=2, method="subsample", m=2)


@pytest.mark.parametrize("bad", [[[0.7, 0.3]], [[1.], [1.]], [1.], [[[1.]]], [[np.inf]]])
def test_bad_class_probabilities(bad):
    with pytest.raises(ValueError):
        class_loss("brier", bad, np.array([1]), np.array([1]))


@pytest.mark.parametrize("table, model", [("coverage", "elastic_net"), ("budget", "ridge")])
def test_summary_uses_method_trace(table, model, monkeypatch):
    rng = np.random.default_rng(42)
    X = rng.normal(size=(100, 4))
    data = datasets.Dataset("toy", X, X[:, 0] + rng.normal(size=len(X)), "regression")
    cell = simulation.Cell("toy", model, 40, l1_ratio=0.5)
    pool = simulation.Pool(data, cell)
    observed = {}
    original = simulation.Record.trace

    def capture(self, name, result, **options):
        observed[name] = (result.D, result.C)
        original(self, name, result, **options)

    monkeypatch.setattr(simulation.Record, "trace", capture)
    run = getattr(reproduce_tables, f"{table}_replicate")
    row = run(pool, cell, 0, 1, {"hybrid": True, "reduced": True})
    summary = reproduce_tables.summarize(cell, [row, row], len(pool), table)
    assert len(set(observed.values())) > 1
    for item in summary:
        if item["method"] in observed:
            assert (item["mean_D"], item["mean_C"]) == observed[item["method"]]
            assert item["mean_C_mcse"] == 0.
        else:
            assert np.isnan(item["mean_C"])
