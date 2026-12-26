"""Regression tests for bounded losses, selection, model validation and benchmark accounting."""

import math

import numpy as np
import pytest
from scipy.stats import norm

import cvtrace as cv
from benchmarks import datasets, reproduce_paired_power, reproduce_tables, simulation
from cvtrace import baselines
from cvtrace.models.glm import margin_loss
from cvtrace.models.selection import truncation_limits

OFFSET = float(2**52 + 32)


def _result(losses, folds=2, bounds=None):
    n = len(losses)
    return cv.CVTraceResult(losses, folds, cv.within_fold_variance(losses, folds), 0.,
                            np.zeros(n), np.zeros(n), loss_bounds=bounds)


def test_underflowed_bernstein_variance():
    b, B = 10_000, 1e-200
    z = np.r_[np.ones(10_040), np.zeros(9_960)]
    result = _result(z * B, bounds=(0., B))
    assert result.D == 0.
    report = result.interval_report()
    assert report.branch == "zero_bridge"
    assert report.lower <= B / 2 <= report.upper
    # The certificate itself must agree with the one computed in unit coordinates.
    reference = cv.ZeroBridge((0., 1.)).interval(z, cv.within_fold_variance(z, 2), 2, b)
    np.testing.assert_allclose(np.array(report.interval) / B, reference, rtol=1e-14)
    # This sample is above the rarity threshold even though the raw trace is unusable.
    assert not cv.ZeroBridge((0., B)).applies(result.losses, 0., len(z), K=2)


def test_scalar_underflow_uses_conservative_variance():
    B = 1e-200
    tiny = cv.ZeroBridge((0., B))
    plain = cv.ZeroBridge((0., 1.))
    limits = tiny.interval(0.502 * B, 0., 2, 10_000)
    assert np.array(limits) / B == pytest.approx(plain.interval(0.502, 0.25, 2, 10_000))
    assert limits[0] <= B / 2 <= limits[1]


def test_underflow_preserves_fold_assignment_and_paired_inversion():
    B = 1e-200
    z = np.tile([0., 1.], 500)
    folds = cv.fold_indices(len(z), 2, 12)
    z[folds[0]] = 0.
    z[folds[1]] = 1.
    z[folds[0, :3]] = 1.
    result = _result(z * B, folds, (0., B))
    expected = cv.ZeroBridge((0., 1.)).interval(z[folds].ravel(), 0., 2, 500)
    assert np.array(result.interval()) / B == pytest.approx(expected)
    for null in (0.5 * B, 0.75 * B):
        pair = _paired(z * B, null, (0., B), folds=folds)
        assert pair.branch == "zero_bridge"
        assert pair.interval == result.interval()
        assert (pair.p_value < 1 - 0.95) == (null == 0.75 * B)


def test_shifted_mean_and_dominated_candidate():
    a = OFFSET
    worse = _result([a, a + 1, a + 1, a + 2])
    better = _result([a] * 4)
    assert worse.estimate == a + 1
    assert cv.select_winner([worse, better]).winner == 1
    # Distinct means can also round to exactly the same binary64 number.
    close = _result([a, a, a, a + 1])
    assert close.estimate == better.estimate
    chosen = cv.select_winner([close, better])
    assert chosen.winner == 1 and not chosen.exact_tie
    assert chosen.winner_locked_training and not chosen.winner_locked


def test_overflow_safe_mean():
    big = np.finfo(float).max
    result = cv.CVTraceResult([big, big, -big, -big], 2, 0., 0., np.zeros(4))
    assert result.estimate == 0.


def test_pairwise_locks_ignore_absolute_offsets():
    e = OFFSET + np.array([0., 2., 0., 2.])
    chosen = cv.select_winner([_result(e), _result(e + 1)])
    assert chosen.winner_locked and chosen.winner_locked_training
    assert not chosen.exact_tie


def _paired(values, null, bounds, **kwargs):
    first = cv.BlackBox(lambda X, y: lambda Z: Z[:, 0], loss="absolute")
    second = cv.BlackBox(lambda X, y: lambda Z: np.zeros(len(Z)), loss="absolute")
    return cv.paired_cv_test(first, second, values[:, None], np.zeros(len(values)), K=2,
                             m=1, df="normal", null=null, loss_bounds=bounds, **kwargs)


@pytest.mark.parametrize("bounds", [None, (OFFSET - 1, OFFSET + 1)])
@pytest.mark.parametrize("shift", [-1, 0, 1])
@pytest.mark.parametrize("level", [0.95, 0.99])
def test_studentized_inversion_on_coarse_float_grid(bounds, shift, level):
    values = np.tile([OFFSET - 1, OFFSET + 1], 4)
    null = OFFSET + shift
    pair = _paired(values, null, bounds, level=level)
    assert pair.branch == "studentized"
    assert pair.p_value == pytest.approx(2 * norm.sf(abs(shift) * math.sqrt(6)))
    lo, hi = pair.interval
    assert (pair.p_value < 1 - level) == (null < lo or null > hi)
    assert pair.interval == pair.trace.interval(level, df="normal", loss_bounds=bounds)
    assert (lo, hi) == ((OFFSET, OFFSET) if level == 0.95 else (OFFSET - 1, OFFSET + 1))


@pytest.mark.parametrize("null", [np.array([0.]), np.zeros((1, 1)), np.nan, np.inf, -np.inf])
def test_paired_null_must_be_a_finite_scalar(null):
    with pytest.raises(ValueError, match="null"):
        _paired(np.arange(8.), null, None)


@pytest.mark.parametrize("losses,expected", [
    (np.array([0., 1.]), 1.), (np.array([[0., 1.], [0., 0.]]), 0.25),
])
def test_translated_shared_holdout(losses, expected):
    result = _result(np.arange(4.))
    for sample in (losses, OFFSET + losses):
        assert result.evaluation_variance(losses=sample) == expected
        assert simulation._mean_noise(sample) == expected / 4


def test_mean_losses_keeps_one_origin_per_fit_across_chunks(monkeypatch):
    class Column:
        def __init__(self, j):
            self.j = j

        def losses(self, X, y):
            return X[:, self.j]

    monkeypatch.setattr(simulation, "CHUNK", 1)
    X = OFFSET + np.array([[0., 0.], [1., 0.]])
    pool = simulation.Pool(datasets.Dataset("toy", X, np.zeros(2), "regression"),
                           simulation.Cell("toy", "ridge", 2))
    held = simulation.mean_losses([Column(0), Column(1)], pool, np.arange(2))
    assert simulation._mean_noise(held.shared) == 1 / 16
    np.testing.assert_array_equal(held.risks, [OFFSET, OFFSET])


def _adult_cell():
    return next(c for c in reproduce_tables.coverage_cells()
                if c.dataset == "adult" and c.model == "elastic_net" and c.row_norm)


def test_rare_standardized_indicator_row_norm():
    n, d = 1000, 108
    rng = np.random.default_rng(1)
    X = rng.normal(size=(n, d))
    indicator = np.zeros(n)
    indicator[0] = 1.
    X[:, 0] = (indicator - indicator.mean()) / indicator.std()
    data = datasets.Dataset("adult", X, np.tile([-1., 1.], n // 2), "classification")
    cell = _adult_cell()
    model = simulation.make_model(cell, d, rng, data.indicator_columns())
    fit = model.fit(X[1:101], data.y[1:101])
    assert X[0, 0] ** 2 > d
    assert np.linalg.norm(fit.transform(X[:1])) == pytest.approx(np.sqrt(d))


def test_adult_pool_row_norm_when_cached():
    if not datasets.cache_roots() or datasets.status("adult") != "prepared":
        pytest.skip("set DATA_CACHE_DIR to the prepared Adult pool")
    cell = _adult_cell()
    pool = simulation.Pool(datasets.load("adult"), cell)
    X, y, rest, model = reproduce_tables._draw(pool, cell, 0, 1, {})
    fit = model.fit(X, y)
    indicators = pool.data.indicator_columns()
    largest = 0.
    for i in range(0, len(rest), simulation.CHUNK):
        rows = pool.rows(rest[i:i + simulation.CHUNK])
        largest = max(largest, np.max((rows[:, indicators] ** 2).sum(axis=1)))
        np.testing.assert_allclose(np.linalg.norm(fit.transform(rows), axis=1), np.sqrt(pool.d))
    assert largest > pool.d


@pytest.mark.parametrize("d", [2, 4])
@pytest.mark.parametrize("bad", [np.nan, np.inf, -np.inf])
def test_nonfinite_neighbor_features(d, bad):
    X, y = np.zeros((4, d)), np.tile([0., 1.], 2)
    model = cv.NearestNeighbors(1)
    fit = model.fit(X, y)
    fit.losses(X, y)
    X[0, 0] = bad
    with pytest.raises(ValueError, match="training features"):
        model.fit(X, y)
    with pytest.raises(ValueError, match="query features"):
        fit.losses(X, y)
    with pytest.raises(ValueError, match="features"):
        cv.cv_trace(model, X, y, K=2)


@pytest.mark.parametrize("method,kwargs,calls", [
    (baselines.dietterich_5x2, {}, 10),
    (baselines.five_x_two_cv, {}, 10),
    (baselines.austern_zhou_half_sample, {}, 60),
    (baselines.corrected_resampled_t, {}, 25),
    (baselines.bates_nested_cv, {"K": 5, "repeats": 2}, 30),
    (baselines.fava_brs, {"repeats": 2}, 6),
])
def test_paired_resampling_counts_both_learners(method, kwargs, calls):
    pair = cv.models.LossDifference(cv.Ridge(0.1), cv.Ridge(1.0))
    X = np.random.default_rng(1).normal(size=(20, 2))
    log = []
    evaluate = baselines.make_evaluator(pair, X, X[:, 0], log=log)
    item = method(evaluate, 20, **kwargs)
    assert len(log) == calls
    assert item.n_fits == 2 * calls
    if method == baselines.corrected_resampled_t:
        result = cv.cv_trace(pair, X, X[:, 0])
        intervals = reproduce_paired_power.paired_intervals(result, evaluate, 0)
        assert intervals["corrected_resampled_t_25"][-2:] == (10, 50)


def test_zero_margin_is_an_error_for_both_classes():
    X, y = np.zeros((8, 2)), np.tile([-1., 1.], 4)
    fit = cv.Logistic(loss="zero_one").fit(X, y)
    np.testing.assert_array_equal(fit.losses(X, y), np.ones(8))
    assert "margin <= 0" in margin_loss.__doc__


def test_kernel_symmetry_uses_diagonal_scale():
    X, y = np.eye(2), np.ones(2)
    gram = np.array([[1e4, 1e-8], [0., 1e4]])
    fit = cv.KernelRidge(lambda a, b: gram).fit(X, y)
    np.testing.assert_allclose(fit.inverse, np.linalg.inv((gram + gram.T) / 2 + X), atol=1e-25)
    gram[0, 1] = 1.
    with pytest.raises(ValueError, match="symmetric"):
        cv.KernelRidge(lambda a, b: gram).fit(X, y)


def test_ill_conditioned_regularized_kernel():
    with pytest.raises(ValueError, match="ill-conditioned"):
        cv.KernelRidge(lambda a, b: np.diag([1., 0.]), lam=1e-15).fit(np.eye(2), np.ones(2))


def test_rare_winner_warns_about_selection():
    errors = np.zeros(100)
    errors[0] = 1.
    winner = _result(errors, bounds=(0., 1.))
    assert winner.interval_report().branch == "zero_bridge"
    grid = cv.select_winner([winner, _result(np.ones(100))])
    with pytest.warns(UserWarning, match="ZeroBridge"):
        grid.interval(kind="simultaneous")


def test_deletion_slope_uses_same_fold_correction_as_loss_gap():
    winner = np.tile([0., 2.], 2)
    losses = np.stack([winner, winner + 1])
    sums = np.stack([np.zeros(4), winner])
    report = truncation_limits(losses, sums, cv.fold_indices(4, 2), 0, 2.)
    # g=1, covariance=4/(4-2)=2 and variance=2.
    assert report.limits == pytest.approx((np.sqrt(2.), np.inf))


def test_small_fold_default_and_exact_refit_metadata():
    X = np.random.default_rng(42).normal(size=(8, 2))
    model = cv.ElasticNet(0.2, 0.5)
    y = X[:, 0]
    for result in (cv.cv_trace(model, X, y, K=2, method="refit"),
                   cv.cv_trace(model, X, y, K=2, method="subsample"),
                   cv.models.subsample_trace(model, X, y, cv.fold_indices(8, 2))):
        assert result.method == "refit" and result.info["m"] == 4
        assert result.n_extra_fits == 8
        assert not {"certificate", "support_lock_rate", "deletion_policy"} & result.info.keys()
    with pytest.raises(ValueError, match="fold size"):
        cv.cv_trace(model, X, y, K=2, method="subsample", m=5)
