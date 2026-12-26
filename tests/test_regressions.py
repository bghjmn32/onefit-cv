"""Regression tests for inference, selection and model contracts."""

import inspect
import json
import math
import tracemalloc
import warnings
from pathlib import Path

import numpy as np
import pytest
from scipy.stats import norm
from scipy.stats import t as student_t
from sklearn.ensemble import RandomForestClassifier, RandomForestRegressor

import cvtrace as cv
from cvtrace import baselines as B
from cvtrace import models as M
from cvtrace.bridge import bernstein_half_width, bridge_threshold
from cvtrace.models.selection import joint_quantiles, simultaneous_quantile, truncated_quantiles


@pytest.fixture
def rng():
    return np.random.default_rng(31337)


def _result(losses, C=0.0, K=5, **kwargs):
    losses = np.asarray(losses, dtype=float)
    folds = cv.fold_indices(len(losses), K)
    D = cv.within_fold_variance(losses, folds)
    return cv.CVTraceResult(losses, folds, D, C, np.full(len(losses), C), **kwargs)


def _constant(value):
    return M.BlackBox(lambda A, b: lambda Z: np.full(len(Z), value))


def _refit_delta(model, X, y, Z, u):
    full = model.fit(X, y).losses(Z, u)
    return np.stack([
        full - model.fit(np.delete(X, j, 0), np.delete(y, j), nominal_size=len(y)).losses(Z, u)
        for j in range(len(y))
    ], axis=1)


# ---------------------------------------------------------------------------- truncation
def test_unclipped_variance_reports_negative_values(rng):
    result = _result(rng.normal(size=100), C=-50.0)
    assert result.variance(clip=False) == result.raw_variance == result.D - 50.0 < 0
    assert result.standard_error(clip=False) == 0.0
    with pytest.warns(RuntimeWarning, match="width zero"):
        lo, hi = result.interval(clip=False)
    assert lo == hi == result.estimate
    assert result.summary()["raw_variance"] == result.raw_variance


def test_overlap_rule(rng):
    losses = rng.normal(size=100)
    D = _result(losses).D
    top = (1 + cv.mu_bound(5, 20)) * D
    assert cv.overlap_floor(D, 100) == pytest.approx(D / 10)
    for C, value, side in (
        (-5 * D, D / 10, "lower"), (-0.5 * D, D / 2, None), (0.4 * D, 1.4 * D, None),
        (9 * D, top, "upper"),
    ):
        result = _result(losses, C)
        assert result.variance() == result.variance("overlap") == pytest.approx(value)
        assert result.truncation() == side
        assert result.interval_report().truncated == side
    assert _result(losses, -5 * D).variance("proved") == 0
    assert _result(losses, -5 * D).variance(lower=0.75) == pytest.approx(0.75 * D)
    with pytest.raises(ValueError, match="clip"):
        _result(losses).variance("other")


def test_every_truncation_rule_is_ordered(rng):
    for C in np.linspace(-3, 5, 17):
        result = _result(rng.normal(size=60), C)
        assert 0 <= result.variance("proved") <= result.variance() <= 2.8 * result.D


def test_links_are_not_capped():
    lo, hi = cv.studentized_interval(0.01, 0.2, 2.0, "log")
    assert lo == pytest.approx(0.01 * math.exp(-40)) and hi == pytest.approx(0.01 * math.exp(40))
    for bad in (0.0, 1.0):
        with pytest.raises(ValueError, match="logit"):
            cv.studentized_interval(bad, 0.1, 2.0, "logit")
    with pytest.raises(ValueError, match="log"):
        cv.studentized_interval(0.0, 0.1, 2.0, "log")


def test_degenerate_inputs(rng):
    assert math.isnan(cv.instability_ratio(0.0, 0.0))
    assert cv.instability_ratio(2.0, -1.0) == 0.5
    X, y = rng.normal(size=(20, 2)), rng.normal(size=20)
    for folds in (np.arange(20.0).reshape(5, 4), np.arange(20).reshape(1, 20),
                  np.arange(20).reshape(20, 1)):
        with pytest.raises(ValueError):
            cv.cv_trace(M.Ridge(), X, y, folds=folds)
    with pytest.raises(ValueError, match="NaN"):
        cv.cv_trace(_constant(np.nan), X, y)
    table = np.zeros((20, 20))
    table[0, 10] = np.inf
    with pytest.raises(ValueError, match="NaN"):
        cv.CVTraceResult.from_table(y, table, 5)


def test_untruncated_degrees_of_freedom(rng):
    losses, q = rng.exponential(size=50), 3 * rng.normal(size=50)
    raw = cv.satterthwaite_df(losses, q, 5, truncate=False)
    assert cv.satterthwaite_df(losses, q, 5) == max(raw, 4)


def test_sorted_response_with_contiguous_folds_warns(rng):
    X, y = rng.normal(size=(40, 3)), np.sort(rng.normal(size=40))
    with pytest.warns(UserWarning, match="sorted"):
        cv.cv_trace(M.Ridge(), X, y)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        cv.cv_trace(M.Ridge(), X, y, seed=0)


# ---------------------------------------------------------------------------- rare losses
def test_zero_errors_never_give_a_zero_width_interval():
    result = _result(np.zeros(100), loss_bounds=(0.0, 1.0))
    report = result.interval_report()
    bridge = cv.ZeroBridge((0.0, 1.0))
    assert report.branch == "zero_bridge" and report.lower == 0.0
    assert report.upper == pytest.approx(math.log(4 / bridge.error(100)) / 20)
    assert 0 < report.upper < 0.5
    unknown = _result(np.zeros(100)).interval_report()
    assert unknown.interval == (-math.inf, math.inf) and unknown.branch == "undetermined"


def test_all_errors_is_the_mirror_image():
    low = _result(np.zeros(100), loss_bounds=(0.0, 1.0)).interval()
    high = _result(np.ones(100), loss_bounds=(0.0, 1.0)).interval()
    assert high == pytest.approx((1 - low[1], 1 - low[0]))


def test_rare_branch_threshold():
    n = 200
    assert bridge_threshold(n) == pytest.approx(math.log(math.log(math.e**math.e + n)) ** 2)
    branch = {}
    for errors in (1, 2, 3, 6, 40):
        losses = np.zeros(n)
        losses[np.arange(errors) * 5] = 1
        result = _result(losses, loss_bounds=(0.0, 1.0))
        report = result.interval_report()
        branch[errors] = report.branch
        rare = n * result.D <= bridge_threshold(n)
        assert (report.branch == "zero_bridge") == rare
        assert report.lower <= result.estimate <= report.upper and report.width > 0
    assert branch[1] == "zero_bridge" and branch[40] == "studentized"


def test_zero_one_models_know_their_loss_range(rng):
    X = rng.normal(size=(60, 3))
    y = np.where(X[:, 0] > 0, 1.0, -1.0)
    assert cv.cv_trace(M.NearestNeighbors(1, "zero_one"), X, y).loss_bounds == (0.0, 1.0)
    assert cv.cv_trace(M.BlackBox(lambda A, b: lambda Z: np.sign(Z[:, 0]), "zero_one"),
                       X, y).interval_report().branch == "zero_bridge"
    assert cv.cv_trace(M.Logistic(), X, y).loss_bounds is None
    assert M.TrajectoryNet(task="regression", loss="zero_one").loss_bounds is None
    with pytest.raises(ValueError, match="outside"):
        _result(np.arange(20.0), loss_bounds=(0.0, 1.0))
    with pytest.raises(ValueError, match="lo < hi"):
        cv.ZeroBridge((1.0, 0.0))


def test_bernstein_half_width_formula():
    ell = math.log(4 * 5 / 0.01)
    expected = math.sqrt(2 * 0.03 * ell / 20) + 7 * 2.0 * ell / (3 * 19)
    assert bernstein_half_width(0.03, 5, 20, 2.0, 0.01) == pytest.approx(expected)


@pytest.mark.parametrize("p", [0.002, 0.02, 0.2])
@pytest.mark.parametrize("m", [None, 300])
def test_certificate_coverage_by_simulation(rng, p, m):
    """The certificate holds at every rate, with or without a finite evaluation set."""
    K, b, reps = 5, 20, 3000
    bridge = cv.ZeroBridge((0.0, 1.0), level=0.8)
    misses = 0
    for _ in range(reps):
        e = (rng.random((K, b)) < p).astype(float)
        target = p if m is None else rng.binomial(m, p) / m
        lo, hi = bridge.interval(e.mean(), e.var(axis=1, ddof=1).mean(), K, b, m)
        misses += not lo <= target <= hi
    budget = bridge.error(K * b)
    assert misses / reps <= budget + 3 * math.sqrt(budget / reps)


# ---------------------------------------------------------------------------- targets
def test_finite_holdout_adds_noise_to_the_within_part_only(rng):
    result = _result(rng.normal(size=100), C=0.7)
    for m in (50, 1000):
        assert result.holdout_variance(m) == pytest.approx(result.variance() + result.D * 100 / m)
        lo, hi = result.interval(df="normal", finite_holdout=m)
        V = result.variance() + result.D * 100 / m
        assert (hi - lo) / 2 == pytest.approx(norm.ppf(0.975) * math.sqrt(V / 100))
    big = result.interval(finite_holdout=10**12)
    assert big == pytest.approx(result.interval(), rel=1e-6)
    with pytest.raises(ValueError):
        result.interval(finite_holdout=0)


def test_finite_holdout_variance_by_simulation(rng):
    """n Var(CV mean - mean loss over m cases) = D + D n/m for a fixed predictor."""
    n, m, reps = 50, 80, 20_000
    gap = rng.exponential(size=(reps, n)).mean(1) - rng.exponential(size=(reps, m)).mean(1)
    assert n * gap.var() == pytest.approx(1 + n / m, rel=0.05)


def test_expected_risk_shrinks_for_samples_without_replacement(rng):
    N, n, reps = 200, 50, 20_000
    values = rng.exponential(size=N)
    draws = np.array([values[rng.permutation(N)[:n]].mean() for _ in range(reps)])
    result = _result(values[:n])
    full = cv.CVTraceResult(result.losses, result.folds, result.D, 0.0, result.q, np.zeros(n))
    ratio = full.expected_risk_variance(population=N) / full.expected_risk_variance()
    assert ratio == pytest.approx(1 - n / N)
    assert n * draws.var() == pytest.approx(ratio * values.var(ddof=1), rel=0.05)


# ---------------------------------------------------------------------------- elastic net
def test_certificate_looks_at_inactive_features_when_nothing_is_active():
    """All coefficients are zero, yet deleting either point activates the feature."""
    X, y = np.ones((2, 1)), np.array([1.0, -1.0])
    fit = M.ElasticNet(0.4, 0.5).fit(X, y)
    assert fit.active.size == 0 and not fit.support_locked().any()
    assert np.array_equal(fit.hat, [0.0, 0.0])
    refit = M.ElasticNet(0.4, 0.5).fit(X[:1], y[:1], nominal_size=2)
    assert refit.active.size == 1


@pytest.mark.parametrize("ratio", [0.3, 1.0])
def test_strict_policy_reports_the_certified_share(rng, ratio):
    X = rng.normal(size=(50, 30))
    y = X[:, 0] + rng.normal(size=50)
    strict = cv.cv_trace(M.ElasticNet(0.15, ratio), X, y)
    assert inspect.signature(M.ElasticNet).parameters["deletion_policy"].default == "strict"
    assert strict.n_extra_fits == 0 and strict.info["deletion_policy"] == "strict"
    assert 0 < strict.info["support_lock_rate"] < 1
    assert strict.info["n_uncertified"] == round(200 * (1 - strict.info["support_lock_rate"]))
    hybrid = cv.cv_trace(M.ElasticNet(0.15, ratio, deletion_policy="hybrid", tol=1e-12), X, y)
    truth = cv.cv_trace(M.ElasticNet(0.15, ratio, tol=1e-12), X, y, method="refit")
    assert hybrid.C == pytest.approx(truth.C, abs=1e-6)
    assert np.allclose(hybrid.column_sums, truth.column_sums, atol=1e-5)
    assert truth.n_extra_fits == 5 * 4 * 10 and truth.method == "refit"


def test_leverage_option_does_not_change_the_certificate(rng):
    X = rng.normal(size=(40, 20))
    y = X[:, 0] + rng.normal(size=40)
    fits = [M.Lasso(0.15, leverage=flag).fit(X, y) for flag in (True, False)]
    assert np.array_equal(fits[0].support_locked(), fits[1].support_locked())


def test_singular_deletion_is_an_explicit_error():
    """A point that alone carries an active lasso feature has leverage one."""
    X = np.eye(6)[:, :2]
    y = np.array([3.0, 2.0, 0.1, 0.2, -0.1, 0.0])
    fit = M.Lasso(0.01).fit(X, y)
    assert fit.singular[:2].all() and not fit.support_locked()[:2].any()
    with pytest.raises(RuntimeError, match="hybrid"):
        fit.delta(X, y, np.arange(6))
    repaired = M.Lasso(0.01, deletion_policy="hybrid").fit(X, y)
    exact = _refit_delta(M.Lasso(0.01, tol=1e-12), X, y, X, y)
    assert np.allclose(repaired.delta(X, y, np.arange(6)), exact, atol=1e-8)
    with pytest.raises(ValueError, match="refit_leverage"):
        M.Lasso(0.01, refit_leverage=0.5)
    with pytest.raises(ValueError, match="deletion_policy"):
        M.Lasso(0.01, deletion_policy="none")


# ---------------------------------------------------------------------------- ensembles
def test_missing_out_of_bag_members_are_not_silent(rng):
    X = rng.normal(size=(40, 3))
    y = X[:, 0] + rng.normal(size=40)
    small = RandomForestRegressor(3, random_state=0)
    with pytest.raises(RuntimeError, match="all 3 ensemble members"):
        cv.cv_trace(small, X, y)
    result = cv.cv_trace(M.BaggedEnsemble(small, oob_missing="mean"), X, y)
    assert result.info["oob_missing_count"] > 0 and result.info["min_oob_members"] == 0
    assert result.n_extra_fits == 0
    fit = M.BaggedEnsemble(small, oob_missing="mean").fit(X, y)
    j = fit.oob_missing[0]
    Z, u = rng.normal(size=(5, 3)), rng.normal(size=5)
    fallback = np.delete(y, j).mean()
    expected = fit.losses(Z, u) - (fallback - u) ** 2
    assert np.allclose(fit.delta(Z, u, np.array([j]))[:, 0], expected)
    assert np.abs(expected).min() > 0
    # refitting needs no out-of-bag members at all
    assert cv.cv_trace(small, X, y, method="subsample", m=1, seed=0).n_extra_fits == 20


@pytest.mark.parametrize("label", [-1.0, 1.0])
def test_classifier_trained_on_one_class(rng, label):
    X = rng.normal(size=(20, 2))
    fit = M.BaggedEnsemble(RandomForestClassifier(30, random_state=0)).fit(X, np.full(20, label))
    assert np.allclose(fit.losses(X, np.full(20, label)), 0.0)
    assert np.allclose(fit.losses(X, np.full(20, -label)), 1.0)


def test_regression_ensemble_with_zero_one_loss_accepts_both_codings(rng):
    X = rng.normal(size=(60, 3))
    y = np.where(X[:, 0] + rng.normal(size=60) > 0, 1.0, 0.0)
    model = M.BaggedEnsemble(RandomForestRegressor(60, random_state=0), "zero_one")
    a, b = cv.cv_trace(model, X, y), cv.cv_trace(model, X, 2 * y - 1)
    assert np.array_equal(a.losses, b.losses) and a.C == b.C and 0 < a.estimate < 0.5


# ---------------------------------------------------------------------------- neighbours
@pytest.mark.parametrize("labels", [(0, 1), (-1, 1), (3, 7), (0, 1, 2), ("a", "b", "c")])
@pytest.mark.parametrize("d", [2, 6])
def test_votes_with_arbitrary_labels(rng, labels, d):
    X, Z = rng.normal(size=(30, d)), rng.normal(size=(12, d))
    y, u = rng.choice(labels, 30), rng.choice(labels, 12)
    for k in (1, 3, 4):
        model = M.NearestNeighbors(k, "zero_one")
        fit = model.fit(X, y)
        expected = np.empty(12)
        for i, z in enumerate(Z):
            near = y[np.argsort(((X - z) ** 2).sum(axis=1), kind="stable")[:k]]
            values, counts = np.unique(near, return_counts=True)
            expected[i] = values[counts.argmax()] != u[i]
        assert np.array_equal(fit.losses(Z, u), expected)
        assert np.array_equal(fit.delta(Z, u, np.arange(30)), _refit_delta(model, X, y, Z, u))


@pytest.mark.parametrize("d", [1, 5])
@pytest.mark.parametrize("k", [1, 2, 4])
def test_equal_distances_are_ranked_by_index(rng, d, k):
    X = rng.integers(0, 2, size=(40, d)).astype(float)  # many duplicates
    Z = rng.integers(0, 2, size=(9, d)) + 0.0
    y, u = rng.normal(size=40), rng.normal(size=9)
    model = M.NearestNeighbors(k)
    fit = model.fit(X, y)
    order = np.argsort(((Z[:, None] - X[None]) ** 2).sum(axis=2), axis=1, kind="stable")
    assert np.array_equal(fit._neighbors(Z)[:, :k], order[:, :k])
    assert np.allclose(fit.delta(Z, u, np.arange(40)), _refit_delta(model, X, y, Z, u), atol=1e-13)


def test_neighbours_far_from_the_origin(rng):
    """Expanding the square loses all digits here; the ranking must still be right."""
    X = 1e7 + 1e-3 * rng.normal(size=(30, 5))
    Z = 1e7 + 1e-3 * rng.normal(size=(6, 5))
    exact = np.argsort(((Z[:, None] - X[None]) ** 2).sum(axis=2), axis=1)[:, :3]
    assert np.array_equal(M.NearestNeighbors(3).fit(X, X[:, 0])._neighbors(Z)[:, :3], exact)


def test_neighbour_training_size_limits(rng):
    X, y = rng.normal(size=(3, 2)), np.arange(3.0)
    fit = M.NearestNeighbors(3).fit(X, y)
    assert fit.losses(X, np.ones(3)) == pytest.approx(0.0)
    with pytest.raises(ValueError, match="more than k"):
        fit.delta(X, y, np.arange(3))
    with pytest.raises(ValueError, match="at least k"):
        M.NearestNeighbors(4).fit(X, y)


# ---------------------------------------------------------------------------- ridge
def test_fixed_risk_variance_forms_no_d_by_d_array(rng):
    n, d = 60, 20_531
    X = rng.normal(size=(n, d))
    y = rng.normal(size=n)
    result = cv.cv_trace(M.Ridge(0.5), X, y, keep_fits=True)
    tracemalloc.start()
    value = cv.fixed_risk_variance(X, y, 5, 0.5, fits=result.fits)
    peak = tracemalloc.get_traced_memory()[1]
    tracemalloc.stop()
    assert np.isfinite(value) and peak < 0.05 * 8 * d * d


def test_fixed_risk_variance_same_in_both_forms(rng):
    X, y = rng.normal(size=(40, 50)), rng.normal(size=40)
    values = [
        cv.fixed_risk_variance(X, y, 5, 0.3,
                               fits=cv.cv_trace(M.Ridge(0.3, form), X, y, keep_fits=True).fits)
        for form in ("primal", "dual")
    ]
    assert values[0] == pytest.approx(values[1], rel=1e-9)


def test_fixed_risk_variance_rejects_foreign_fits(rng):
    X, y = rng.normal(size=(40, 6)), rng.normal(size=40)
    result = cv.cv_trace(M.Ridge(0.3), X, y, seed=1, keep_fits=True)
    with pytest.raises(ValueError, match="belong"):
        cv.fixed_risk_variance(X, y, 5, 0.3, fits=result.fits)
    with pytest.raises(ValueError, match="belong"):
        cv.fixed_risk_variance(X, y, result.folds, 0.4, fits=result.fits)
    assert np.isfinite(cv.fixed_risk_variance(X, y, result.folds, 0.3, fits=result.fits))


def test_linearized_copy_of_a_fit(rng):
    X, y = rng.normal(size=(30, 5)), rng.normal(size=30)
    cols = np.arange(30)
    fit = M.Ridge(0.3).fit(X, y)
    expected = M.Ridge(0.3, linearized=True).fit(X, y).delta(X, y, cols)
    before = fit.delta(X, y, cols)
    assert np.allclose(fit.linearize().delta(X, y, cols), expected, atol=1e-13)
    assert np.array_equal(fit.delta(X, y, cols), before)


# ---------------------------------------------------------------------------- one-step network
def test_one_step_row_products_are_real_row_sums(rng):
    K, b, r, d, tau = 4, 5, 3, 11, 1.3
    n, L = K * b, (K - 1) * b
    folds = cv.fold_indices(n, K, 2)
    fold = np.empty(n, dtype=int)
    for t, rows in enumerate(folds):
        fold[rows] = t
    psi, v = rng.normal(size=(n, r)), rng.normal(size=(n, K, r))
    q = np.zeros(n)
    for i in range(n):
        for j in range(n):
            if fold[i] != fold[j]:
                q[i] += tau**2 * d / L**2 * (psi[i] @ v[j, fold[i]]) * (psi[j] @ v[i, fold[j]])
    C, rows = M.one_step_trace(psi, v, tau, d, folds, return_q=True)
    assert np.allclose(rows, q, rtol=1e-12) and np.std(rows) > 0
    assert C == pytest.approx(q.sum() / n) == M.one_step_trace(psi, v, tau, d, folds)
    with pytest.raises(ValueError, match="isotropic"):
        M.one_step_trace(psi, v, tau, d, folds, design="general")


# ---------------------------------------------------------------------------- selection
def _candidates(rows, sums=None):
    folds = cv.fold_indices(len(rows[0]), 5)
    sums = np.zeros_like(rows) if sums is None else sums
    return [
        cv.CVTraceResult(np.array(e, dtype=float), folds, cv.within_fold_variance(e, folds), 0.0,
                         np.zeros(len(e)), np.array(s, dtype=float))
        for e, s in zip(rows, sums, strict=True)
    ]


def test_exact_tie_uses_the_simultaneous_band(rng):
    e = rng.exponential(size=100)
    chosen = cv.select_winner(_candidates([e, e[::-1], e + 5]))
    assert chosen.exact_tie and chosen.limits == (0.0, 0.0)
    assert chosen.interval(kind="truncated") == (-math.inf, math.inf)
    assert chosen.interval() == pytest.approx(chosen.interval(kind="simultaneous"))
    lo, hi = chosen.interval()
    width = 2 * norm.ppf(1 - 0.05 / 6) * chosen.standard_error
    assert hi - lo == pytest.approx(width)
    assert math.isnan(chosen.median_unbiased_estimate())


def test_duplicate_candidates_are_not_ties(rng):
    e = rng.exponential(size=100)
    chosen = cv.select_winner(_candidates([e, e, e + 5]))
    assert not chosen.exact_tie and chosen.limits[0] > 0


def test_slope_respects_cauchy_schwarz(rng):
    """Inconsistent plug-in estimates cannot create a nearer truncation point."""
    e = rng.normal(size=100) + 3
    winner, other = _candidates([e, 1.02 * e])
    q = np.full(100, -0.95 * winner.D)  # a small variance next to an unchanged covariance
    winner = cv.CVTraceResult(e, winner.folds, winner.D, q[0], q, winner.column_sums)
    chosen = cv.select_winner([winner, other])
    assert chosen.winner == 0 and chosen.capped == (1,)
    gap = other.losses - e
    spread = math.sqrt(cv.within_fold_variance(gap, winner.folds) / 100)
    assert chosen.limits == (pytest.approx(gap.mean() / spread), math.inf)


@pytest.mark.parametrize("distance", [0.0, 1e-300, 1e-12, 1e-7, 1e-4, 0.01, 0.3])
def test_near_ties_have_bounded_joint_width(distance):
    band = norm.ppf(1 - 0.005 / 10)
    for pair in ((distance, math.inf), (math.inf, distance), (distance, distance)):
        lo, hi = joint_quantiles(*pair, 5)
        assert -band <= lo <= 0 <= hi <= band and hi - lo > 1
        a, b = truncated_quantiles(*pair)
        assert a < b and not math.isnan(a + 0 * b if math.isfinite(a) else 0)
    assert joint_quantiles(0.0, 1.0, 5) == pytest.approx(
        (-simultaneous_quantile(5), simultaneous_quantile(5))
    )


def test_selected_interval_coverage_with_near_ties(rng):
    """Joint interval of the winner of three correlated candidates with equal means."""
    reps, n, miss, naive = 1500, 100, 0, 0
    for _ in range(reps):
        common = rng.normal(size=n)
        rows = 0.6 * common + 0.8 * rng.normal(size=(3, n))
        chosen = cv.select_winner(_candidates(rows))
        lo, hi = chosen.interval()
        miss += not lo <= 0 <= hi
        lo, hi = chosen.interval(kind="naive")
        naive += not lo <= 0 <= hi
    assert miss / reps < 0.05 + 3 * math.sqrt(0.05 * 0.95 / reps)
    assert naive / reps > miss / reps


def test_locked_winner_removes_the_point_everywhere(rng):
    """One scored point decides the winner although no training deletion matters."""
    base = rng.normal(size=100)
    other = base + 0.01
    other[0] = base[0] - 0.9
    chosen = cv.select_winner(_candidates([base, other]))
    gap = (base - other).mean()
    assert (chosen.winner == 0) == (gap < 0)
    other[0] = base[0] - 1.5
    chosen = cv.select_winner(_candidates([base, other]))
    assert chosen.winner == 1 and chosen.winner_locked_training and not chosen.winner_locked


# ---------------------------------------------------------------------------- paired test
def test_identical_learners_are_no_evidence(rng):
    X, y = rng.normal(size=(50, 3)), rng.normal(size=50)
    same = cv.paired_cv_test(M.Ridge(), M.Ridge(), X, y)
    assert same.p_value == 1.0 and same.interval == (-math.inf, math.inf)
    shifted = cv.paired_cv_test(_constant(0.0), _constant(0.0), X, y, null=0.3, m=1)
    assert shifted.p_value == 1.0  # zero spread is not certainty


@pytest.mark.parametrize("df", ["satterthwaite", "normal", 7])
def test_paired_p_value_matches_the_interval(rng, df):
    X = rng.normal(size=(100, 20))
    y = X[:, 0] + rng.normal(size=100)
    test = cv.paired_cv_test(M.Ridge(0.01), M.Ridge(3.0), X, y, df=df)
    lo, hi = test.interval
    for null in (lo, hi):
        edge = cv.paired_cv_test(M.Ridge(0.01), M.Ridge(3.0), X, y, df=df, null=null)
        assert edge.p_value == pytest.approx(0.05, abs=1e-9)
    assert (test.p_value < 0.05) == (not lo <= 0 <= hi)
    with pytest.raises(ValueError, match="themselves"):
        cv.paired_cv_test(M.Ridge(), M.Ridge(2.0), X, y, loss="absolute")


# ---------------------------------------------------------------------------- baselines
def test_nadeau_bengio_inflation_for_five_folds(rng):
    table = rng.exponential(size=(5, 12))
    means = table.mean(axis=1)
    naive = student_t.ppf(0.975, 4) * math.sqrt(means.var(ddof=1) / 5)
    published = B.nadeau_bengio_t(table)
    assert (published.half_width / naive) ** 2 == pytest.approx(2.25)
    light = B.nadeau_bengio_t(table, inflation=1.25)
    assert (light.half_width / naive) ** 2 == pytest.approx(1.25)
    assert published.name == "nadeau_bengio_t" and light.name != "nadeau_bengio_t"
    assert published.target == "expected_risk"


def test_within_and_pooled_variances(rng):
    e = rng.exponential(size=(5, 12))
    z = norm.ppf(0.975)
    within = z * math.sqrt(e.var(axis=1, ddof=1).mean() / 60)
    assert B.austern_zhou_within(e).half_width == B.bayle_within(e).half_width
    assert B.bayle_within(e).half_width == pytest.approx(within)
    assert B.bayle_all_pairs(e).half_width == pytest.approx(z * e.std() / math.sqrt(60))
    assert B.naive_point_z(e).half_width == pytest.approx(z * e.std(ddof=1) / math.sqrt(60))


def test_half_sample_variance_is_calibrated_for_fixed_predictors(rng):
    """With losses that ignore the training set the squared width estimates z^2 s^2 / n."""
    ratio = []
    for seed in range(300):
        e = rng.normal(size=40)
        out = B.austern_zhou_half_sample(lambda train, test, e=e: e[test], 40, 5, seed)
        ratio.append((out.half_width / norm.ppf(0.975)) ** 2 * 40)
    assert np.mean(ratio) == pytest.approx(1.0, rel=0.08)
    assert out.n_fits == 5 * (2 + 20) and out.target == "expected_risk"


def test_five_by_two_targets_and_centres():
    values = np.random.default_rng(0).normal(size=40)
    first = B.dietterich_5x2(lambda a, b: values[b], 40, rng=3)
    mean = B.five_x_two_cv(lambda a, b: values[b], 40, rng=3)
    assert first.half_width == pytest.approx(mean.half_width)
    assert mean.center == pytest.approx(values.mean()) and first.center != mean.center
    assert first.target == mean.target == "half_sample_risk"
    assert B.nested_cv is B.bates_nested_cv


def test_holdout_noise_on_baselines(rng):
    item = B.bayle_within(rng.exponential(size=(5, 12)))
    wide = item.with_noise(0.04)
    assert wide.half_width**2 == pytest.approx(item.half_width**2 + norm.ppf(0.975) ** 2 * 0.04)
    assert wide.center == item.center


# ---------------------------------------------------------------------------- preprocessing
def test_standardisation_uses_the_training_fold_only(rng):
    X = rng.normal(size=(40, 4)) * [1, 10, 100, 0] + [0, 5, -3, 2]
    y = X[:, 1] / 10 + rng.normal(size=40)
    model = M.Standardized(M.Ridge(0.2))
    result = cv.cv_trace(model, X, y, keep_fits=True)
    for fit, rows in zip(result.fits, result.folds, strict=True):
        A = np.delete(X, rows, axis=0)
        assert np.allclose(fit.center[:3], A[:, :3].mean(axis=0))
        assert np.allclose(fit.scale[:3], A[:, :3].std(axis=0))
        assert fit.center[3] == 0 and fit.scale[3] == 1  # constant column passes unchanged
    outlier = X.copy()
    outlier[result.folds[0], 1] += 1e6  # held-out rows of fold 0 do not reach its own fit
    again = cv.cv_trace(model, outlier, y, keep_fits=True)
    assert np.array_equal(again.fits[0].center, result.fits[0].center)
    assert not np.array_equal(again.fits[1].center, result.fits[1].center)


def test_standardisation_options(rng):
    X = np.c_[rng.normal(size=(30, 3)), rng.integers(0, 2, 30)]
    y = rng.normal(size=30)
    fit = M.Standardized(M.Ridge(), passthrough=[3], clip=1.0, row_norm=True).fit(X, y)
    Z = fit.transform(X)
    assert np.allclose(np.linalg.norm(Z, axis=1), 2.0)
    plain = M.Standardized(M.Ridge(), passthrough=[3], clip=1.0).fit(X, y).transform(X)
    assert np.array_equal(plain[:, 3], X[:, 3]) and np.abs(plain[:, :3]).max() == 1.0
    wrapped = M.Standardized(M.NearestNeighbors(1, "zero_one"))
    assert wrapped.loss_bounds == (0.0, 1.0) and wrapped.fit_units == 1


def test_affine_changes_of_the_features_do_not_matter(rng):
    X = rng.normal(size=(50, 6))
    y = X[:, 0] + rng.normal(size=50)
    model = M.Standardized(M.Ridge(0.3))
    a = cv.cv_trace(model, X, y)
    b = cv.cv_trace(model, X * [1, 2, 3, 4, 5, 6] - 7, y)
    assert a.C == pytest.approx(b.C, rel=1e-9) and np.allclose(a.losses, b.losses)
    kept = cv.cv_trace(model, X, y, keep_fits=True)
    assert np.isfinite(cv.fixed_risk_variance(X, y, 5, 0.3, fits=kept.fits))


# ---------------------------------------------------------------------------- packaging
def test_public_names_exist():
    for module in (cv, M, B):
        for name in module.__all__:
            assert hasattr(module, name), name


def test_summary_is_serialisable(rng):
    summary = _result(rng.normal(size=60), n_base_fits=5).summary()
    assert json.loads(json.dumps(summary))["n_base_fits"] == 5
    assert {"raw_variance", "variance", "truncated", "branch", "n_extra_fits"} <= set(summary)
    assert Path(cv.__file__).name == "__init__.py"
