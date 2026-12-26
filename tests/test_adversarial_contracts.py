"""Counterexamples to exactness, targets and loss scales, and checks of the public boundaries."""

import inspect
import math
import re
import warnings
from itertools import product

import numpy as np
import pytest
from scipy.stats import norm
from sklearn.ensemble import BaggingClassifier, RandomForestClassifier, RandomForestRegressor
from sklearn.linear_model import LinearRegression, LogisticRegression
from sklearn.neural_network import MLPClassifier
from sklearn.svm import LinearSVC
from sklearn.tree import DecisionTreeClassifier

import cvtrace as cv
from cvtrace import baselines as B
from cvtrace import models as M
from cvtrace.bridge import bridge_threshold
from cvtrace.models.base import class_loss
from cvtrace.models.selection import joint_quantiles, simultaneous_quantile, truncated_quantiles


@pytest.fixture
def rng():
    return np.random.default_rng(20210)


def _refit_delta(model, X, y, Z, u):
    full = model.fit(X, y).losses(Z, u)
    return np.stack([
        full - model.fit(np.delete(X, j, 0), np.delete(y, j), nominal_size=len(y)).losses(Z, u)
        for j in range(len(y))
    ], axis=1)


# ---------------------------------------------------------------- support-lock certificate
def test_tiny_penalty_cannot_certify_a_clear_kkt_violation():
    X = np.array([[1e-5], [-1e-5]])
    y = np.array([1e-5, 1e-5])
    model = cv.ElasticNet(alpha=1e-12, l1_ratio=0.5)
    fit = model.fit(X, y)
    assert fit.active.size == 0
    assert not fit.support_locked().any()


def test_lasso_nonunique_deleted_solution_is_not_certified():
    X = np.array([[1.0, 1.0], [1.0, 1.0], [0.0, 1.0]])
    y = np.array([2.0, 2.0, 2.0])
    fit = cv.Lasso(alpha=0.5).fit(X, y)
    assert not fit.support_locked()[2]


@pytest.mark.parametrize("scale", [1e-6, 1e-3, 1.0, 1e3, 1e6])
@pytest.mark.parametrize("ratio", [0.4, 1.0])
def test_certificate_does_not_depend_on_the_units(rng, scale, ratio):
    """Scaling X and y by s and the penalty by s^2 leaves the coefficients unchanged."""
    X = rng.normal(size=(40, 15))
    y = 2 * X[:, 0] - X[:, 1] + rng.normal(size=40)
    base = M.ElasticNet(0.2, ratio, tol=1e-12).fit(X, y).support_locked()
    moved = M.ElasticNet(0.2 * scale**2, ratio, tol=1e-12, kkt_tol=1e-5 * max(scale**2, 1)).fit(
        X * scale, y * scale
    )
    assert 0 < base.sum() < 40
    assert np.allclose(moved.coef, M.ElasticNet(0.2, ratio, tol=1e-12).fit(X, y).coef)
    assert np.array_equal(moved.support_locked(), base)


@pytest.mark.parametrize("seed", [1, 3, 4, 5])
def test_certified_deletions_equal_a_cold_refit(seed):
    """Includes duplicated and nearly duplicated columns, where the lasso is close to degenerate."""
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(30, 8))
    X = np.c_[X, X[:, 2], X[:, 3] + 0.05 * rng.normal(size=30), rng.integers(0, 2, (30, 2))]
    y, Z, u = X[:, 0] - X[:, 1] + rng.normal(size=30), rng.normal(size=(7, 12)), np.zeros(7)
    model = M.Lasso(0.15, tol=1e-12, kkt_tol=1e-4)
    fit = model.fit(X, y)
    cols = np.flatnonzero(fit.exact)
    assert cols.size
    assert np.allclose(fit.delta(Z, u, cols), _refit_delta(model, X, y, Z, u)[:, cols], atol=1e-6)


def test_coefficient_that_lands_on_zero_is_not_certified():
    """Deleting the last point moves the only active coefficient exactly to zero."""
    X = np.ones((3, 1))
    y = np.array([1.0, 1.0, 4.0])
    # L = 3, l1 bound 2; full: w = (6 - 2)/3; without the last point: (2 - 2)/2 = 0
    fit = M.Lasso(2 / 3).fit(X, y)
    assert fit.coef[0] == pytest.approx(4 / 3)
    assert not fit.support_locked()[2] and fit.support_locked()[:2].all()


@pytest.mark.parametrize("scale", [1e-3, 1.0, 1e3])
def test_rounding_dust_is_not_an_active_coefficient(scale):
    """At the smallest penalty with solution zero the solver may leave a coefficient of 1e-17."""
    rng = np.random.default_rng(513)
    X = rng.integers(-2, 3, (24, 5)) * scale
    y = rng.integers(-3, 4, 24) * scale
    alpha = np.abs(X.T @ y).max() / 24
    dust = 0
    for shift in (0.0, 1e-16, 2e-16, 4e-16, 1e-15):
        model = M.Lasso(alpha * (1 - shift), tol=1e-13, kkt_tol=1e-5 * max(1, scale**2))
        fit = model.fit(X, y)
        assert np.abs(fit.coef).max() < 1e-12
        dust += fit.active.size
        for j in range(24):
            coef = fit.coef.copy()
            coef[fit.active] -= fit.gain[:, j] * fit.loo_residual[j]
            tiny = fit.active.size and np.abs(coef[fit.active]).min() < 1e-12
            assert not (tiny and fit.support_locked()[j])
            if fit.support_locked()[j]:
                refit = model.fit(np.delete(X, j, 0), np.delete(y, j), nominal_size=24)
                assert np.allclose(coef, refit.coef, atol=1e-10)
    if dust == 0:
        pytest.skip("no solver rounding dust on this platform")


def test_synthetic_rounding_dust_cannot_certify_support(monkeypatch):
    # At the penalty boundary the exact solution is zero, even after deleting a zero row.
    X = np.array([[1.0], [1.0], [0.0], [0.0]])
    y = X[:, 0]
    monkeypatch.setattr(M.lasso, "_solve", lambda *args: np.array([1e-17]))
    fit = M.Lasso(0.5).fit(X, y)
    assert fit.coef[0] == 1e-17
    assert not fit.support_locked().any()
    # Also exercise the sign test directly, even when polishing rejects the support first.
    assert not fit._certify()[2:].any()


def test_collinear_active_columns_are_never_certified(rng):
    X = rng.normal(size=(20, 1)) @ np.ones((1, 2))
    y = X[:, 0] + 0.1 * rng.normal(size=20)
    fit = M.Lasso(0.05).fit(X, y)
    assert not fit.support_locked().any()  # a tie on the bound, or both active


def test_no_leverage_is_labelled_as_an_approximation(rng):
    X = rng.normal(size=(50, 10))
    y = X[:, 0] + rng.normal(size=50)
    plain, crude = (cv.cv_trace(M.Lasso(0.2, leverage=flag), X, y) for flag in (True, False))
    assert plain.info["certificate"] == "support_lock" and plain.info["support_lock_rate"] > 0
    assert crude.info["certificate"] == "approx_active_set"
    assert crude.info["support_lock_rate"] == 0 and crude.info["n_uncertified"] == 200
    assert crude.info["approx_active_set_rate"] == plain.info["support_lock_rate"]
    assert "approx_active_set" in crude.info["deletion"]
    assert "approx_active_set_rate" not in plain.info
    for policy in ("hybrid", "hybrid_leverage"):
        with pytest.raises(ValueError, match="approximation"):
            M.Lasso(0.2, leverage=False, deletion_policy=policy)


# ---------------------------------------------------------------- frozen standardisation
def test_frozen_standardization_expected_risk_requires_correction():
    x = np.tile([-1.0, 1.0], 100)
    X, y = x[:, None], 1 + x
    result = cv.cv_trace(cv.Standardized(cv.Ridge(1.0)), X, y, K=5)
    with pytest.raises(ValueError, match="standard"):
        result.expected_risk_variance()
    assert np.isfinite(result.interval()).all()  # the other target is not affected


def test_expected_risk_with_recomputed_standardisation_has_the_right_limit(rng):
    """n Var(CV) -> 4 for x = +-1, y = 1 + x; the frozen formula tends to 1/4."""
    model, n = cv.Standardized(cv.Ridge(1.0)), 200

    def draw():
        x = rng.choice([-1.0, 1.0], n)
        return x[:, None], 1 + x

    simulated = n * np.var([cv.cv_trace(model, *draw()).estimate for _ in range(1500)])
    assert simulated == pytest.approx(4, rel=0.15)
    refit = np.mean([
        cv.cv_trace(model, *draw(), method="refit").expected_risk_variance() for _ in range(6)
    ])
    assert refit == pytest.approx(4, rel=0.2)
    X, y = draw()
    kept = cv.cv_trace(model, X, y, keep_fits=True)
    with pytest.warns(UserWarning, match="standardised"):
        cv.fixed_risk_variance(X, y, 5, 1.0, fits=kept.fits)


def test_frozen_flag_reaches_paired_results(rng):
    X, y = rng.normal(size=(40, 3)), rng.normal(size=40)
    pair = M.LossDifference(M.Ridge(), M.Standardized(M.Ridge()))
    assert cv.cv_trace(pair, X, y).frozen_preprocessing
    assert not cv.cv_trace(pair, X, y, method="refit").frozen_preprocessing
    assert not cv.cv_trace(M.LossDifference(M.Ridge(), M.Ridge(1.0)), X, y).frozen_preprocessing


# ---------------------------------------------------------------- shared evaluation set
def test_shared_holdout_noise_is_not_mean_individual_variance():
    y, a = np.array([-1.0, 1.0]), 0.25
    losses = np.stack([(y - a) ** 2, (y + a) ** 2])
    assert losses.var(axis=1).mean() > 0
    assert losses.mean(axis=0).var() == 0


def test_holdout_losses_replace_the_upper_bound():
    X = np.ones((8, 1))
    y = np.array([1.0, 1.0, 1.0, -1.0, -1.0, -1.0, -1.0, 1.0])
    result = cv.cv_trace(cv.Ridge(1.0), X, y, K=2, keep_fits=True)
    assert result.D == pytest.approx(0.25)
    new = np.tile([-1.0, 1.0], 5)
    E = np.stack([fit.losses(np.ones((10, 1)), new) for fit in result.fits])
    assert result.evaluation_variance(10) == pytest.approx(0.25 * 8 / 10)
    assert result.evaluation_variance(losses=E) == pytest.approx(0, abs=1e-30)
    bound = result.interval_report(finite_holdout=10)
    direct = result.interval_report(holdout_losses=E)
    assert direct.interval == pytest.approx(result.interval()) and direct.width < bound.width
    assert (bound.evaluation_source, direct.evaluation_source) == ("upper_bound", "holdout_losses")


def test_direct_evaluation_noise_formula_and_bound(rng):
    X, y = rng.normal(size=(60, 30)), rng.normal(size=60)
    result = cv.cv_trace(M.Ridge(0.1), X, y, keep_fits=True)
    Z, u = rng.normal(size=(500, 30)), rng.normal(size=500)
    E = np.stack([fit.losses(Z, u) for fit in result.fits])
    direct = result.evaluation_variance(500, E)
    assert direct == pytest.approx(E.mean(axis=0).var(ddof=1) * 60 / 500)
    assert direct == pytest.approx(result.evaluation_variance(losses=E.mean(axis=0)))
    assert direct < E.var(axis=1, ddof=1).mean() * 60 / 500  # Jensen, term by term in the sample
    assert result.holdout_variance(losses=E) == pytest.approx(result.variance() + direct)
    assert result.standard_error(holdout_losses=E) == pytest.approx(
        math.sqrt((result.variance() + direct) / 60))
    for bad in (E[:3], E[:, :1], E[None]):
        with pytest.raises(ValueError, match="holdout_losses"):
            result.interval(holdout_losses=bad)
    with pytest.raises(ValueError, match="disagrees"):
        result.interval(finite_holdout=400, holdout_losses=E)


def test_report_contains_the_variance_that_was_used(rng):
    result = cv.cv_trace(M.Ridge(), rng.normal(size=(50, 4)), rng.normal(size=50))
    plain, wide = result.interval_report(df="normal"), result.interval_report(
        df="normal", finite_holdout=10)
    assert plain.variance == plain.cv_variance == result.variance()
    assert plain.evaluation_variance == 0 and plain.evaluation_source is None
    assert wide.variance == pytest.approx(result.variance() + result.D * 5)
    assert wide.cv_variance == plain.variance and wide.raw_variance == result.raw_variance
    for report in (plain, wide):
        assert report.uses_variance
        assert report.width == pytest.approx(
            2 * norm.ppf(0.975) * math.sqrt(report.variance / 50))
    summary = result.summary(finite_holdout=10)
    assert summary["variance"] == summary["cv_variance"] + summary["evaluation_variance"]


# ---------------------------------------------------------------- one loss for all classifiers
def _labels(rng, X, k=2):
    score = X[:, 0] + 0.8 * rng.normal(size=len(X))
    return np.digitize(score, np.quantile(score, np.arange(1, k) / k))


@pytest.mark.parametrize("loss", ["squared", "zero_one"])
@pytest.mark.parametrize("k", [2, 3])
def test_forest_and_generic_wrapper_measure_the_same_risk(rng, loss, k):
    X = rng.normal(size=(90, 4))
    y = _labels(rng, X, k)
    forest = RandomForestClassifier(60, random_state=0)
    a, b = M.BaggedEnsemble(forest, loss).fit(X, y), M.BlackBox(forest, loss).fit(X, y)
    Z = rng.normal(size=(40, 4))
    u = _labels(rng, Z, k)
    assert np.allclose(a.losses(Z, u), b.losses(Z, u), atol=1e-12)
    assert 0 < a.losses(Z, u).max() <= 1


@pytest.mark.parametrize("learner", [
    RandomForestClassifier(60, random_state=0), LogisticRegression(),
    MLPClassifier((3,), max_iter=30, random_state=0), DecisionTreeClassifier(random_state=0),
    LinearSVC(random_state=0),
], ids=lambda e: type(e).__name__)
@pytest.mark.parametrize("loss", [None, "zero_one"])
@pytest.mark.filterwarnings("ignore")
def test_classifier_risk_does_not_depend_on_the_label_coding(rng, learner, loss):
    X = rng.normal(size=(60, 3))
    y = _labels(rng, X)
    codings = (y, 2 * y - 1, np.array(["no", "yes"])[y])
    runs = [cv.cv_trace(learner, X, c, method="subsample", m=1, seed=0, loss=loss)
            for c in codings]
    for run in runs[1:]:
        assert np.allclose(run.losses, runs[0].losses, atol=1e-7)
    assert runs[0].losses.max() <= 1 and runs[0].losses.min() >= 0
    assert {r.info["loss"] for r in runs} == {"brier" if loss is None else "zero_one"}


@pytest.mark.parametrize("coding", [(0, 1), (-1, 1)])
def test_paired_classifiers_share_one_scale(rng, coding):
    X = rng.normal(size=(60, 3))
    y = np.array(coding)[_labels(rng, X)]
    forest, logistic = RandomForestClassifier(60, random_state=0), LogisticRegression()
    test = cv.paired_cv_test(forest, logistic, X, y, m=1, seed=3)
    folds = test.trace.folds
    expected = np.empty(60)
    for rows in folds:
        train = np.setdiff1d(np.arange(60), rows)
        order = np.delete(folds, np.flatnonzero((folds == rows[0]).any(axis=1)), axis=0).ravel()
        assert np.array_equal(np.sort(order), train)
        p, q = (type(e)(**e.get_params()).fit(X[order], y[order]).predict_proba(X[rows])[:, 1]
                for e in (forest, logistic))
        target = (y[rows] == coding[1]).astype(float)
        expected[rows] = (p - target) ** 2 - (q - target) ** 2
    assert np.allclose(test.trace.losses, expected, atol=1e-10)
    assert test.trace.info["loss"] == "difference(brier, brier)"
    same = cv.paired_cv_test(M.BaggedEnsemble(forest), M.BlackBox(forest), X, y, m=1, seed=3)
    assert np.abs(same.trace.losses).max() < 1e-12


def test_mixed_loss_scales_are_refused(rng):
    X = rng.normal(size=(60, 3))
    y = _labels(rng, X)
    forest = RandomForestClassifier(60, random_state=0)
    with pytest.raises(ValueError, match="different losses"):
        cv.paired_cv_test(forest, M.Ridge(), X, 2.0 * y - 1)
    with pytest.raises(ValueError, match="different losses"):
        cv.paired_cv_test(M.Logistic(loss="zero_one"), M.Logistic(), X, y)
    # on {0, 1} the squared error of a regression is a Brier score
    assert cv.paired_cv_test(forest, M.Ridge(), X, y).trace.info["loss"] == (
        "difference(brier, brier)")
    assert cv.paired_cv_test(forest, M.Logistic(), X, 2 * y - 1).p_value <= 1
    runs = [cv.cv_trace(m, X, y) for m in (M.Logistic(loss="zero_one"), M.Logistic())]
    with pytest.raises(ValueError, match="different losses"):
        cv.select_winner(runs)


def test_class_loss_definition(rng):
    p = rng.dirichlet(np.ones(3), size=20)
    classes, y = np.array([2, 5, 9]), rng.choice([2, 5, 9], 20)
    one_hot = (y[:, None] == classes).astype(float)
    assert np.allclose(class_loss("brier", p, classes, y), ((p - one_hot) ** 2).sum(1) / 2)
    truth = p[np.arange(20), np.searchsorted(classes, y)]
    assert np.allclose(class_loss("absolute", p, classes, y), 1 - truth)
    assert np.array_equal(class_loss("zero_one", p, classes, y), classes[p.argmax(1)] != y)
    hard = np.eye(3)[p.argmax(1)]
    for kind in ("squared", "absolute", "zero_one"):
        assert np.array_equal(class_loss(kind, hard, classes, y), classes[p.argmax(1)] != y)
        assert np.array_equal(class_loss(kind, hard, classes, np.full(20, 7)), np.ones(20))
    q = p[:, :2] / p[:, :2].sum(1, keepdims=True)
    y = rng.integers(0, 2, 20)
    assert np.allclose(class_loss("squared", q, np.arange(2), y), (q[:, 1] - y) ** 2)


def test_numeric_brier_needs_zero_one_labels(rng):
    X = rng.normal(size=(20, 2))
    model = M.BlackBox(LinearRegression(), "brier")
    with pytest.raises(ValueError, match="brier"):
        cv.cv_trace(model, X, np.tile([-1.0, 1.0], 10), m=1)
    assert cv.cv_trace(model, X, np.tile([0.0, 1.0], 10), m=1).info["loss"] == "brier"
    with pytest.raises(ValueError, match="classifier"):
        M.BaggedEnsemble(RandomForestRegressor(5), "brier")


# ---------------------------------------------------------------- population bound
def test_empirical_exact_trace_need_not_obey_population_bound():
    X = np.ones((4, 1))
    y = np.array([1.0, -1.0, 1.0, -1.0])
    result = cv.cv_trace(cv.Ridge(0.5), X, y, K=2)
    assert result.D == 0
    assert result.C == pytest.approx(8.0)
    assert result.variance(clip=False) == pytest.approx(8.0)
    assert result.variance(clip="proved") == 0


@pytest.mark.parametrize("lam", [0.05, 0.5, 5.0])
@pytest.mark.parametrize("p", [0.5, 0.8])
def test_population_bound_holds_for_the_same_learner(lam, p):
    """Full enumeration of the example above: n Var(CV - average fitted risk) obeys the bound.

    The expected value of C itself belongs to training size L - 1 and need not obey it.
    """
    D = first = second = 0.0
    folds, mean = np.arange(4).reshape(2, 2), 2 * p - 1
    for y in product((-1.0, 1.0), repeat=4):
        weight = math.prod(p if v > 0 else 1 - p for v in y)
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")  # some of the 16 samples are sorted
            result = cv.cv_trace(cv.Ridge(lam), np.ones((4, 1)), np.array(y), folds=folds,
                                 keep_fits=True)
        w = np.array([fit.coef[0, 0] for fit in result.fits])
        error = result.estimate - (1 - 2 * w * mean + w**2).mean()  # E (Y - w)^2 with Y = +-1
        D, first = D + weight * result.D, first + weight * error
        second += weight * error**2
    assert first == pytest.approx(0, abs=1e-14)
    assert 0 <= 4 * second <= (1 + cv.mu_bound(2, 2)) * D + 1e-12


def test_population_wording_in_the_documentation():
    for item in (cv.mu_bound, cv.clip_variance):
        assert "C*" in inspect.getdoc(item) and "need not" in inspect.getdoc(cv.clip_variance)
    assert "*population* cross-fold part" in cv.core.__doc__


# ---------------------------------------------------------------- certificate
def test_certificate_and_procedure_have_different_guarantees(rng):
    folds = cv.fold_indices(100, 5)

    def report(losses, **options):
        D = cv.within_fold_variance(losses, folds)
        return cv.CVTraceResult(losses, folds, D, 0.0, np.zeros(100)).interval_report(**options)

    rare = report(np.zeros(100), loss_bounds=(0, 1), finite_holdout=50)
    assert (rare.branch, rare.guarantee, rare.uses_variance) == (
        "zero_bridge", "finite_sample", False)
    assert rare.truncated is None and rare.evaluation_source == "upper_bound"
    assert report(rng.normal(size=100)).guarantee == "asymptotic"
    assert report(np.zeros(100)).guarantee == "trivial"
    text = " ".join(cv.bridge.__doc__.split())
    assert "conditionally on the training folds" not in text
    assert "asymptotic, not finite-sample, coverage" in text


def test_certificate_is_unconditional_for_models_that_overfit_the_folds(rng):
    """Majority vote: fits, folds and losses are dependent, and the certificate still covers."""
    n, K, p, misses, reps = 40, 5, 0.1, 0, 2000
    bridge, folds = cv.ZeroBridge((0.0, 1.0), level=0.5), cv.fold_indices(n, K)
    for _ in range(reps):
        y = (rng.random(n) < p).astype(float)
        vote = np.array([np.delete(y, rows).mean() > 0.12 for rows in folds])
        e = np.empty(n)
        for t, rows in enumerate(folds):
            e[rows] = y[rows] != vote[t]
        lo, hi = bridge.interval(e.mean(), cv.within_fold_variance(e, folds), K, n // K)
        misses += not lo <= np.where(vote, 1 - p, p).mean() <= hi
    budget = bridge.error(n)
    assert misses / reps <= budget + 3 * math.sqrt(budget / reps)


# ---------------------------------------------------------------- bagging without probabilities
@pytest.mark.filterwarnings("ignore")
@pytest.mark.parametrize("k", [2, 3])
@pytest.mark.parametrize("loss", ["squared", "zero_one"])
def test_bagging_members_without_probabilities_vote(rng, k, loss):
    X = rng.normal(size=(60, 4))
    y = np.array([3, 5, 8])[_labels(rng, X, k)]
    bagging = BaggingClassifier(LinearSVC(random_state=0), 40, max_features=0.75, random_state=0)
    assert not hasattr(LinearSVC(), "predict_proba")
    result = cv.cv_trace(bagging, X, y, loss=loss)
    assert result.method == "analytic" and result.n_extra_fits == 0
    fit = M.BaggedEnsemble(bagging, loss).fit(X, y)
    Z = rng.normal(size=(9, 4))
    u = np.array([3, 5, 8])[_labels(rng, Z, k)]
    votes = np.array([
        fit.model.classes_[member.predict(Z[:, cols])]
        for member, cols in zip(fit.model.estimators_, fit.model.estimators_features_, strict=True)
    ])
    j = 11
    out = np.array([j not in s for s in fit.model.estimators_samples_])

    def score(ballots):
        share = np.stack([(ballots == c).mean(axis=0) for c in fit.model.classes_], axis=1)
        return class_loss(loss, share, fit.model.classes_, u)

    assert np.allclose(fit.losses(Z, u), score(votes))
    assert np.allclose(fit.delta(Z, u, np.array([j]))[:, 0], score(votes) - score(votes[out]))


def test_missing_out_of_bag_members_of_a_multiclass_forest(rng):
    X = rng.normal(size=(60, 3))
    y = _labels(rng, X, 3)
    small = M.BaggedEnsemble(RandomForestClassifier(3, random_state=0), oob_missing="mean")
    fit = small.fit(X, y)
    j = fit.oob_missing[0]
    share = np.bincount(np.delete(y, j), minlength=3) / 59
    expected = fit.losses(X, y) - class_loss("squared", np.tile(share, (60, 1)), np.arange(3), y)
    assert np.allclose(fit.delta(X, y, np.array([j]))[:, 0], expected)


# ---------------------------------------------------------------- paired test
@pytest.mark.parametrize("options,match", [
    ({"level": 1.0}, "level"), ({"level": 0.0}, "level"), ({"level": math.nan}, "level"),
    ({"level": 95}, "level"), ({"df": 0}, "df"), ({"df": -1}, "df"), ({"df": math.nan}, "df"),
    ({"df": "other"}, "df"), ({"null": math.nan}, "null"), ({"finite_holdout": 0}, "holdout"),
    ({"finite_holdout": 10.5}, "holdout"), ({"loss_bounds": (1, -1)}, "loss_bounds"),
    ({"loss_bounds": (-1e-9, 1e-9)}, "outside"),
])
def test_paired_parameters_are_checked(rng, options, match):
    X, y = rng.normal(size=(40, 3)), rng.normal(size=40)
    with pytest.raises(ValueError, match=match):
        cv.paired_cv_test(M.Ridge(0.1), M.Ridge(1.0), X, y, **options)


def _disagreeing(points):
    """Two fixed rules whose 0-1 losses differ exactly on ``points`` (rows are numbered)."""
    first = M.BlackBox(lambda A, b: lambda Z: np.zeros(len(Z)), "zero_one")
    second = M.BlackBox(lambda A, b: lambda Z: np.isin(Z[:, 0], points).astype(float), "zero_one")
    return first, second


@pytest.mark.parametrize("points", [[], [3], [3, 40, 77]])
@pytest.mark.parametrize("m", [None, 400])
def test_paired_rare_differences_use_the_certificate(points, m):
    n = 100
    X, y = np.arange(float(n))[:, None], np.zeros(n)
    pair = _disagreeing(points)
    run = dict(m=1, loss_bounds=(-1, 1), finite_holdout=m)
    test = cv.paired_cv_test(*pair, X, y, **run)
    assert test.branch == "zero_bridge" and n * test.trace.D <= 4 * bridge_threshold(n)
    lo, hi = test.interval
    assert -1 <= lo < test.difference < hi <= 1
    report = test.trace.interval_report(loss_bounds=(-1, 1), finite_holdout=m)
    assert report.interval == test.interval
    for null in (lo, hi):  # the p-value inverts the interval
        inside, outside = (null + s * 1e-6 * (test.difference - null) for s in (1, -1))
        assert cv.paired_cv_test(*pair, X, y, null=inside, **run).p_value >= 0.05
        assert cv.paired_cv_test(*pair, X, y, null=outside, **run).p_value <= 0.05
    assert cv.paired_cv_test(*pair, X, y, null=2.0, **run).p_value == 0
    assert cv.paired_cv_test(*pair, X, y, m=1).branch == (
        "studentized" if points else "undetermined")


def test_paired_bounds_leave_common_differences_alone(rng):
    X = np.arange(100.0)[:, None]
    pair = _disagreeing(np.arange(0, 100, 2))
    a = cv.paired_cv_test(*pair, X, np.zeros(100), m=1)
    b = cv.paired_cv_test(*pair, X, np.zeros(100), m=1, loss_bounds=(-1, 1))
    assert (a.interval, a.p_value, a.branch) == (b.interval, b.p_value, "studentized")


# ---------------------------------------------------------------- selection
def test_winner_lock_respects_argmin_tie_break():
    folds = np.arange(4).reshape(2, 2)
    delta = np.zeros((4, 4))
    a = cv.CVTraceResult.from_table([1.0, 1.0, 1.0, 2.0], delta, folds)
    b = cv.CVTraceResult.from_table([1.0, 1.0, 1.0, 1.0], delta, folds)
    result = cv.select_winner([a, b])
    assert result.winner == 1
    assert not result.winner_locked
    first = cv.select_winner([b, a])  # argmin would keep index 0, the tie is still not a lock
    assert first.winner == 0 and not first.winner_locked


def test_any_tie_for_the_smallest_error_is_not_a_lock(rng):
    e = rng.exponential(size=20)
    zero, folds = np.zeros((20, 20)), cv.fold_indices(20, 5)
    runs = [cv.CVTraceResult.from_table(v, zero, folds) for v in (e, e, e + 1)]
    chosen = cv.select_winner(runs)
    assert not chosen.winner_locked and not chosen.winner_locked_training
    alone = cv.select_winner([runs[0], runs[2]])
    assert alone.winner_locked and alone.winner_locked_training
    # a training effect that produces a tie, off by rounding only
    effect = zero.copy()
    effect[:, 0] = np.where(np.isin(np.arange(20), folds[0]), 0, 20 * 0.1 / 16)
    near = cv.CVTraceResult.from_table(e + 0.1, effect, folds)
    assert not cv.select_winner([runs[0], near]).winner_locked_training


# ---------------------------------------------------------------- reference methods
def test_bates_target_is_the_full_sample_model():
    values = np.random.default_rng(0).normal(size=60)
    out = B.bates_nested_cv(lambda train, test: values[test], 60, repeats=2)
    assert out.target == "full_sample_risk"
    assert "full_sample_risk" in B.__doc__ and "extrapolates" in B.bates_nested_cv.__doc__
    # a loss that is linear in the training size is extrapolated to n itself, not to the fold size
    sizes = B.bates_nested_cv(lambda train, test: values[test] + 0.1 * len(train), 60, repeats=5)
    assert sizes.center - out.center == pytest.approx(0.1 * 60, abs=0.35)


# ---------------------------------------------------------------- numerical guards
def test_extreme_leverage_is_an_error_not_a_nan():
    X = np.array([[2.0**30], [0.0], [2.0**30], [0.0]])
    y = np.array([1.0, 2.0, 1.0, 2.0])
    for form in ("primal", "dual"):
        fit = M.Ridge(0.5, form).fit(X[:2], y[:2])
        assert np.isfinite(fit.loo_residual).all()
        with pytest.raises(ValueError, match="leverage"):
            cv.cv_trace(M.Ridge(0.5, form), X, y, K=2)
    kept = cv.cv_trace(M.Ridge(0.5), X, y, K=2, method="refit", keep_fits=True)
    assert np.isfinite([kept.D, kept.C]).all() and kept.n_extra_fits == 4
    with pytest.raises(ValueError, match="leverage"):
        cv.fixed_risk_variance(X, y, 2, 0.5)
    # as a control variate the formula falls back to first order and never stops
    assert np.isfinite(cv.cv_trace(M.Ridge(0.5), X, y, K=2, method="subsample", m=1).C)


def test_logistic_leverage_guard():
    """One point alone in a direction, with labels at random elsewhere and a vanishing penalty."""
    X, y = np.array([[1e8], [1e8], [1e8]]), np.array([1, -1, 1])
    fit = M.Logistic(1e-9).fit(X, y)
    assert np.isfinite(fit._step).all() and not fit.unstable.any()
    fit.unstable[0] = True  # the state that a leverage of one leaves behind
    with pytest.raises(ValueError, match="leverage"):
        fit.delta(X, y, np.arange(3))
    assert np.isfinite(fit.delta(X, y, np.array([1, 2]))).all()
    assert M.Logistic().as_control()._fallback and not M.Logistic()._fallback


@pytest.mark.parametrize("shape", [(40, 3), (12, 30)])
@pytest.mark.parametrize("power", [-60, -20, 20, 60])
def test_logistic_fit_does_not_depend_on_the_units(shape, power):
    """A power of two rounds nothing, so the same problem in other units has the same solution."""
    rng, unit = np.random.default_rng(3), 2.0**power
    X, y = rng.normal(size=shape), rng.choice([-1, 1], shape[0])
    fit, moved = M.Logistic(0.1).fit(X, y), M.Logistic(0.1 * unit**2).fit(unit * X, y)
    assert np.array_equal(moved.decision_function(unit * X), fit.decision_function(X))


@pytest.mark.parametrize("unit", [1e-6, 1.0, 1e6])
def test_logistic_stops_where_rounding_hides_the_gradient(unit):
    """A tolerance that no arithmetic can meet gives the attainable solution, not an error."""
    rng = np.random.default_rng(4)
    X, y = unit * rng.normal(size=(40, 3)), rng.choice([-1, 1], 40)
    fit = M.Logistic(0.1 * unit**2, tol=1e-300).fit(X, y)
    assert np.allclose(fit.coef, M.Logistic(0.1 * unit**2).fit(X, y).coef, rtol=1e-9, atol=0)


def test_deletion_blocks_are_checked():
    folds = cv.fold_indices(12, 3)
    for bad, match in ((np.full((4, 4), np.nan), "NaN"), (np.full((4, 4), np.inf), "NaN"),
                       (np.zeros(4), "shape"), (np.zeros((4, 1)), "shape"), (0.0, "shape")):
        with pytest.raises(ValueError, match=match):
            cv.chunked_trace(lambda t, s, bad=bad: bad, folds)
    table = np.zeros((12, 12))
    table[0, 11] = np.nan
    with pytest.raises(ValueError, match="NaN"):
        cv.cross_fold_trace(table, folds)


# ---------------------------------------------------------------- pointwise losses
def test_scalar_custom_loss_is_rejected():
    def learner(X, y):
        return lambda Z: np.zeros(len(Z))

    def aggregate_loss(pred, y):
        return np.mean((pred - y) ** 2)

    X = np.arange(20.0)[:, None]
    y = np.sin(X[:, 0])
    with pytest.raises(ValueError, match="loss"):
        cv.cv_trace(learner, X, y, K=5, m=1, loss=aggregate_loss)


@pytest.mark.parametrize("loss", [
    lambda p, y: (p - y)[:, None], lambda p, y: (p - y)[:1], lambda p, y: (p[:, None] - y) ** 2,
])
def test_losses_of_the_wrong_shape_are_rejected(loss):
    X, y = np.arange(20.0)[:, None], np.sin(np.arange(20.0))
    model = M.BlackBox(lambda A, b: lambda Z: np.zeros(len(Z)), loss)
    for call in (lambda: model.fit(X, y).losses(X, y), lambda: cv.cv_trace(model, X, y, m=1),
                 lambda: B.make_evaluator(model, X, y)(np.arange(10), np.arange(10, 20))):
        with pytest.raises(ValueError, match="loss"):
            call()


def test_models_with_aggregated_losses_are_rejected_everywhere(rng):
    """The check sits in the shared run as well, so it also covers user-defined models."""
    class Fit(M.FoldFit):
        def __init__(self, aggregate):
            self.aggregate = aggregate

        def losses(self, X, y):
            return np.mean(y**2) if self.aggregate else y**2

    class Model(M.Model):
        has_deletion = False

        def fit(self, X, y, nominal_size=None):
            return Fit(nominal_size is not None)  # only the refits misbehave

    X, y = rng.normal(size=(20, 2)), rng.normal(size=20)
    with pytest.raises(ValueError, match="loss"):
        cv.cv_trace(Model(), X, y, m=1)


# ---------------------------------------------------------------- boundaries
def test_empty_and_tiny_data_are_rejected():
    for n in (0, 1, 2, 5):
        with pytest.raises(ValueError):
            cv.cv_trace(M.Ridge(), np.zeros((n, 2)), np.zeros(n), K=5)
    with pytest.raises(ValueError, match="empty"):
        cv.cv_trace(M.Ridge(), np.zeros((0, 2)), np.zeros(0))
    for K in (1, 0, -2, 2.0, True):
        with pytest.raises(ValueError, match="K must"):
            cv.cv_trace(M.Ridge(), np.zeros((20, 2)), np.arange(20.0), K=K)


@pytest.mark.parametrize("options,match", [
    ({"level": 0}, "level"), ({"level": 1}, "level"), ({"level": math.nan}, "level"),
    ({"df": 0}, "df"), ({"df": -1.0}, "df"), ({"df": math.nan}, "df"), ({"df": "t"}, "df"),
    ({"finite_holdout": 0}, "holdout"), ({"finite_holdout": 2.5}, "holdout"),
    ({"finite_holdout": math.inf}, "holdout"), ({"finite_holdout": math.nan}, "holdout"),
])
def test_interval_parameters_are_checked(rng, options, match):
    result = cv.cv_trace(M.Ridge(), rng.normal(size=(20, 2)), rng.normal(size=20))
    for call in (result.interval, result.interval_report, result.summary):
        with pytest.raises(ValueError, match=match):
            call(**options)


def test_other_entry_points_check_their_parameters(rng):
    X, y = rng.normal(size=(20, 2)), rng.normal(size=20)
    chosen = cv.select_winner([cv.cv_trace(M.Ridge(v), X, y) for v in (0.1, 1.0)])
    e = rng.normal(size=(5, 4))
    for level in (0.0, 1.0, 1.5, math.nan):
        for kind in ("joint", "truncated", "simultaneous", "naive"):
            with pytest.raises(ValueError, match="level"):
                chosen.interval(level, kind)
        for call in (lambda v: truncated_quantiles(1.0, 1.0, v), lambda v: B.bayle_within(e, v),
                     lambda v: simultaneous_quantile(3, v), lambda v: B.naive_fold_t(e, v),
                     lambda v: joint_quantiles(1.0, 1.0, 3, v)):
            with pytest.raises(ValueError, match="level"):
                call(level)

    def evaluate(train, test):
        assert len(train) and len(test)
        return np.sin(np.asarray(test, dtype=float))

    for call in (
        lambda: B.bates_nested_cv(evaluate, 40, K=2), lambda: B.bates_nested_cv(evaluate, 10),
        lambda: B.bates_nested_cv(evaluate, 40, repeats=0), lambda: B.fava_brs(evaluate, 40, 0),
        lambda: B.corrected_resampled_t(evaluate, 40, repeats=0),
        lambda: B.corrected_resampled_t(evaluate, 40, K=1), lambda: B.dietterich_5x2(evaluate, 0),
        lambda: B.naive_fold_z(np.ones(5)), lambda: B.bayle_within(np.ones((5, 1))),
        lambda: B.bayle_within(np.full((5, 4), np.nan)), lambda: M.Ridge(math.nan),
        lambda: M.Logistic(math.nan), lambda: M.Lasso(math.nan),
        lambda: M.Lasso(0.1, deletion_policy="hybrid_leverage", refit_leverage=1.5),
        lambda: M.subsample_trace(M.Ridge(), X, y, 5, 0),
        lambda: M.subsample_trace(M.Ridge(), X, y, 5, 1.5),
        lambda: cv.studentized_interval(0.1, -1.0, 2.0),
        lambda: cv.studentized_interval(math.nan, 1.0, 2.0),
    ):
        with pytest.raises(ValueError):
            call()


# ---------------------------------------------------------------- passthrough
def test_passthrough_columns_reach_the_model_unchanged(rng):
    X = np.c_[np.ones(40), rng.integers(0, 2, 40), rng.normal(size=(40, 5)) * 30 + 7]
    y = rng.normal(size=40)
    for clip, row_norm in product((None, 0.5), (False, True)):
        model = M.Standardized(M.Ridge(), passthrough=[0, 1], clip=clip, row_norm=row_norm)
        Z = model.fit(X, y).transform(X)
        assert np.array_equal(Z[:, :2], X[:, :2])
        if row_norm:
            assert np.allclose(np.linalg.norm(Z, axis=1), math.sqrt(7))
        elif clip:
            assert np.abs(Z[:, 2:]).max() == clip
    only = M.Standardized(M.Ridge(), passthrough=np.arange(7), clip=0.5, row_norm=True)
    assert np.array_equal(only.fit(X, y).transform(X), X)
    with pytest.raises(ValueError, match="passthrough"):
        M.Standardized(M.Ridge(), passthrough=[0], row_norm=True).fit(X * [9] + [0] * 7, y)


# ---------------------------------------------------------------- caches
def test_mutated_prediction_input_cannot_reuse_stale_neighbors():
    fit = cv.NearestNeighbors(1).fit(np.array([[0.0], [10.0]]), np.array([0.0, 10.0]))
    X = np.array([[0.0]])
    y = np.array([0.0])
    assert fit.losses(X, y)[0] == 0
    X[0, 0] = 10.0
    assert fit.losses(X, y)[0] == 100


@pytest.mark.parametrize("model", [
    M.NearestNeighbors(2), M.BaggedEnsemble(RandomForestRegressor(40, random_state=0)),
    M.Standardized(M.Ridge(), clip=1.0), M.Standardized(M.NearestNeighbors(2)),
], ids=["neighbors", "forest", "standardized", "nested"])
def test_no_model_remembers_an_input_by_identity(rng, model):
    X, y = rng.normal(size=(30, 5)), rng.normal(size=30)
    Z, u, cols = rng.normal(size=(8, 5)), rng.normal(size=8), np.arange(30)
    fit = model.fit(X, y)
    fit.losses(Z, u), fit.delta(Z, u, cols)
    Z += rng.normal(size=Z.shape)
    fresh = model.fit(X, y)
    assert np.array_equal(fit.losses(Z, u), fresh.losses(Z.copy(), u))
    assert np.array_equal(fit.delta(Z, u, cols), fresh.delta(Z.copy(), u, cols))


@pytest.mark.parametrize("d", [2, 6])
def test_neighbors_keep_their_own_training_data(rng, d):
    X, y, Z = rng.normal(size=(30, d)), rng.normal(size=30), rng.normal(size=(5, d))
    fit = M.NearestNeighbors(1).fit(X, y)
    before = fit.losses(Z.copy(), np.zeros(5))
    X[:] = 0.0
    assert np.array_equal(fit.losses(Z + 0.0, np.zeros(5)), before)
    fit._cache = (None, None)
    assert np.array_equal(fit.losses(Z, np.zeros(5)), before)


# ---------------------------------------------------------------- release
def test_versions_agree():
    from pathlib import Path

    root = Path(__file__).resolve().parents[1]
    project = (root / "pyproject.toml").read_text(encoding="utf-8")
    assert 'dynamic = ["version"]' in project and 'attr = "cvtrace.__version__"' in project
    changes = (root / "CHANGELOG.md").read_text(encoding="utf-8")
    assert re.search(r"^## (\d\S*)", changes, re.M).group(1) == cv.__version__
    citation = root / "CITATION.cff"  # the copy for review has no such file
    if citation.exists():
        assert not re.search(r"^version:", citation.read_text(encoding="utf-8"), re.M)
