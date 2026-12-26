"""Deletion formulas, selection and expected-risk variance."""

import math

import numpy as np
import pytest
from scipy.integrate import quad
from scipy.stats import norm
from sklearn.base import BaseEstimator, RegressorMixin
from sklearn.ensemble import (
    BaggingRegressor,
    RandomForestClassifier,
    RandomForestRegressor,
    StackingClassifier,
    StackingRegressor,
)
from sklearn.linear_model import LinearRegression, LogisticRegression, RidgeCV
from sklearn.tree import DecisionTreeRegressor

import cvtrace as cv
from cvtrace import models as M
from cvtrace.models.selection import joint_quantiles, truncated_quantiles


@pytest.fixture
def rng():
    return np.random.default_rng(515)


def _refit_delta(model, X, y, X_test, y_test):
    full = model.fit(X, y).losses(X_test, y_test)
    out = np.empty((len(y_test), len(y)))
    for j in range(len(y)):
        keep = np.delete(np.arange(len(y)), j)
        refit = model.fit(X[keep], y[keep], nominal_size=len(y))
        out[:, j] = full - refit.losses(X_test, y_test)
    return out


def _delta(model, X, y, X_test, y_test):
    return model.fit(X, y).delta(X_test, y_test, np.arange(len(y)))


@pytest.mark.parametrize("d", [2, 9])
@pytest.mark.parametrize("k", [1, 3])
@pytest.mark.parametrize("loss", ["squared", "zero_one"])
def test_nearest_neighbors_exact(rng, d, k, loss):
    X, Z = rng.normal(size=(30, d)), rng.normal(size=(12, d))
    y, u = rng.choice([-1.0, 1.0], 30), rng.choice([-1.0, 1.0], 12)
    model = M.NearestNeighbors(k, loss)
    assert np.allclose(_delta(model, X, y, Z, u), _refit_delta(model, X, y, Z, u), atol=1e-14)


@pytest.mark.parametrize("ratio", [0.2, 1.0])
@pytest.mark.parametrize("d", [8, 60])
def test_elastic_net_exact_where_support_is_locked(rng, ratio, d):
    X, Z = rng.normal(size=(40, d)), rng.normal(size=(10, d))
    y, u = 2 * X[:, 0] - X[:, 1] + rng.normal(size=40), rng.normal(size=10)
    model = M.ElasticNet(0.3, ratio, tol=1e-13)
    fit = model.fit(X, y)
    locked = fit.support_locked()
    assert 0 < locked.sum()
    error = np.abs(_delta(model, X, y, Z, u) - _refit_delta(model, X, y, Z, u)).max(axis=0)
    assert error[locked].max() < 1e-9
    if not locked.all():
        assert error[~locked].max() > 1e-9
    assert fit.kkt_violation < 1e-9


@pytest.mark.parametrize("loss", ["brier", "log_loss"])
@pytest.mark.parametrize("model_kind", ["logistic", "trajectory"])
def test_first_order_deletions_improve_with_sample_size(rng, loss, model_kind):
    """Copying the data c times scales every deletion by 1/c and its error by 1/c^2."""
    X, Z = rng.normal(size=(12, 4)), rng.normal(size=(6, 4))
    y, u = rng.choice([-1.0, 1.0], 12), rng.choice([-1.0, 1.0], 6)
    if model_kind == "logistic":
        model = M.Logistic(0.25, loss)
    else:
        model = M.TrajectoryNet(3, tau=0.8, steps=6, loss=loss, seed=1)
    relative = []
    for copies in (4, 40):
        A, b = np.tile(X, (copies, 1)), np.tile(y, copies)
        fit, cols = model.fit(A, b), np.arange(12)
        approx = fit.delta(Z, u, cols)
        exact = np.stack([
            fit.losses(Z, u)
            - model.fit(np.delete(A, j, 0), np.delete(b, j), nominal_size=len(b)).losses(Z, u)
            for j in cols
        ], axis=1)
        relative.append(np.abs(approx - exact).max() / np.abs(exact).max())
    assert relative[0] < 0.05
    assert relative[1] < 0.2 * relative[0]


def test_logistic_solution_and_label_coding(rng):
    X, y = rng.normal(size=(50, 80)), rng.choice([0.0, 1.0], 50)
    fit = M.Logistic(0.25).fit(X, y)
    s = 1 / (1 + np.exp((2 * y - 1) * (X @ fit.coef)))
    gradient = 0.25 * 50 * fit.coef - X.T @ ((2 * y - 1) * s)
    assert np.abs(gradient).max() < 1e-7
    assert np.allclose(fit.coef, M.Logistic(0.25).fit(X, 2 * y - 1).coef)
    with pytest.raises(ValueError, match="labels"):
        M.Logistic().fit(X, y + 3)


def test_out_of_bag_deletion_against_explicit_average(rng):
    X, y = rng.normal(size=(40, 3)), rng.normal(size=40)
    Z, u = rng.normal(size=(9, 3)), rng.normal(size=9)
    for estimator in (
        RandomForestRegressor(60, random_state=0),
        BaggingRegressor(DecisionTreeRegressor(), 60, max_features=0.7, random_state=0),
    ):
        fit = M.BaggedEnsemble(estimator).fit(X, y)
        forest = fit.model
        features = getattr(forest, "estimators_features_", [np.arange(3)] * 60)
        trees = np.array([
            t.predict(Z[:, f]) for t, f in zip(forest.estimators_, features, strict=True)
        ])
        j = 7
        out = np.array([j not in s for s in forest.estimators_samples_])
        expected = (trees.mean(axis=0) - u) ** 2 - (trees[out].mean(axis=0) - u) ** 2
        assert np.allclose(fit.delta(Z, u, np.array([j]))[:, 0], expected, atol=1e-13)


def test_method_auto_picks_the_right_route(rng):
    X = rng.normal(size=(60, 4))
    y = X[:, 0] + rng.normal(size=60)
    label = np.where(y > 0, 1, -1)
    assert cv.cv_trace(RandomForestRegressor(50, random_state=0), X, y).n_fits == 5
    forest = cv.cv_trace(RandomForestClassifier(50, random_state=0), X, label)
    assert forest.method == "analytic" and 0 < forest.estimate < 0.5
    tree = cv.cv_trace(DecisionTreeRegressor(max_depth=2, random_state=0), X, y, m=3)
    assert tree.method == "subsample" and tree.n_fits == 5 + 5 * 4 * 3
    assert cv.cv_trace(M.Ridge(), X, y).info["deletion"] == "exact"


def test_stacking_without_a_final_estimator(rng):
    X = rng.normal(size=(40, 3))
    y = X[:, 0] + rng.normal(size=40)
    members = [("linear", LinearRegression())]
    default, explicit = (
        cv.cv_trace(StackingRegressor(members, **final), X, y, K=4, m=1, seed=0)
        for final in ({}, {"final_estimator": RidgeCV()})
    )
    assert (default.estimate, default.C) == (explicit.estimate, explicit.C)

    labels = np.where(y > 0, "a", "b")
    stack = StackingClassifier([("logistic", LogisticRegression())])
    result = cv.cv_trace(stack, X, labels, K=4, m=1, seed=0)
    assert result.info["loss"] == "brier" and 0 < result.estimate < 1


class MeanWithParameter(RegressorMixin, BaseEstimator):
    def __init__(self, p=None):
        self.p = p

    def fit(self, X, y):
        self.mean_ = y.mean()
        return self

    def predict(self, X):
        return np.full(len(X), self.mean_)


@pytest.mark.parametrize("name", ["Ellipsis", "NotImplemented"])
def test_estimator_with_a_builtin_constant_parameter(rng, name):
    value = {"Ellipsis": ..., "NotImplemented": NotImplemented}[name]
    X, y = rng.normal(size=(12, 2)), rng.normal(size=12)
    for p in (value, [value]):
        fit = cv.BlackBox(MeanWithParameter(p)).fit(X, y)
        assert np.allclose(fit.losses(X, y), (y - y.mean()) ** 2)


@pytest.mark.parametrize("name", ["float32", "strided", "channels_last"])
def test_estimator_with_a_torch_constant_parameter(rng, name):
    value = getattr(pytest.importorskip("torch"), name)
    X, y = rng.normal(size=(12, 2)), rng.normal(size=12)
    for p in (value, [value]):
        fit = cv.BlackBox(MeanWithParameter(p)).fit(X, y)
        assert np.allclose(fit.losses(X, y), (y - y.mean()) ** 2)


def test_control_variate_reduces_noise(rng):
    X, y = rng.normal(size=(60, 5)), rng.choice([-1.0, 1.0], 60)
    model, folds = M.Logistic(), cv.fold_indices(60, 5)
    draws = {
        flag: [M.subsample_trace(model, X, y, folds, 2, s, flag).C for s in range(15)]
        for flag in (True, False)
    }
    assert np.std(draws[True]) < 0.3 * np.std(draws[False])


# ------------------------------------------------------------------ expected-risk variance
@pytest.mark.parametrize("K,value", [
    (2, -0.12536011931039917), (3, 0.3176588998346332), (5, 0.3259207711404081),
])
def test_fixed_risk_variance_against_rational_reference(K, value):
    """Reference values come from an exact rational evaluation of the same expansion."""
    n = 3 * K
    X = np.array([
        [((i + 2) * (j + 3) + i * i + 2 * j * j) % 11 - 5 for j in range(3)] for i in range(n)
    ]) / 3
    y = np.array([(i * i + 3 * i + 5) % 13 - 6 for i in range(n)]) / 4
    assert cv.fixed_risk_variance(X, y, K, 0.5) == pytest.approx(value, rel=1e-10)


@pytest.mark.parametrize("lam", [0.2, 0.5, 1.5])
def test_fixed_risk_variance_for_other_penalties(rng, lam):
    """Compare with the simulated variance of the CV estimate around its own mean."""
    n, d, reps = 100, 60, 700
    beta = np.full(d, 1 / np.sqrt(d))
    estimate, variance = np.empty(reps), np.empty(reps)
    for r in range(reps):
        X = rng.normal(size=(n, d))
        y = X @ beta + rng.normal(size=n)
        estimate[r] = cv.cv_trace(M.Ridge(lam), X, y).estimate
        variance[r] = cv.fixed_risk_variance(X, y, 5, lam) if r < 200 else np.nan
    simulated = n * estimate.var(ddof=1)
    assert np.nanmean(variance) == pytest.approx(simulated, rel=0.2)


# ------------------------------------------------------------------ selection
def test_truncated_quantiles_limits():
    z = norm.ppf(0.975)
    assert truncated_quantiles(math.inf, math.inf) == pytest.approx((-z, z))
    assert truncated_quantiles(9.0, 9.0) == pytest.approx((-z, z), abs=1e-6)
    near = truncated_quantiles(0.2, math.inf)
    assert near[1] - near[0] > 2 * z  # a near tie widens the conditional interval
    lo, hi = joint_quantiles(0.2, math.inf, 3)
    band = norm.ppf(1 - 0.005 / 6)
    assert -band <= lo < 0 < hi <= band
    assert truncated_quantiles(0.0, 1.0) == (-math.inf, math.inf)
    with pytest.raises(ValueError):
        truncated_quantiles(-0.1, 1.0)


@pytest.mark.parametrize("left,right", [(0.4, math.inf), (0.7, 1.1), (3.0, 0.3)])
def test_truncated_quantiles_solve_the_pivot(left, right):
    """At mean ``-t`` the truncated law puts the stated mass below the observed value 0."""
    for t, p in zip(truncated_quantiles(left, right), (0.025, 0.975), strict=True):
        below = quad(lambda x, s=t: np.exp(s * x - x * x / 2), 0, min(left, 40), limit=200)[0]
        above = quad(lambda x, s=t: np.exp(-s * x - x * x / 2), 0, min(right, 40), limit=200)[0]
        assert below / (below + above) == pytest.approx(p, abs=1e-8)


def test_grid_selection(rng):
    X = rng.normal(size=(60, 40))
    y = X[:, 0] + rng.normal(size=60)
    results = [cv.cv_trace(M.Ridge(v), X, y) for v in (0.01, 0.5, 0.55, 50.0)]
    chosen = cv.select_winner(results)
    assert chosen.winner == int(np.argmin([r.estimate for r in results]))
    for kind in ("naive", "truncated", "joint"):
        lo, hi = chosen.interval(kind=kind)
        assert lo < chosen.estimate < hi
    naive = chosen.interval(kind="naive")
    assert naive == pytest.approx(chosen.result.interval(df="normal"))
    assert min(chosen.limits) < math.log(60)  # penalties 0.5 and 0.55 nearly tie
    strong = 10 * X[:, 0] + rng.normal(size=60)
    far = cv.select_winner([cv.cv_trace(M.Ridge(v), X, strong) for v in (0.01, 50.0)])
    assert far.winner == 0 and far.winner_locked and min(far.limits) > 6
    assert far.interval(kind="truncated") == pytest.approx(
        far.interval(kind="naive"), rel=1e-6
    )
    with pytest.raises(ValueError, match="folds"):
        cv.select_winner([results[0], cv.cv_trace(M.Ridge(), X, y, seed=1)])


@pytest.mark.parametrize("d", [4, 60])
def test_linearized_ridge_is_the_weight_derivative(rng, d):
    X, Z = rng.normal(size=(30, d)), rng.normal(size=(5, d))
    y, u = rng.normal(size=30), rng.normal(size=5)
    linear = _delta(M.Ridge(0.3, linearized=True), X, y, Z, u)

    def losses(weight, j):  # sqrt-weights on row j, penalty unchanged
        s = np.ones(30)
        s[j] = np.sqrt(weight)
        return M.Ridge(0.3).fit(X * s[:, None], y * s, nominal_size=30).losses(Z, u)

    for j in (0, 17):
        slope = (losses(1 + 1e-5, j) - losses(1 - 1e-5, j)) / 2e-5
        assert np.allclose(linear[:, j], slope, rtol=1e-6, atol=1e-8)


def test_elastic_net_refits_points_that_carry_a_feature_alone(rng):
    """Row 5 is the only one that uses column 0, so deleting it empties that column."""
    X, Z = rng.normal(size=(40, 6)), rng.normal(size=(10, 6))
    X[:, 0] = 0.0
    X[5, 0] = 30.0
    y, u = X[:, 1] + rng.normal(size=40), rng.normal(size=10)
    y[5] = 40.0
    exact = _refit_delta(M.ElasticNet(0.3, 0.9, tol=1e-11), X, y, Z, u)[:, 5]
    model = M.ElasticNet(0.3, 0.9, tol=1e-11, deletion_policy="hybrid_leverage")
    fit = model.fit(X, y)
    assert not fit.support_locked()[5]
    assert np.allclose(fit.delta(Z, u, np.arange(40))[:, 5], exact, atol=1e-6)
    assert fit.extra_fits == fit.to_refit.sum() >= 1
    formula = _delta(M.ElasticNet(0.3, 0.9, tol=1e-11), X, y, Z, u)[:, 5]
    assert np.abs(formula - exact).max() > 1
    result = cv.cv_trace(model, X, y)
    assert result.n_base_fits == 5 and result.n_extra_fits >= 4
    assert result.n_fits == result.n_base_fits + result.n_extra_fits
    same = cv.paired_cv_test(model, M.Ridge(), X, y).trace
    assert (same.n_base_fits, same.n_extra_fits) == (10, result.n_extra_fits)
