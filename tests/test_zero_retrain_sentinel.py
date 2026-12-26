"""Analytic mode never trains a model beyond the K fold fits.

Counting is done from outside the package: the lowest-level solver of every learner is wrapped, so
a hidden refit is seen even if the package forgot to report it.
"""

from contextlib import contextmanager

import numpy as np
import pytest
from sklearn.ensemble import BaggingRegressor, RandomForestClassifier, RandomForestRegressor
from sklearn.tree import DecisionTreeRegressor

import cvtrace as cv
from cvtrace import models as M
from cvtrace.models import glm, lasso, neighbors, neural, ridge

K = 5


@pytest.fixture
def data():
    rng = np.random.default_rng(99)
    X = rng.normal(size=(60, 12))
    y = X[:, 0] - X[:, 1] + rng.normal(size=60)
    return X, y, np.where(y > 0, 1.0, -1.0)


@contextmanager
def counted(monkeypatch, owner, name):
    """Count the calls of ``owner.name``."""
    calls = []
    original = getattr(owner, name)

    def wrapper(*args, **kwargs):
        calls.append(name)
        return original(*args, **kwargs)

    with monkeypatch.context() as patch:
        patch.setattr(owner, name, wrapper)
        yield calls


FOREST = RandomForestRegressor(60, random_state=0)
BAGGING = BaggingRegressor(DecisionTreeRegressor(max_depth=3), 60, random_state=0)
CLASSIFIER = RandomForestClassifier(60, random_state=0)
NET = dict(width=3, tau=0.5, seed=0)
CASES = {
    # name: (model, owner of the solver, solver, solver calls per fit, uses labels)
    "kernel_ridge": (M.KernelRidge(lambda X, Y: X @ Y.T), ridge, "cho_factor", 1, False),
    "ridge_primal": (M.Ridge(0.5, "primal"), ridge, "cho_factor", 1, False),
    "ridge_dual": (M.Ridge(0.5, "dual"), ridge, "cho_factor", 1, False),
    "logistic": (M.Logistic(0.25), glm.LogisticFit, "__init__", 1, True),
    "logistic_zero_one": (M.Logistic(0.25, "zero_one"), glm.LogisticFit, "__init__", 1, True),
    "lasso": (M.Lasso(0.2), lasso._SkElasticNet, "fit", 1, False),
    "elastic_net": (M.ElasticNet(0.3, 0.5), lasso._SkElasticNet, "fit", 1, False),
    "elastic_net_no_leverage": (
        M.ElasticNet(0.3, 0.5, leverage=False), lasso._SkElasticNet, "fit", 1, False),
    "neighbors": (M.NearestNeighbors(3), neighbors._NeighborFit, "__init__", 1, False),
    "neighbors_vote": (
        M.NearestNeighbors(3, "zero_one"), neighbors._NeighborFit, "__init__", 1, True),
    "forest": (M.BaggedEnsemble(FOREST), RandomForestRegressor, "fit", 1, False),
    "forest_classifier": (
        M.BaggedEnsemble(CLASSIFIER, "zero_one"), RandomForestClassifier, "fit", 1, True),
    "bagging": (M.BaggedEnsemble(BAGGING), BaggingRegressor, "fit", 1, False),
    "one_step_net": (M.OneStepNet(**NET), neural._NetFit, "__init__", 1, True),
    "trajectory_net": (M.TrajectoryNet(steps=4, **NET), neural._NetFit, "__init__", 1, True),
    "standardized": (M.Standardized(M.Ridge()), ridge, "cho_factor", 1, False),
}


@pytest.mark.parametrize("name", CASES)
def test_analytic_mode_fits_exactly_k_models(name, data, monkeypatch):
    model, owner, solver, per_fit, labels = CASES[name]
    X, y, sign = data
    with counted(monkeypatch, owner, solver) as solver_calls:
        with counted(monkeypatch, type(model), "fit") as fit_calls:
            result = cv.cv_trace(model, X, sign if labels else y, K)
            result.interval()
            if result.frozen_preprocessing:  # refused, and without a hidden refit
                with pytest.raises(ValueError, match="standard"):
                    result.expected_risk_variance()
            else:
                result.expected_risk_variance()
            result.summary()
    assert len(solver_calls) == K * per_fit
    assert len(fit_calls) == K
    assert (result.n_base_fits, result.n_extra_fits, result.n_fits) == (K, 0, K)
    assert result.zero_retrain and result.method == "analytic"


def test_trees_grown_equal_the_ensemble_size_times_k(data, monkeypatch):
    X, y, _ = data
    with counted(monkeypatch, DecisionTreeRegressor, "_fit") as trees:
        cv.cv_trace(M.BaggedEnsemble(FOREST), X, y, K)
    assert len(trees) == 60 * K


def test_paired_difference_fits_two_models_per_fold(data, monkeypatch):
    X, y, _ = data
    pair = M.LossDifference(M.Lasso(0.2), M.ElasticNet(0.3, 0.5))
    with counted(monkeypatch, lasso._SkElasticNet, "fit") as calls:
        result = cv.cv_trace(pair, X, y, K)
    assert len(calls) == result.n_base_fits == 2 * K
    assert result.n_extra_fits == 0


@pytest.mark.parametrize("policy", ["hybrid", "hybrid_leverage"])
def test_hybrid_refits_are_all_reported(data, monkeypatch, policy):
    X, y, _ = data
    X = X.copy()
    X[7] *= 12  # a high-leverage point
    model = M.Lasso(0.2, deletion_policy=policy)
    with counted(monkeypatch, lasso._SkElasticNet, "fit") as calls:
        result = cv.cv_trace(model, X, y, K)
    assert result.n_extra_fits > 0 and not result.zero_retrain
    assert len(calls) == result.n_fits == K + result.n_extra_fits
    if policy == "hybrid":
        assert result.n_extra_fits == result.info["n_uncertified"]


@pytest.mark.parametrize("m", [1, 3])
def test_subsample_refits_are_all_extra(data, monkeypatch, m):
    X, y, _ = data
    for model in (M.BaggedEnsemble(FOREST), M.BlackBox(FOREST)):
        with counted(monkeypatch, RandomForestRegressor, "fit") as calls:
            result = cv.cv_trace(model, X, y, K, method="subsample", m=m, seed=0)
        assert result.n_base_fits == K and result.n_extra_fits == K * (K - 1) * m
        assert len(calls) == result.n_fits


def test_subsampled_pair_counts_both_learners(data, monkeypatch):
    X, y, _ = data
    pair = M.LossDifference(M.Ridge(0.1), M.Ridge(1.0))
    with counted(monkeypatch, ridge, "cho_factor") as calls:
        result = cv.cv_trace(pair, X, y, K, method="subsample", m=2, seed=0)
    assert result.n_base_fits == 2 * K and result.n_extra_fits == 2 * K * (K - 1) * 2
    assert len(calls) == result.n_fits


def test_expected_risk_variance_of_ridge_reuses_the_fold_fits(data, monkeypatch):
    X, y, _ = data
    result = cv.cv_trace(M.Ridge(0.5), X, y, K, keep_fits=True)
    fresh = cv.fixed_risk_variance(X, y, K, 0.5)
    with counted(monkeypatch, ridge, "cho_factor") as calls:
        reused = cv.fixed_risk_variance(X, y, result.folds, 0.5, fits=result.fits)
    assert not calls and reused == pytest.approx(fresh, rel=1e-13)


def test_grid_selection_counts_the_whole_grid(data):
    X, y, _ = data
    chosen = cv.select_winner([cv.cv_trace(M.Ridge(v), X, y, K) for v in (0.1, 1.0, 10.0)])
    assert (chosen.n_base_fits, chosen.n_extra_fits) == (3 * K, 0)
