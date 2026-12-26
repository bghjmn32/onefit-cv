"""Deletion accuracy, subsampling and interval domains."""

import numpy as np
import pytest

import cvtrace as cv
from cvtrace.models import Logistic, LossDifference, Ridge, TrajectoryNet


def data(n, d):
    rng = np.random.default_rng(0)
    X = rng.standard_normal((n, d))
    return X, (rng.random(n) < 1 / (1 + np.exp(-2 * X[:, 0]))).astype(float)


def test_trajectory_deletions_match_refits_when_features_are_many():
    """The deleted point must also leave the curvature; its leverage does not vanish with n."""
    X, y = data(60, 20)
    net = TrajectoryNet(width=8, tau=2.0, steps=5)
    linear, refits = (cv.cv_trace(net, X, y, method=m) for m in ("analytic", "refit"))
    assert linear.C == pytest.approx(refits.C, rel=0.1)
    assert linear.n_extra_fits == 0 and refits.n_extra_fits == 240

    # Check the slope of all 240 columns, independently of the scalar trace.
    approx, exact = [], []
    for t, held in enumerate(linear.folds):
        train = np.delete(linear.folds, t, axis=0).ravel()
        fit = net.fit(X[train], y[train])
        approx.append(fit.delta(X[held], y[held], np.arange(len(train))))
        changes = []
        for j in range(len(train)):
            keep = np.delete(train, j)
            refit = net.fit(X[keep], y[keep], nominal_size=len(train))
            changes.append(linear.losses[held] - refit.losses(X[held], y[held]))
        exact.append(np.column_stack(changes))
    a, b = np.ravel(approx), np.ravel(exact)
    assert 0.95 < (a @ b) / (b @ b) < 1.05


def test_checks_refit_the_largest_columns_once_per_fold(monkeypatch):
    X, y = data(60, 20)
    base = cv.cv_trace(TrajectoryNet(width=8), X, y)
    calls = []
    original = TrajectoryNet.fit

    def counted(self, X, y, nominal_size=None):
        calls.append((len(y), nominal_size))
        return original(self, X, y, nominal_size)

    monkeypatch.setattr(TrajectoryNet, "fit", counted)
    result = cv.cv_trace(TrajectoryNet(width=8, check_refits=2), X, y, keep_fits=True)
    assert result.C == pytest.approx(base.C)
    assert result.n_extra_fits == 10 and not result.zero_retrain
    for rows, fit, info in zip(
        result.folds, result.fits, result.info["linearization_checks"], strict=True
    ):
        effects = fit.delta(X[rows], y[rows], np.arange(48))
        largest = np.argsort(-np.linalg.norm(effects, axis=0))[:2]
        assert fit.extra_fits == 2 and fit.info == info
        assert info["checked_columns"] == largest.tolist()
        assert info["linearization_correlation"] > 0.99
        assert 0.95 < info["linearization_slope"] < 1.05
    assert calls == [(48, None)] * 5 + [(47, 48)] * 10


def test_bad_linearization_warns_and_refit_paths_keep_their_budget():
    X, y = data(60, 20)
    with pytest.warns(RuntimeWarning, match="linearization"):
        cv.cv_trace(TrajectoryNet(8, tau=10, steps=30, check_refits=2), X, y)
    model = TrajectoryNet(width=2, check_refits=2)
    assert cv.cv_trace(model, X, y, method="subsample", m=2).n_extra_fits == 40
    assert cv.cv_trace(model, X, y, method="refit").n_extra_fits == 240
    for bad in (-1, True, 1.5, 49):
        with pytest.raises(ValueError, match="check_refits"):
            cv.cv_trace(TrajectoryNet(check_refits=bad), X, y)


def test_a_negative_trace_from_a_few_refits_does_not_shorten_the_interval():
    losses, folds = np.random.default_rng(0).random(20), np.arange(20).reshape(5, 4)

    def result(method):
        return cv.CVTraceResult(losses, folds, 1.0, -0.9, np.zeros(20), method=method)

    assert result("subsample").variance() == 1.0
    assert result("subsample").truncation() == "lower"
    assert result("subsample").interval_report().truncated == "lower"
    assert result("subsample").truncation("proved") is None
    assert result("subsample").variance(lower=0.5) == 0.5
    assert result("subsample").variance(clip=False) == pytest.approx(0.1)
    assert result("analytic").variance() == pytest.approx(20**-0.5)


def test_subsample_error_matches_explicit_delete_one_jackknife():
    X, y = data(20, 3)
    folds = np.arange(20).reshape(5, 4)
    model = Ridge(0.5)

    def sample(m):
        return cv.models.subsample_trace(model, X, y, folds, m, rng=3, control_variate=False)

    m, b = 3, 4
    result = sample(m)
    rng = np.random.default_rng(3)
    picks = [rng.choice(rows, m, replace=False) for rows in folds]
    table = np.zeros((20, 20))
    for t, held in enumerate(folds):
        train = np.delete(folds, t, axis=0).ravel()
        fit = model.fit(X[train], y[train])
        effects = fit.delta(X[held], y[held], np.arange(len(train)))
        table[np.ix_(held, train)] = b / (b - 1) * (effects - effects.mean(axis=0))
    products = table * table.T

    def estimate(weights):
        return weights @ products @ weights / len(y)

    weights = np.zeros(20)
    weights[np.ravel(picks)] = b / m
    assert result.C == pytest.approx(estimate(weights))
    variance = 0.0
    for rows in picks:
        estimates = []
        for j in rows:
            reduced = weights.copy()
            reduced[rows] = b / (m - 1)
            reduced[j] = 0
            estimates.append(estimate(reduced))
        variance += (1 - m / b) * (m - 1) * np.var(estimates)
    assert result.info["C_subsample_se"] == pytest.approx(np.sqrt(variance))
    assert "C_subsample_se" not in sample(1).info
    assert sample(b).info["C_subsample_se"] == 0
    controlled = cv.cv_trace(model, X, y, folds=folds, method="subsample", m=m)
    assert controlled.info["C_subsample_se"] == pytest.approx(0, abs=1e-12)


def test_links_refuse_losses_outside_their_range():
    X, y = data(60, 5)
    difference = cv.cv_trace(LossDifference(Ridge(0.4), Ridge(0.5)), X, y)
    logistic = cv.cv_trace(Logistic(0.01, loss="log_loss"), X, y)
    assert difference.losses.min() < 0 and logistic.losses.max() > 1
    logistic.interval_report(link="log")
    difference.interval_report(link="identity")
    for result, link in ((difference, "log"), (difference, "logit"), (logistic, "logit")):
        with pytest.raises(ValueError, match="needs losses"):
            result.interval_report(link=link)


def test_valid_link_domains_include_boundary_observations():
    losses = np.tile([0.0, 1.0], 10)
    result = cv.CVTraceResult(losses, np.arange(20).reshape(5, 4), 0.25, 0, np.zeros(20))
    for link in ("log", "logit"):
        lo, hi = result.interval(link=link)
        assert 0 < lo < 0.5 < hi
        if link == "logit":
            assert hi < 1
