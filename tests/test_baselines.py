"""Reference interval methods, checked against hand-written formulas."""

import numpy as np
import pytest
from scipy.stats import norm, t

import cvtrace as cv
from cvtrace import baselines as B


@pytest.fixture
def table():
    return np.random.default_rng(3).normal(size=(5, 12)) ** 2


def test_table_methods(table):
    K, b = table.shape
    means = table.mean(axis=1)
    z, q = norm.ppf(0.975), t.ppf(0.975, K - 1)
    fold = means.var(ddof=1) / K
    within = table.var(axis=1, ddof=1).mean() / (K * b)
    expected = {
        B.naive_fold_z: z * np.sqrt(fold),
        B.naive_fold_t: q * np.sqrt(fold),
        B.nadeau_bengio_t: q * np.sqrt(means.var(ddof=1) * (1 / K + 1 / (K - 1))),
        B.bayle_within: z * np.sqrt(within),
        B.table_only_worst_case_mu: z * np.sqrt(within * (1 + 1904 / 1081)),
    }
    for method, half in expected.items():
        out = method(table)
        assert out.half_width == pytest.approx(half, rel=1e-12)
        assert out.center == pytest.approx(table.mean())
        assert out.name == method.__name__
    light = B.nadeau_bengio_t(table, inflation=K / (K - 1))
    assert light.half_width == pytest.approx(q * np.sqrt(fold * K / (K - 1)))


@pytest.mark.parametrize("method,fits,kwargs", [
    (B.dietterich_5x2, 10, {}),
    (B.corrected_resampled_t, 25, {"K": 5, "repeats": 5}),
    (B.corrected_resampled_t, 105, {"K": 5, "repeats": 21}),
    (B.bates_nested_cv, 55 * 4, {"K": 10, "repeats": 4}),
    (B.fava_brs, 2 + 2 * 30, {"repeats": 30}),
])
def test_fit_counts_and_disjoint_splits(method, fits, kwargs):
    calls = []

    def evaluate(train, test):
        assert not np.intersect1d(train, test).size
        assert len(np.unique(train)) == len(train)
        calls.append(len(train))
        return np.sin(np.asarray(test, dtype=float))

    out = method(evaluate, 40, rng=1, **kwargs)
    assert len(calls) == fits == out.n_fits
    assert out.half_width > 0 and np.isfinite(out.interval).all()
    assert out.width == pytest.approx(2 * out.half_width)
    again = method(evaluate, 40, rng=1, **kwargs)
    assert again.interval == out.interval  # deterministic given the seed


def test_nested_cv_with_training_independent_losses():
    """If the losses ignore the training set, inner and outer means agree and no bias remains."""
    values = np.random.default_rng(0).normal(size=60) ** 2
    out = B.bates_nested_cv(lambda train, test: values[test], 60, repeats=20)
    assert out.center == pytest.approx(values.mean(), rel=1e-12)
    assert out.half_width == pytest.approx(norm.ppf(0.975) * values.std() / np.sqrt(60), rel=0.02)


def test_evaluator_matches_cross_validation():
    rng = np.random.default_rng(1)
    X, y = rng.normal(size=(40, 6)), rng.normal(size=40)
    evaluate = B.make_evaluator(cv.Ridge(), X, y)
    result = cv.cv_trace(cv.Ridge(), X, y, 5)
    test = np.arange(8, 16)
    losses = evaluate(np.setdiff1d(np.arange(40), test), test)
    assert np.allclose(losses, result.losses[test], atol=1e-13)


def test_divisibility_is_checked():
    with pytest.raises(ValueError, match="multiple"):
        B.fava_brs(lambda a, b: np.zeros(len(b)), 42)
