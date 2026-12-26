"""``size_bar``: one extra fit planned in advance."""

from fractions import Fraction

import numpy as np
import pytest
from sklearn.linear_model import Ridge

from cvtrace import group_units, mu_bound, unit_fit
from cvtrace.size import planned_fit, size_bar, size_envelope


def falling(y, r):
    out = Fraction(1)
    for i in range(r):
        out *= y - i
    return out


@pytest.mark.parametrize("K", [2, 3, 4, 5, 10])
@pytest.mark.parametrize("b", [2, 3, 40, 1000])
def test_envelope_goes_through_the_points_of_the_formula(K, b):
    L, m = (K - 1) * b, (K - 2) * b
    for h in {1, max(1, b // 3), b // 2}:
        for r in range(K):
            x = Fraction(L, h) * (1 - falling(L - h, r) / falling(L, r))
            a = r * falling(m, r - 1) / falling(L - 1, r - 1) if r else 0
            assert size_envelope(float(x), K, b, h) == pytest.approx(float(a), rel=1e-12)
        s = np.linspace(0, 2 * K, 2001)
        k = size_envelope(s, K, b, h)
        assert (np.diff(k) >= -1e-12).all() and (np.diff(k, 2) <= 1e-12).all()
        assert (k <= s + 1e-12).all() and k[-1] == pytest.approx(mu_bound(K, b), rel=1e-12)


def test_envelope_of_five_large_folds():
    assert size_envelope([0, 1, 2, 3, 9], 5, 10**6) == pytest.approx(
        [0, 1, 1.5, 27 / 16, 27 / 16], abs=1e-5)


@pytest.mark.parametrize("n, size, expected", [
    (1000, None, 100), (200, None, 20), (8000, None, 400), (200, 7, 7), (200, 90, 20),
    (4, None, 1)])
def test_the_plan_is_known_before_training(n, size, expected):
    fold = np.random.default_rng(1).permutation(n) % (2 if n == 4 else 5)
    k, left_out, weight = planned_fit(fold, size, seed=3)
    again = planned_fit(fold, size, seed=3)
    assert k == again[0] and np.array_equal(left_out, again[1])
    assert len(np.unique(left_out)) == len(left_out) == expected and (fold[left_out] != k).all()
    assert np.array_equal(np.flatnonzero(weight == 0),
                          np.union1d(np.flatnonzero(fold == k), left_out))


def ridge_losses(X, y):
    def fit(w):
        use = np.asarray(w) > 0
        return (y - Ridge().fit(X[use], y[use]).predict(X)) ** 2

    return fit


@pytest.fixture(scope="module")
def data():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(150, 20))
    return X, X[:, 0] + rng.normal(size=150)


def test_interval_by_hand(data):
    X, y = data
    fold, fit = np.arange(150) % 5, ridge_losses(X, y)
    k, left_out, planned = planned_fit(fold, 10, seed=2)
    held_out = np.zeros(150)
    for j in range(5):
        held_out[fold == j] = fit(fold != j)[fold == j]
    D = np.mean([held_out[fold == j].var(ddof=1) for j in range(5)])
    change = (held_out - fit(planned))[fold == k]
    S = 120 / 10 * change.var(ddof=1)
    for envelope in (True, False):
        bar = size_bar(fit, fold, size=10, seed=2, envelope=envelope)
        extra = float(size_envelope(S / D, 5, 30, 10)) if envelope else S / D
        half = 1.959963984540054 * np.sqrt(D * (1 + extra) / 150)
        assert bar["low"] == pytest.approx(held_out.mean() - half)
        assert bar["high"] == pytest.approx(held_out.mean() + half)
        assert bar["size_ratio"] == pytest.approx(S / D) and bar["models"] == 6
        assert bar["fold"] == k and bar["left_out"] == 10


def test_losses_of_finished_jobs_and_parallel_fits(data):
    X, y = data
    fold, fit = np.arange(150) % 5, ridge_losses(X, y)
    expected = size_bar(fit, fold)
    jobs = [fit(fold != j) for j in range(5)] + [fit(planned_fit(fold)[2])]
    assert size_bar(jobs, fold) == size_bar(np.array(jobs), fold) == expected
    assert size_bar(fit, fold, n_jobs=2) == expected
    with pytest.raises(ValueError, match="6 vectors"):
        size_bar(jobs[:5], fold)


@pytest.mark.parametrize("dtype", [float, bool])
def test_a_fit_may_reuse_its_output_array(data, dtype):
    X, y = data
    fold, losses, out = np.arange(150) % 5, ridge_losses(X, y), np.empty(150, dtype)

    def fit(w):
        return losses(w) > 1 if dtype is bool else losses(w)

    def reused(w):
        out[:] = fit(w)
        return out

    assert size_bar(reused, fold) == size_bar(fit, fold)


def polynomial(z, w):
    """Loss of every row: orders 0, 1 and 2 in the training rows, with variances 1, 9 and 16."""
    use = np.asarray(w) > 0
    size, total = 24, z[use].sum()
    pairs = (total**2 - (z[use] ** 2).sum()) / 2
    return z * (1 + 3 * total / np.sqrt(size) + 4 * pairs / np.sqrt(size * (size - 1) / 2))


def test_the_size_has_the_expected_value_and_the_variance_is_not_too_small():
    """30 rows, five folds.  The average fitted risk is zero, so n times the variance is D + C."""
    fold, h, runs = np.arange(30) % 5, 3, 4000
    rng = np.random.default_rng(0)
    found = np.empty((runs, 3))
    for r in range(runs):
        z = rng.choice([-1.0, 1.0], 30)
        bar = size_bar(lambda w, z=z: polynomial(z, w), fold, size=h, seed=r, envelope=False)
        D = 30 * (bar["conventional_half"] / 1.959963984540054) ** 2
        found[r] = D, bar["size_ratio"] * D, 30 * bar["estimate"] ** 2
    D, S, V = found.mean(axis=0)
    error = found.std(axis=0) / np.sqrt(runs)
    reading = 24 / h * (1 - 21 * 20 / (24 * 23))  # what two rows that act together count
    assert abs(D - 26) < 4 * error[0]
    assert abs(S - (9 + reading * 16)) < 4 * error[1]
    assert V < D + S and abs(V - (1 + 2 * 9 + (1 + 2 * 18 / 23) * 16)) < 4 * error[2]


def test_groups(data):
    X, y = data
    unit, fold = group_units(np.arange(150) // 3), np.arange(50) % 5
    k, left_out, weight = planned_fit(fold)
    fit = unit_fit(ridge_losses(X, y), unit, fold)
    jobs = [fit(fold != j) for j in range(5)] + [fit(weight)]
    assert size_bar(jobs, fold)["half"] == pytest.approx(size_bar(fit, fold)["half"])


def test_equal_losses():
    fold = np.arange(150) % 5
    right = size_bar(lambda w: np.zeros(150, dtype=bool), fold)
    assert right["branch"] == "zero_bridge" and right["low"] == 0 < right["high"]
    with pytest.warns(RuntimeWarning, match="width zero"):
        assert size_bar(lambda w: np.zeros(150), fold)["branch"] == "undetermined"


@pytest.mark.parametrize("change, words", [
    (dict(fold=np.arange(12) % 5), "one size"), (dict(fold=np.zeros(12)), "integer label"),
    (dict(size=0), "size"), (dict(level=2), "level"), (dict(envelope=1), "envelope"),
    (dict(fit=lambda w: np.zeros(3)), "one finite loss"),
    (dict(fit=lambda w: np.full(12, np.nan)), "one finite loss"),
])
def test_errors(change, words):
    options = dict(fit=lambda w: np.arange(12.0), fold=np.arange(12) % 3) | change
    with pytest.raises(ValueError, match=words):
        size_bar(**options)
