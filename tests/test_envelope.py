"""``method="envelope"``: the definition, recorded half widths, the ends, and the default."""

import csv
from math import inf, isnan, sqrt
from pathlib import Path

import numpy as np
import pytest
from scipy.stats import norm
from sklearn.linear_model import Ridge
from sklearn.tree import DecisionTreeRegressor

from cvtrace import mu_bound, planned_fold, swap_bar
from cvtrace.onefit import _interval, onefit_bar
from cvtrace.swap import swap_envelope

Z = norm.isf((1 - 0.95) / 2)
EVEN = [(2, 4), (2, 10), (3, 6), (3, 12), (4, 8), (5, 10), (5, 40), (10, 20), (10, 50)]
#: rows ``K, b, D, G`` and ``2.05 sqrt(D (1 + envelope) / (K b))`` from a separate program, which
#: builds the concave hull of all points
RECORDED = Path(__file__).with_name("frozen") / "envelope_half_widths.csv"


def folds_of(K, b, seed=0):
    """Random folds and one more fold that takes ``b / K`` rows from each of them."""
    fold = np.random.default_rng(seed).permutation(np.arange(K * b) % K)
    new = np.full(K * b, -1)
    new[planned_fold(fold, seed=seed)] = 0
    return np.stack([fold, new])


def losses_with(D, G, folds, seed=0):
    """Losses for which the reading is ``D`` and ``G``; the folds have different shares in both."""
    rng, K = np.random.default_rng(seed), folds.max() + 1
    old, change = rng.normal(size=(2, folds.shape[1]))
    share = rng.uniform(0.5, 1.5, size=(2, K))
    share *= K / share.sum(axis=1, keepdims=True)
    for k in range(K):
        own, cell = folds[0] == k, (folds[0] == k) & (folds[1] == 0)
        old[own] *= sqrt(D * share[0, k] / old[own].var(ddof=1))
        change[cell] *= sqrt(2 * G * share[1, k] / change[cell].var(ddof=1))
    return np.stack([old, old + change])


def halves(losses, folds, method="envelope"):
    """Half the length from both functions, for the critical value 1."""
    one = _interval(losses[0], folds[0], losses[1], folds[1], 1.0, method)["half"]
    return one, swap_bar(losses, folds, method=method)["half"] / Z


# -------------------------------------------------------------------------------- the function
@pytest.mark.parametrize("K, b", [(2, 2), (2, 6), (3, 3), (3, 9), (4, 8), (5, 10), (7, 7)])
def test_the_function_is_the_maximum_in_its_definition(K, b):
    """Two weights are enough for the maximum, since the weights obey two conditions."""
    L, m, a, u = (K - 1) * b, (K - 2) * b, [0.0], [1.0]
    shared = 1.0
    for r in range(1, L + 1):
        u.append(u[-1] * max(m + b // K - r + 1, 0) / (L - r + 1))
        a.append(r * shared)
        shared *= max(m - r + 1, 0) / max(L - r, 1)
    a, u = np.array(a), np.array(u)
    for alike in np.linspace(0, 1, 41):
        best = a[u >= alike].max()
        for i in np.flatnonzero(u > alike):
            for j in np.flatnonzero(u < alike):
                p = (alike - u[j]) / (u[i] - u[j])
                best = max(best, p * a[i] + (1 - p) * a[j])
        assert swap_envelope(alike, K, b) == pytest.approx(best, rel=1e-12, abs=1e-12)


@pytest.mark.parametrize("K", [3, 4, 5, 10, 20])
def test_the_limit_of_many_rows(K):
    """The largest value for a reading ``v`` is then linear between two orders.  The function is the
    largest value for all readings from ``v`` on, so it stays level where that one falls."""
    q, x, order = (K - 2) / (K - 1), 1 - 1 / K, np.arange(3 * K)
    target = order * q ** (order - 1.0)
    j = np.argmax(target / x**order)
    v = np.linspace(x**j, 1, 2001)
    r = np.minimum((np.log(v) / np.log(x) + 1e-9).astype(int), j - 1)  # x**(r + 1) <= v <= x**r
    share = (v - x ** (r + 1)) / (x**r - x ** (r + 1))
    line = share * target[r] + (1 - share) * target[r + 1]
    level = np.maximum.accumulate(line[::-1])[::-1]
    assert swap_envelope(v, K, K * 10**6) == pytest.approx(level, rel=1e-5, abs=1e-5)
    assert swap_envelope(0, K, K * 10**6) == pytest.approx(level[0], rel=1e-5)


@pytest.mark.parametrize("K, b", [*EVEN, (10, 200), (20, 1000)])
def test_the_ends_of_the_function(K, b):
    assert swap_envelope([1, 2], K, b).tolist() == [0, 0]
    assert swap_envelope([0, -1], K, b) == pytest.approx(mu_bound(K, b), rel=1e-12)
    alike = np.linspace(1 - 1 / K, 1, 9)
    assert swap_envelope(alike, K, b) == pytest.approx(K * (1 - alike), rel=1e-12, abs=1e-12)
    assert np.shape(swap_envelope(0.5, K, b)) == ()
    assert (np.diff(swap_envelope(np.linspace(0, 1, 501), K, b)) <= 1e-12).all()


def test_a_fold_size_that_the_number_of_folds_does_not_divide():
    with pytest.raises(ValueError, match="multiple of K.*got b = 11 and K = 5"):
        swap_envelope(0.5, 5, 11)
    with pytest.raises(ValueError, match="K must be at least 2"):
        swap_envelope(0.5, 1, 10)


# -------------------------------------------------------------------------------- the intervals
def test_recorded_half_widths():
    with RECORDED.open(encoding="utf-8", newline="") as file:
        rows = [tuple(map(float, row.values())) for row in csv.DictReader(file)]
    assert len(rows) == 78
    for i, (K, b, D, G, half) in enumerate(rows):
        K, b = int(K), int(b)
        value = 2.05 * sqrt(D * (1 + swap_envelope(1 - G / D, K, b)) / (K * b))
        assert value == pytest.approx(half, rel=1e-12)
        folds = folds_of(K, b, seed=i)
        for found in halves(losses_with(D, G, folds, seed=i), folds):
            assert 2.05 * found == pytest.approx(half, rel=1e-12)


@pytest.mark.filterwarnings("ignore:.*width zero:RuntimeWarning")
@pytest.mark.parametrize("K, b", EVEN)
def test_never_longer_than_the_bound(K, b):
    """Without any tolerance, also for tied losses; and the number is that of ``"curve"``."""
    rng, shorter = np.random.default_rng(K * b), 0
    for seed in range(12):
        for old, change in (rng.normal(size=(2, K * b)), rng.standard_t(2, size=(2, K * b)),
                            rng.integers(-1, 2, size=(2, K * b))):
            folds = folds_of(K, b, seed)
            losses = np.stack([old, old + rng.choice([0.1, 0.5, 1, 3]) * change])
            found, bound = halves(losses, folds), halves(losses, folds, "bound")
            assert found[0] <= bound[0] and found[1] <= bound[1]
            assert found == pytest.approx([swap_bar(losses, folds, method="curve")["half"] / Z] * 2,
                                          rel=1e-12)
            shorter += found[0] < 0.999 * bound[0]
    assert shorter > 5


@pytest.mark.parametrize("K, b", [*EVEN, (10, 200)])
def test_how_short_a_single_reading_can_be(K, b):
    """What is proved for every sample, for the numbers that the function gives.

    With ``D`` and ``G`` on average, and ``y D`` and ``x G`` in the sample, the variance is at least
    ``y - lam max(y - x, 0)`` times its value at ``D`` and ``G``, for ``lam = mu / (1 + mu)``."""
    change = np.r_[0, np.geomspace(1e-3, 3, 400)]  # G / D: in the sample, and on average
    value = 1 + swap_envelope(1 - change, K, b)
    share, lam = change[:, None] / change[1:], mu_bound(K, b) / (1 + mu_bound(K, b))
    least = 1 - lam * np.maximum(1 - share, 0)  # share is x / y
    assert (value[:, None] / value[1:] >= least - 1e-12).all()
    assert (least >= np.minimum(share, 1)).all()


@pytest.mark.parametrize("K, b", [(2, 10), (5, 20), (10, 20)])
def test_no_change_and_changes_as_large_as_the_losses(K, b):
    folds, D = folds_of(K, b), 1.7
    for G, factor in ((0.0, 1), (D, 1 + mu_bound(K, b)), (3 * D, 1 + mu_bound(K, b))):
        losses = losses_with(D, G, folds)
        assert halves(losses, folds) == pytest.approx([sqrt(D * factor / (K * b))] * 2, rel=1e-12)
    bar = swap_bar(losses, folds, method="envelope")
    assert [bar["ratio"], bar["size_ratio"]] == pytest.approx([mu_bound(K, b), 3 * K])
    assert (bar["method"], bar["why"], bar["df"]) == ("envelope", "as asked for", inf)
    assert bar["half"] < bar["safe_half"] == swap_bar(losses, folds, method="bound")["half"]


def test_losses_that_are_equal_within_every_fold():
    """The variance is a multiple of ``D``, so the length is zero, also if the new model differs."""
    folds = folds_of(5, 10)
    same, moved = 1.0 * folds[0], np.random.default_rng(0).normal(size=50)
    for new, words in ((same, "and did not change, so"), (moved, "every fold, so")):
        with pytest.warns(RuntimeWarning, match=f"{words} the interval has width zero"):
            assert _interval(same, folds[0], new, folds[1], 2.05, "envelope")["half"] == 0
        with pytest.warns(RuntimeWarning, match="width zero"):
            bar = swap_bar(np.stack([same, new]), folds, method="envelope")
        assert (bar["half"], bar["branch"]) == (0, "undetermined")
    assert min(halves(np.stack([same, moved]), folds, "bound")) > 0


def test_almost_equal_losses_with_a_known_range():
    """:func:`swap_bar` then takes a bound for small samples, the same for all methods."""
    folds, losses = folds_of(5, 20), np.zeros((2, 100), dtype=bool)
    losses[:, 7] = True
    bar, bound = (swap_bar(losses, folds, method=m) for m in ("envelope", "bound"))
    assert bar["branch"] == bound["branch"] == "zero_bridge"
    assert (bar["low"], bar["high"]) == (bound["low"], bound["high"])


def test_other_splits_are_an_error():
    def refused(folds, words):
        losses = np.random.default_rng(0).normal(size=np.shape(folds))
        with pytest.raises(ValueError, match=f"'envelope' is not possible: .*{words}"):
            swap_bar(losses, folds, method="envelope")

    even = folds_of(5, 20)
    refused(folds_of(5, 11), "b = 11 rows and K is 5")  # 5 does not divide 11
    refused(np.stack([np.repeat(np.arange(5), 5), np.tile([0, -1, -1, -1, -1], 5)]),
            "two or more, .* b = 5 rows")
    refused(np.c_[even, [[-1, -1], [-1, -1]]], "no row may train every model")
    refused(np.stack([even[0], np.where(np.arange(100) < 22, 0, -1)]), "same number of rows")
    uneven = np.full(100, -1)
    uneven[[*np.flatnonzero(even[0] == 0)[:10], *np.flatnonzero(even[0] == 1)[:10]]] = 0
    refused(np.stack([even[0], uneven]), "4 rows from every fold")
    uneven = even[1].copy()
    uneven[np.flatnonzero((even[0] == 0) & (even[1] == 0))[0]] = -1
    uneven[np.flatnonzero((even[0] == 1) & (even[1] != 0))[0]] = 0
    refused(np.stack([even[0], uneven]), "4 rows from every fold")  # 3, 5, 4, 4 and 4
    refused(np.stack([even[0], even[0][::-1]]), "one round of folds and one new fold")
    refused(np.stack([even[0], even[0], even[1]]), "one fit for each")  # two runs of the same folds
    refused(np.stack([even[0] != k for k in range(5)] + [even[1] != 0]), "one round")


# ------------------------------------------------------------------------------------ onefit_bar
def test_onefit_bar_passes_it_on():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(200, 4))
    y, models = X[:, 0] + rng.normal(size=200), (DecisionTreeRegressor(), Ridge())
    usual, bar = onefit_bar(*models, X, y), onefit_bar(*models, X, y, method="envelope")
    assert list(bar) == list(usual) and usual == onefit_bar(*models, X, y, method="bound")
    assert all(bar[name] == usual[name] for name in bar if name not in ("low", "high", "half"))
    D, G = bar["within"], bar["reading"] / 5
    assert bar["half"] == pytest.approx(
        2.05 * sqrt(D * (1 + swap_envelope(1 - G / D, 5, 40)) / 200), rel=1e-12)
    assert bar["half"] < 0.99 * usual["half"]
    assert bar["low"] == bar["estimate"] - bar["half"]
    assert bar["high"] == bar["estimate"] + bar["half"]


@pytest.mark.parametrize("rows", [55, 203, 25])
def test_onefit_bar_refuses_the_number_of_rows_before_any_fit(rows):
    def never(X, y):
        raise AssertionError("a model was trained")

    X, y = np.zeros((rows, 1)), np.arange(1.0 * rows)
    with pytest.raises(ValueError, match=rf"multiple of cv\*\*2 = 25, .* there are {rows}"):
        onefit_bar(never, never, X, y, method="envelope")
    with pytest.raises(ValueError, match="method must be 'bound' or 'envelope', not 'curve'"):
        onefit_bar(never, never, X, y, method="curve")


# ----------------------------------------------------------------------------------- the default
def test_the_default_gives_the_same_bits_as_before():
    """Recorded before the option existed.  Two folds of eight whole numbers: all sums are exact, so
    that the numbers do not depend on the processor or on the versions of the libraries."""
    before = {"onefit": [20.85062039706769, 17.378149071817038, 13.341851948951252,
                         12.090004264887584, 17.139836060760096, 24.933822817814658,
                         12.57505699837459, 13.423781863356314],
              "swap": [1.5021066555880462, 1.4705694151456792, 1.4837913952985122,
                       1.4881726170358192, 1.4164478122267354, 1.5184872641640996,
                       1.4356224798887434, 1.4464653140541965]}  # half the length by seed
    y = np.array([3, -1, 4, 1, -5, 9, 2, -6, 5, 3, -5, 8, 9, -7, 9, 3.0])

    def mean(X, y):
        return lambda new: np.full(len(new), y.mean())

    def zero(X, y):
        return lambda new: np.zeros(len(new))

    bars = [onefit_bar(mean, zero, np.arange(16)[:, None], y, cv=2, random_state=seed,
                       scoring="neg_mean_squared_error") for seed in range(8)]
    assert [bar["half"] for bar in bars] == before["onefit"]
    assert bars[1] == {
        "estimate": -1.671875, "low": -19.050024071817038, "high": 15.706274071817038,
        "half": 17.378149071817038, "within": 750.6774553571428, "reading": 399.1145833333333,
        "critical": 2.05, "extra_fits": 2, "balanced": True}

    fold, bars = np.arange(16) % 2, []
    losses = np.stack([y, y + [1, 0, -2, 3, 0, 1, 1, -1, 4, 0, 2, -3, 1, 0, -1, 2]])
    for seed in range(8):
        new = np.full(16, -1)
        new[planned_fold(fold, seed=seed)] = 0
        bars.append(swap_bar(losses, np.stack([fold, new])))
    assert [bar["half"] for bar in bars] == [half * Z for half in before["swap"]]
    bar, half = bars[1], 1.4705694151456792 * Z
    assert isnan(bar.pop("noise_sd"))
    assert bar == {
        "estimate": 2.0, "low": 2.0 - half, "high": 2.0 + half, "half": half, "safe_half": half,
        "conventional_half": 1.4062996022997987 * Z, "method": "bound",
        "why": "one round and a new fold do not show what the usual bar leaves out, so this is an "
               "upper bound",
        "ratio": 0.09349134687735128, "size_ratio": 0.09349134687735138, "limit": 2.0,
        "df": inf, "rounds": 1, "seed_noise": 0.0, "more_rounds": "", "branch": "studentized"}
