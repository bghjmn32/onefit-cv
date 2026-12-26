"""Runs with the same folds and other seeds: averaged first, then read, see ``cvtrace.swap_bar``."""

import json
import warnings
from itertools import product
from math import comb, nan, sqrt

import numpy as np
import pytest
from sklearn.base import BaseEstimator, RegressorMixin
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.model_selection import KFold, RepeatedKFold, ShuffleSplit
from sklearn.neural_network import MLPRegressor

import cvtrace.swap
from cvtrace import audit, compare, cross_val_ci, mu_bound, swap_bar
from cvtrace.cli import main

Z = 1.959963984540054


def even(K, a, R):
    """``R`` sets of folds; every two folds of different ones share ``a`` rows."""
    column, line = np.divmod(np.arange(K * K * a) // a, K)
    return np.stack([column] + [(line + r * column) % K for r in range(R - 1)])


def noisy(folds, seed=0, noise=0.5):
    """Losses with a part of the row, one of the model and one of its seed."""
    rng = np.random.default_rng(seed)
    row, out = rng.normal(size=folds.shape[1]), np.zeros(folds.shape)
    for line, fold in zip(out, folds, strict=True):
        line[:] = row + rng.normal(size=fold.max() + 1)[fold] + noise * rng.normal(size=len(row))
    return out


def within(loss, fold):
    return np.mean([loss[fold == k].var(ddof=1) for k in range(fold.max() + 1)])


def variance(bar, n):
    return n * (bar["half"] / Z) ** 2


# ------------------------------------------------------------------------------ all runs the same
def test_several_seeds_of_one_set_of_folds():
    """The bar of the theorem, written out: D + mu (D - W / T) for the average of T runs."""
    fold, K, b = np.arange(200) % 5, 5, 40
    folds = np.stack([fold, 4 - fold, fold])  # the names of the folds do not matter
    losses = noisy(folds)
    average, mu = losses.mean(axis=0), mu_bound(K, b)
    D = within(average, fold)
    W = np.mean([within(losses[s] - losses[t], fold) for s, t in ((0, 1), (0, 2), (1, 2))]) / 2
    bar = swap_bar(losses, folds, own_seeds=True)
    assert variance(bar, 200) == pytest.approx(D + mu * (D - W / 3))
    assert bar["seed_noise"] == pytest.approx(W) and bar["half"] == bar["safe_half"]
    assert bar["estimate"] == pytest.approx(losses.mean()) and bar["rounds"] == 3
    assert bar["conventional_half"] == pytest.approx(Z * sqrt(D / 200))
    assert bar["limit"] == pytest.approx(1 + mu) and bar["method"] == "bound"
    assert "all 3 runs have the same folds" in bar["why"] and "400 rows" in bar["why"]
    assert bar["more_rounds"] == ""


def test_nothing_is_subtracted_unless_the_user_says_so():
    """With one seed for all folds of a run the shorter bar would be wrong."""
    folds = np.stack([np.arange(200) % 5] * 2)
    losses = noisy(folds)
    bar = swap_bar(losses, folds)
    D = within(losses.mean(axis=0), folds[0])
    assert variance(bar, 200) == pytest.approx(D * (1 + mu_bound(5, 40)))
    assert bar["seed_noise"] == 0 and "own_seeds=True gives a shorter" in bar["why"]
    assert swap_bar(losses, folds, own_seeds=True)["half"] < bar["half"]


def test_one_fold_once_more():
    fold = np.arange(200) % 5
    folds = np.stack([fold, np.where(fold == 3, 0, -1)])
    losses = noisy(np.stack([fold, fold]))
    change = (losses[0] - losses[1])[fold == 3]
    losses[1, fold != 3] = nan
    bar, D = swap_bar(losses, folds, own_seeds=True), within(losses[0], fold)
    assert bar["seed_noise"] == pytest.approx(change.var(ddof=1) / 2)
    assert variance(bar, 200) == pytest.approx(D + mu_bound(5, 40) * (D - bar["seed_noise"]))
    assert bar["estimate"] == pytest.approx(losses[0].mean()) and bar["rounds"] == 1
    assert "one run does not show" in bar["why"] and "40 rows" in bar["why"]
    # 20 rows with a second seed are too few for the factor 1.7 of five folds
    few = swap_bar(losses[:, :100], folds[:, :100], own_seeds=True)
    assert few["seed_noise"] == 0 and "20 rows with a second seed are too few" in few["why"]
    with pytest.raises(ValueError, match="not possible: one run"):
        swap_bar(losses, folds, method="read")


def test_learners_without_randomness_gain_nothing():
    folds = np.stack([np.arange(200) % 5] * 2)
    losses = noisy(folds)
    losses[1] = losses[0]
    bar = swap_bar(losses, folds, own_seeds=True)
    assert bar["ratio"] == pytest.approx(mu_bound(5, 40)) and bar["seed_noise"] == 0


# ------------------------------------------------------------------- several sets of folds as well
@pytest.mark.parametrize("R, times", [(5, (2, 2, 2, 2, 2)), (3, (2, 1, 3)), (5, (1, 3, 1, 1, 2))])
def test_the_formulas_for_even_folds(R, times):
    """Average, then D + K/R (G - W') + (1 - 1/R) (max(M, 0) - G), or the bound, written out."""
    K, a = 5, 40
    sets = even(K, a, R)
    folds, n = np.repeat(sets, times, axis=0), K * K * a
    react = np.random.default_rng(0).normal(scale=0.7, size=(R, n))  # to the training rows
    losses, first = noisy(folds) + np.repeat(react, times, axis=0), np.cumsum((0, *times))
    e = np.stack([losses[i:j].mean(axis=0) for i, j in zip(first[:-1], first[1:], strict=True)])
    w, pairs = np.array(times) / sum(times), [(r, s) for r in range(R) for s in range(r)]
    square = [(within(losses[i] - losses[j], folds[i]) / 2) for i in range(len(folds))
              for j in range(i) if np.array_equal(folds[i], folds[j])]
    W, D = np.mean(square), np.array([within(x, fold) for x, fold in zip(e, sets, strict=True)])
    q = np.array([w[r] * w[s] for r, s in pairs]) / sum(w[r] * w[s] for r, s in pairs)
    G, H = np.zeros(len(pairs)), np.zeros(len(pairs))
    for i, (r, s) in enumerate(pairs):
        table = np.stack([(e[r] - e[s])[(sets[r] == k) & (sets[s] == j)]
                          for k, j in product(range(K), repeat=2)]).reshape(K, K, a)
        mean = table.mean(axis=2)
        rest = mean - mean.mean(axis=0) - mean.mean(axis=1)[:, None] + mean.mean()
        G[i], H[i] = table.var(axis=2, ddof=1).mean() / 2, a * np.sum(rest**2) / (K - 1) ** 2 / 2
    once, base = np.sum(w**2), w @ D
    share = q @ [(1 / times[r] + 1 / times[s]) / 2 for r, s in pairs]  # of W in the averages
    enough = {"read": True, "bound": 8 * ((K - 1) * R + 1) ** 2 <= n * (sum(times) - R)}
    for method in ("read", "bound") if R == 5 else ("bound",):
        bar = swap_bar(losses, folds, method=method, own_seeds=True)
        assert bar["seed_noise"] == pytest.approx(W * enough[method])
        left = max(q @ G - share * bar["seed_noise"], 0)
        lines = max((K - 1) ** 2 * (q @ (G - H)), 0) if method == "read" else (K - 1) * left
        expected = base + once * K * left + (1 - once) * (lines - q @ G)
        assert variance(bar, n) == pytest.approx(expected) and left > 0
    bar = swap_bar(losses, folds, own_seeds=True)
    assert bar["method"] == ("read" if R == 5 else "bound") and f"{R} different" in bar["why"]
    assert "is subtracted" in bar["why"] and enough["bound"] == (times != (1, 3, 1, 1, 2))
    assert bar["estimate"] == pytest.approx(losses.mean()) and bar["rounds"] == sum(times)


def test_averages_of_runs_are_read_as_one_round():
    """Without the claim about the seeds the result is that of the table of averages."""
    folds, rng = np.repeat(even(5, 8, 5), 2, axis=0), np.random.default_rng(0)
    losses, order = noisy(folds), rng.permutation(10)
    both = swap_bar(losses[order], folds[order])
    alone = swap_bar((losses[::2] + losses[1::2]) / 2, folds[::2])
    for key in ("estimate", "half", "safe_half", "conventional_half", "limit", "noise_sd"):
        assert both[key] == pytest.approx(alone[key])
    models = np.concatenate([fold != np.arange(5)[:, None] for fold in folds])  # one line per model
    table = np.where(models, nan, np.repeat(losses, 5, axis=0))
    assert swap_bar(table, models)["half"] == pytest.approx(both["half"])


def test_random_splits_with_two_seeds():
    X, trained = np.zeros((100, 1)), np.ones((25, 100), dtype=bool)
    for t, (_, test) in enumerate(ShuffleSplit(25, test_size=0.2, random_state=0).split(X)):
        trained[t, test] = False
    rng, twice = np.random.default_rng(0), np.concatenate([trained, trained])
    losses = np.where(twice, nan, rng.normal(size=100) + rng.normal(size=(50, 100)))
    average = np.where(trained, nan, (losses[:25] + losses[25:]) / 2)
    both, alone = swap_bar(losses, twice), swap_bar(average, trained)
    assert both["half"] == pytest.approx(alone["half"]) and both["method"] == "read"
    assert "25 random splits" in both["why"] and both["rounds"] == pytest.approx(
        2 * alone["rounds"])
    some = swap_bar(losses[:30], twice[:30])
    assert some["method"] == "bound" and "more seeds than others" in some["why"]
    assert some["estimate"] == pytest.approx(np.nanmean(losses[:30]))


# --------------------------------------------------------------------- all data sets and all seeds
@pytest.mark.parametrize("K, b, sets, runs, again, method", [
    (3, 2, 1, 1, True, "auto"), (2, 2, 1, 3, False, "auto"), (2, 3, 1, 2, False, "auto"),
    (2, 4, 2, 1, True, "auto"), (2, 4, 2, 1, True, "bound")])
def test_never_too_short_on_average(monkeypatch, K, b, sets, runs, again, method):
    """Rows that are fair signs and one fair coin per fit: the mean of the squared bar is at least
    the variance of the score, over every data set and every outcome of the coins, for a learner
    that does anything with its training rows and its coin."""
    monkeypatch.setattr(cvtrace.swap, "SEED_ROWS", 0)
    rng, n = np.random.default_rng(K * b + runs), K * b
    folds = np.arange(n)[None] // b if sets == 1 else np.array(
        [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 0, 0, 1, 1]])
    table = np.repeat(folds, runs, axis=0)
    if again:
        table = np.concatenate([table, np.where(folds[:1] == 0, 0, -1)])
    fits = [(r, k) for r, fold in enumerate(table) for k in range(fold.max() + 1)]
    # what a model does to a row with value 1, by the number of ones it was trained on and its coin
    rule, risk = rng.normal(size=(n + 1, 2)), rng.normal(size=(n + 1, 2))
    found = truth = 0.0
    # both only depend on the number of ones in every cell, so one data set stands for many
    cells = np.unique(folds, axis=1, return_inverse=True)[1].reshape(-1)
    size = np.bincount(cells)
    for ones in product(*(range(s + 1) for s in size)):
        values = np.concatenate([np.arange(s) < k for s, k in zip(size, ones, strict=True)])[
            np.argsort(np.argsort(cells, kind="stable"), kind="stable")]
        sign, weight = 2.0 * values - 1, np.prod([comb(s, k) for s, k in zip(size, ones,
                                                                          strict=True)])
        for coins in product((0, 1), repeat=len(fits)):
            losses, error = np.full(table.shape, nan), 0.0
            for (r, k), coin in zip(fits, coins, strict=True):
                test = table[r] == k
                seen = int(values[~test].sum())
                losses[r, test] = rule[seen, coin] * sign[test] + risk[seen, coin]
                if r < len(folds) * runs:
                    error += rule[seen, coin] * sign[test].sum()
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", RuntimeWarning)  # equal losses in every fold
                bar = swap_bar(losses, table, method=method, own_seeds=True)
            found += weight * variance(bar, n)
            truth += weight * error**2 / (n * (len(folds) * runs) ** 2)
    assert found >= truth * (1 - 1e-12) and truth > 0


# -------------------------------------------------------------------------------- the front layer
@pytest.fixture(scope="module")
def data():
    rng = np.random.default_rng(1)
    X = rng.normal(size=(200, 5))
    return X, X[:, 0] + rng.normal(size=200)


class Guess(RegressorMixin, BaseEstimator):
    """The mean of the target, plus noise that depends on the seed and the row."""

    seeds = []

    def __init__(self, random_state=None):
        self.random_state = random_state

    def fit(self, X, y):
        self.seeds.append(self.random_state)
        self.mean_, self.weight_ = y.mean(), np.random.default_rng(self.random_state).normal(
            scale=0.2, size=X.shape[1])
        return self

    def predict(self, X):
        return self.mean_ + X @ self.weight_


@pytest.mark.parametrize("rows, jobs", [(200, None), (198, 2)])
def test_one_extra_fit_with_a_new_seed(data, rows, jobs):
    X, y = data[0][:rows], data[1][:rows]
    options = dict(scoring="mean_squared_error", random_state=30)
    result = cross_val_ci(Guess(), X, y, extra_fits="seed", n_jobs=jobs, **options)
    assert (result.method, result.extra_fits, result.fold_fits) == ("new_seed", 1, 5)
    folds, losses = np.stack([result.folds, np.where(result.folds == 0, 0, -1)]), np.full(
        (2, rows), nan)
    for seed, (r, k) in enumerate([*((0, k) for k in range(5)), (1, 0)], start=30):
        test = folds[r] == k
        model = Guess(seed).fit(X[~test], y[~test])
        losses[r, test] = (y[test] - model.predict(X[test])) ** 2
    bar = swap_bar(losses, folds, own_seeds=True)
    assert result.interval == pytest.approx((bar["low"], bar["high"])) and bar["seed_noise"] > 0
    assert "a fold once more with a new seed" in str(result) and "is subtracted" in str(result)
    assert not result.longest and "up to about" in str(result)


def test_extra_fits_seed_gives_every_fit_its_own(data):
    Guess.seeds.clear()
    cross_val_ci(Guess(), *data, extra_fits="seed", random_state=20)
    cross_val_ci(Guess(random_state=7), *data, extra_fits="seed", random_state=20)
    assert Guess.seeds == [*range(20, 26), *[7] * 6]
    fixed = cross_val_ci(Guess(random_state=7), *data, extra_fits="seed")
    assert fixed.longest and "did not change the losses" in str(fixed)


def test_several_runs_of_the_same_folds(data):
    folds = list(KFold(5, shuffle=True, random_state=0).split(data[0]))
    result = cross_val_ci(Guess(), *data, cv=folds * 3, scoring="mean_squared_error")
    assert (result.method, result.extra_fits, result.fold_fits, result.rounds) == (
        "new_seed", 0, 15, 3)
    assert "all 3 runs have the same folds" in str(result) and "none extra" in str(result)
    both = cross_val_ci(Guess(), *data, cv=folds * 2 + list(
        KFold(5, shuffle=True, random_state=1).split(data[0])), scoring="mean_squared_error")
    assert both.method == "repeats" and "2 different rounds" in str(both)


def test_a_comparison_and_groups(data):
    X, y = data
    result = compare(Guess(), Ridge(), X, y, scoring="mean_squared_error", extra_fits="seed")
    assert result.extra_fits == 2 and result.method == "new_seed"
    grouped = cross_val_ci(Guess(), X, y, groups=np.arange(200) // 2, extra_fits="seed",
                           scoring="mean_squared_error")
    assert grouped.n_groups == 100 and grouped.method == "new_seed"
    assert "20 rows with a second seed are too few" in str(grouped) and grouped.longest
    with pytest.raises(ValueError, match="extra_fits='seed' is not available"):
        cross_val_ci(LogisticRegression(), X, y > 0, scoring="roc_auc", extra_fits="seed")
    with pytest.raises(ValueError, match="'seed'"):
        cross_val_ci(Ridge(), X, y, extra_fits="seeds")


def test_a_file_with_several_seeds(tmp_path, capsys):
    fold = np.arange(200) % 5
    losses = noisy(np.stack([fold] * 3))
    table = {"id": np.tile(np.arange(200), 3), "repeat": np.repeat(np.arange(3), 200),
             "fold": np.tile(fold, 3), "loss": losses.ravel()}
    for own in (False, True):
        report = audit(table, own_seeds=own)
        bar = swap_bar(losses, np.stack([fold] * 3), own_seeds=own)
        assert report.interval == pytest.approx((bar["low"], bar["high"]))
        assert report.usual_high - report.score == pytest.approx(bar["conventional_half"])
        assert report.method == "new_seed" and report.rounds == 3 and report.more_rounds == ""
    path = tmp_path / "runs.csv"
    path.write_text("id,repeat,fold,loss\n" + "\n".join(
        ",".join(map(str, line)) for line in zip(*(table[name].tolist() for name in table),
                                                 strict=True)))
    assert main(["audit", str(path)]) == 0
    assert "--own-seeds gives a shorter interval" in capsys.readouterr().out
    assert main(["audit", str(path), "--own-seeds", "--json"]) == 0
    found = json.loads(capsys.readouterr().out)
    assert found["high"] == pytest.approx(report.high) and found["method"] == "new_seed"


def test_a_training_script(data):
    network_ci = pytest.importorskip("cvtrace.torch").cross_val_ci
    y, seeds = data[1], []

    def train(rows, seed):
        seeds.append(seed)
        guess = y[rows].mean() + np.random.default_rng(seed).normal(scale=0.7, size=len(y))
        return lambda at: (y[at] - guess[at]) ** 2

    result = network_ci(train, 200, extra_fits="seed", seed=3)
    assert len(set(seeds)) == 6 and (result.method, result.extra_fits) == ("new_seed", 1)
    folds = np.stack([result.folds, np.where(result.folds == 0, 0, -1)])
    losses = np.full((2, 200), nan)
    for seed, (r, k) in zip(list(seeds), [*((0, k) for k in range(5)), (1, 0)], strict=True):
        losses[r, folds[r] == k] = train(np.flatnonzero(folds[r] != k), seed)(folds[r] == k)
    bar = swap_bar(losses, folds, own_seeds=True)
    assert result.interval == pytest.approx((bar["low"], bar["high"])) and bar["seed_noise"] > 0
    assert "is subtracted" in str(result)
    fixed = network_ci(lambda rows, seed: train(rows, 0), 200, extra_fits="seed")
    assert "does train_fn use the seed" in str(fixed) and fixed.widening == pytest.approx(
        sqrt(1 + mu_bound(5, 40)))
    with pytest.raises(ValueError, match="'seed'"):
        network_ci(train, 200, extra_fits="seeds")


def test_networks_really_differ_by_their_seed(data):
    net = MLPRegressor(hidden_layer_sizes=(8,), max_iter=80, learning_rate_init=0.05)
    result = cross_val_ci(net, *data, extra_fits="seed", scoring="mean_absolute_error")
    assert result.method == "new_seed" and 1 < result.widening < sqrt(1 + mu_bound(5, 40)) - 1e-3


# ------------------------------------------------------------------------------ what more rounds do
def ridge_rounds(X, y, rounds, seed=0, K=5):
    folds = np.stack([np.random.default_rng([seed, r]).permutation(len(y)) % K
                      for r in range(rounds)])
    losses = np.zeros(folds.shape)
    for r, k in product(range(rounds), range(K)):
        test = folds[r] == k
        losses[r, test] = (y[test] - Ridge().fit(X[~test], y[~test]).predict(X[test])) ** 2
    return losses, folds


def test_the_forecast_for_the_same_number_of_rounds_is_the_interval():
    folds = even(5, 8, 5)
    losses = noisy(folds, seed=3)
    pairs = cvtrace.swap._Pairs(cvtrace.swap._read(losses, folds))
    if pairs.mutual[0] < 4 * pairs.half_change * pairs.twice.sum():  # else the forecast is lower
        assert pairs.after(5) == pytest.approx((swap_bar(losses, folds)["half"] / Z) ** 2)
    D, G, M = 200 * pairs.once * 5 * pairs.within, pairs.half_change, max(pairs.mutual[0], 0)
    M = min(200 * M / (1 - 1 / 5), 4 * G)
    for rounds in (10, 50):  # D + K G / r + (1 - 1/r) (M - G), as in the reference
        assert 200 * pairs.after(rounds) == pytest.approx(
            D + 5 * G / rounds + (1 - 1 / rounds) * (M - G))


def test_the_forecast_comes_true_on_average():
    """Ridge with half as many features as rows. The lengths after ten rounds are known here."""
    rng, forecast, real, said = np.random.default_rng(5), [], [], []
    for seed in range(12):
        X = rng.normal(size=(200, 100))
        losses, folds = ridge_rounds(X, rng.normal(size=200), 10, seed)
        three, ten = swap_bar(losses[:3], folds[:3]), swap_bar(losses, folds)
        pairs = cvtrace.swap._Pairs(cvtrace.swap._read(losses[:3], folds[:3]))
        forecast.append(1 - Z * sqrt(pairs.after(10)) / three["half"])
        real.append(1 - ten["half"] / three["half"])
        said.append("10 rounds instead of 3 would " + (
            f"make the interval about {round(100 * forecast[-1])}% shorter"
            if round(100 * forecast[-1]) >= 5 else "hardly make the interval shorter"))
        assert three["more_rounds"] == said[-1]
    assert np.mean(real) > 0.1 and np.mean(forecast) == pytest.approx(np.mean(real), abs=0.05)
    assert sum("about" in one for one in said) > 6


def test_the_sentence_about_more_rounds(data):
    X, y = data
    losses, folds = ridge_rounds(X, y, 10)
    assert swap_bar(losses, folds)["more_rounds"] == (
        "20 rounds instead of 10 would hardly make the interval shorter")
    assert swap_bar(losses, folds, method="bound")["more_rounds"] == ""
    small = ridge_rounds(X[:90], y[:90], 3, K=9)  # less than two rows for two folds
    assert swap_bar(*small)["more_rounds"] == ""
    result = cross_val_ci(Ridge(), X, y, cv=RepeatedKFold(n_splits=5, n_repeats=2, random_state=0))
    assert result.more_rounds.startswith("10 rounds instead of 2 would")
    assert f"  more rounds      {result.more_rounds}" in str(result).split("\n")
    assert result.more_rounds not in result.notes and result.to_dict()["more_rounds"]
    assert cross_val_ci(Ridge(), X, y).more_rounds == ""
    table = {"id": np.tile(np.arange(200), 3), "repeat": np.repeat(np.arange(3), 200),
             "fold": folds[:3].ravel(), "loss": losses[:3].ravel()}
    report = audit(table)
    assert report.more_rounds == swap_bar(losses[:3], folds[:3])["more_rounds"]
    assert f"  more rounds           {report.more_rounds}" in str(report).split("\n")
