"""``swap_bar``: the interval from repeated cross-validation, one more fold, or any other splits."""

import warnings
from itertools import (
    combinations,
    combinations_with_replacement,
    permutations,
    product,
)
from math import inf, sqrt

import numpy as np
import pytest
from sklearn.base import BaseEstimator, RegressorMixin
from sklearn.ensemble import BaggingClassifier
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.model_selection import RepeatedKFold, RepeatedStratifiedKFold, ShuffleSplit
from sklearn.tree import DecisionTreeClassifier, DecisionTreeRegressor

from cvtrace import compare, cross_val_ci, group_units, mu_bound, planned_fold, swap_bar
from cvtrace.swap import _Pairs, _read
from cvtrace.units import unit_losses

Z = 1.959963984540054
TWICE = RepeatedStratifiedKFold(n_splits=5, n_repeats=2)


@pytest.fixture(scope="module")
def data():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(150, 20))
    return X, X[:, 0] + rng.normal(size=150)


def ridge_rounds(X, y, folds, alpha=1.0):
    """Squared error of every row that a round holds out."""
    losses = np.zeros(folds.shape)
    for r, fold in enumerate(folds):
        for k in range(fold.max() + 1):
            test = fold == k
            losses[r, test] = (y[test] - Ridge(alpha=alpha).fit(X[~test], y[~test])
                               .predict(X[test])) ** 2
    return losses


def rounds_of(n, K, rounds, seed=0, spare=0):
    """Random folds of one size.  In every round no model holds out ``spare`` of the rows."""
    rng, fold = np.random.default_rng(seed), np.arange(n) % K
    fold[:spare] = -1
    return np.stack([rng.permutation(fold) for _ in range(rounds)])


def models_of(folds):
    """Training rows of every model, its round, and whether all folds of the round were held out."""
    models = [(r, k) for r in range(len(folds)) for k in range(folds[r].max() + 1)]
    whole = {r for r in range(len(folds)) if folds[r].max() == folds.max()}
    return (np.stack([folds[r] != k for r, k in models]), [r for r, _ in models],
            np.array([r in whole for r, _ in models]))


def written_out(losses, trained, weight):
    """Variance of the score, one pair of models after the other, for training sets of one size."""
    tested, L = ~trained & ~np.isnan(losses), trained[0].sum()
    share = weight * (tested @ (weight @ tested))
    D = np.average([losses[t, rows].var(ddof=1) for t, rows in enumerate(tested)], weights=share)
    pairs = []
    for t, u in permutations(range(len(losses)), 2):
        change = (losses[t] - losses[u])[tested[t] & tested[u]]
        half = change.var(ddof=1) / 2 if len(change) > 1 else np.sum(change**2) / 2
        twice = weight[t] * weight[u] * len(change)
        crossed = weight[t] * weight[u] * np.sum(tested[t] & trained[u]) * np.sum(
            tested[u] & trained[t])
        pairs.append((len(change), L - np.sum(trained[t] & trained[u]), half, twice, crossed))
    p, gap, half, twice, crossed = np.array(pairs).T
    read, total = (p > 0) & (gap > 0), D * (np.sum(weight**2 * tested.sum(1)) + twice.sum())
    for i in range(len(p)):
        if read[i]:
            total += crossed[i] * half[i] / gap[i]
            if p[i] > 1 or crossed[i] >= twice[i] * gap[i]:
                total -= twice[i] * half[i]
        elif crossed[i] > 0:
            pool = read & (gap <= gap[i])
            total += crossed[i] * np.sum((p * half)[pool]) / np.sum((p * gap)[pool])
    return total, D


# --------------------------------------------------------------------------------- the statistic
@pytest.mark.parametrize("rounds, fresh, spare", [
    (2, False, 0), (3, False, 5), (1, True, 0), (1, True, 5), (2, True, 0)])
def test_the_variance_is_the_formula_written_out(data, rounds, fresh, spare):
    X, y = data
    n, K, b = 150, 5, (150 - spare) // 5
    folds = rounds_of(n, K, rounds, spare=spare)
    if fresh:  # one more fold, drawn across those of the first round
        extra, scored = np.full((1, n), -1), np.flatnonzero(folds[0] >= 0)
        extra[0, scored[planned_fold(folds[0, scored], seed=1)]] = 0
        folds = np.concatenate([folds, extra])
    losses = np.where(folds < 0, np.nan, ridge_rounds(X, y, folds))
    trained, place, counts = models_of(folds)
    V, D = written_out(losses[place], trained, counts / (rounds * K * b))
    bar = swap_bar(losses, folds, limit=inf)
    assert bar["rounds"] == rounds and bar["half"] == bar["safe_half"]
    assert bar["half"] == pytest.approx(Z * sqrt(V))
    assert bar["conventional_half"] == pytest.approx(Z * sqrt(D / (K * b)))
    assert bar["estimate"] == pytest.approx(np.nanmean(losses[:rounds]))
    default = swap_bar(losses, folds)
    assert default["safe_half"] == bar["half"] and default["half"] <= bar["half"] * (1 + 1e-12)
    assert default["ratio"] <= default["limit"] - 1 + 1e-12
    if rounds == 1:  # the constant of the overlap theorem, less with rows that train every model
        assert -0.003 * bool(spare) - 1e-9 < default["limit"] - 1 - mu_bound(K, b) < 1e-9


def test_the_closed_form_for_rounds(data):
    """The folds of two rounds share ``a`` rows, few or many, or none."""
    X, y = data[0][:40], data[1][:40]
    n, K, R, b = 40, 4, 3, 10
    folds = rounds_of(n, K, R, seed=5)
    folds[2] = np.where(folds[1] == 0, 3, np.where(folds[1] == 3, 0, folds[1]))  # some rows alike
    folds[2, :20] = folds[2, np.random.default_rng(0).permutation(20)]
    losses, L = ridge_rounds(X, y, folds), n - b
    cells = []
    for r, s in ((0, 1), (0, 2), (1, 2)):
        for k, j in product(range(K), repeat=2):
            change = (losses[r] - losses[s])[(folds[r] == k) & (folds[s] == j)]
            cells.append((len(change), change.var(ddof=1) / 2 if len(change) > 1 else
                          np.sum(change**2) / 2))
    a, v = np.array(cells).T
    use, none = (a > 0) & (a < b), np.sum(a == 0) / 3
    assert none > 0
    S = L * np.sum((a * v)[use]) / np.sum((a * (b - a))[use])
    X_ = 2 * np.sum(((b - 2 * a) * v)[use]) / (R * (R - 1) * n) + none / (K * (K - 1)) * S
    D = np.mean([losses[r, folds[r] == k].var(ddof=1) for r in range(R) for k in range(K)])
    bar = swap_bar(losses, folds)
    assert bar["safe_half"] == pytest.approx(Z * sqrt((D + S / R + (1 - 1 / R) * X_) / n))
    assert bar["size_ratio"] == pytest.approx(S / D)


def test_even_rounds_have_the_short_formula(data):
    """Every fold of a round shares ``b / K`` rows with every fold of the others."""
    X, y = data[0][:100], data[1][:100]
    block, rest = np.divmod(np.arange(100), 20)
    folds = np.stack([block, rest % 5, (rest + block) % 5])
    losses, K, R = ridge_rounds(X, y, folds), 5, 3
    G = np.mean([(losses[r] - losses[s])[(folds[r] == k) & (folds[s] == j)].var(ddof=1) / 2
                 for r, s in ((0, 1), (0, 2), (1, 2)) for k in range(K) for j in range(K)])
    bar = swap_bar(losses, folds)
    D = 100 * (bar["conventional_half"] / Z) ** 2
    assert bar["safe_half"] == pytest.approx(Z * sqrt((D + (K - 2 + 2 / R) * G) / 100))
    assert bar["size_ratio"] == pytest.approx(K * G / D)


def test_folds_may_be_counted_from_one(data):
    X, y = data
    folds = rounds_of(150, 5, 2)
    losses = ridge_rounds(X, y, folds)
    assert swap_bar(losses, folds + 1) == swap_bar(losses, folds)
    for kind in (float, object):  # as pandas stores them if there is or was a gap
        assert swap_bar(losses, folds.astype(kind)) == swap_bar(losses, folds)
    with pytest.raises(ValueError, match="transposed"):
        swap_bar(losses.T, folds.T)


def test_more_rounds_than_rows(data):
    X, y = data[0][:40, :5], data[1][:40]
    folds = rounds_of(40, 5, 60)
    losses = ridge_rounds(X, y, folds)
    bar = swap_bar(losses, folds)
    assert bar["rounds"] == 60 and bar["half"] > bar["conventional_half"]
    with pytest.raises(ValueError, match="transposed"):
        swap_bar(losses.T[:, :35], folds.T[:, :35])
    splits = RepeatedKFold(n_splits=5, n_repeats=25, random_state=0)
    assert cross_val_ci(Ridge(), X[:20], y[:20], cv=splits).widening > 1


def test_lists_of_training_rows(data):
    X, y = data
    folds = rounds_of(150, 5, 3)
    losses = ridge_rounds(X, y, folds)
    trained, place, _ = models_of(folds)
    one, other = swap_bar(losses, folds), swap_bar(losses[place], trained)
    for key in ("estimate", "half", "safe_half", "conventional_half", "limit", "rounds"):
        assert other[key] == pytest.approx(one[key])
    # Ten random splits. Some rows are left out of both parts, and each is tested twice at most.
    trained, losses = np.zeros((10, 150), dtype=bool), np.full((10, 150), np.nan)
    splits = ShuffleSplit(10, test_size=0.2, train_size=0.7, random_state=0).split(X)
    for t, (train, test) in enumerate(splits):
        trained[t, train] = True
        losses[t, test] = (y[test] - Ridge().fit(X[train], y[train]).predict(X[test])) ** 2
    bar, weight = swap_bar(losses, trained), np.full(10, 1 / 300)
    assert bar["safe_half"] == pytest.approx(Z * sqrt(written_out(losses, trained, weight)[0]))
    assert bar["estimate"] == pytest.approx(np.nanmean(losses))
    assert bar["rounds"] == pytest.approx(300 / np.sum(~np.isnan(losses).all(axis=0)))
    assert bar["conventional_half"] < bar["half"] <= bar["safe_half"]
    with pytest.raises(ValueError, match="not trained on"):
        swap_bar(np.where(trained, 1.0, np.nan), trained)


@pytest.mark.parametrize("splits", ["folds", "sizes", "one more", "any"])
def test_never_too_short_on_average(splits):
    """All data sets of five rows with three values, and learners that do anything with them."""
    rng, chance = np.random.default_rng(len(splits)), np.array([0.5, 0.3, 0.2])
    sets = np.array(list(product(range(3), repeat=5)))
    for _ in range(6):
        if splits == "any":  # training sets of one size and any test rows
            trained = np.stack([rng.permutation(5) < 3 for _ in range(3)])
            losses_at = (~trained).copy()
            losses_at[0, np.flatnonzero(~trained[0])[0]] = False
            table, place, weight = trained, [0, 1, 2], np.full(3, 1 / losses_at.sum())
            if len({*map(bytes, trained)}) == 1 or not (losses_at.sum(axis=0) > 1).any():
                continue
        else:
            first = rng.permutation([0, 0, 1, 1, -1] if splits == "folds" else [0, 0, 0, 1, 1])
            second = rng.permutation(first)
            if splits == "one more":
                second = np.where(rng.permutation(5) < 2, 0, -1)
            table = np.stack([first, second])
            trained, place, counts = models_of(table)
            weight, losses_at = counts / (counts @ (~trained).sum(axis=1)), ~trained
        rule = {rows: (rng.normal(size=3), rng.normal()) for size in (2, 3) for rows in
                combinations_with_replacement(range(3), size)}
        truth = found = 0.0
        try:
            for values, p in zip(sets, chance[sets].prod(axis=1), strict=True):
                losses, error = np.full(table.shape, np.nan), 0.0
                for t, rows in enumerate(trained):
                    loss, risk = rule[tuple(sorted(values[rows]))]
                    loss = loss - chance @ loss
                    losses[place[t], losses_at[t]] = (loss + risk)[values[losses_at[t]]]
                    error += weight[t] * loss[values[losses_at[t]]].sum()
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", RuntimeWarning)  # equal losses in every fold
                    found += p * (swap_bar(losses, table)["safe_half"] / Z) ** 2
                truth += p * error**2
        except ValueError as reason:  # the two rounds are the same, or share no test row
            assert "same row" in str(reason)
            continue
        assert found >= truth * (1 - 1e-12)


# ------------------------------------------------------------------- the covariance that is read
def every_data_set(trained, seed=3):
    """All samples of one 0-1 value per row with their chances, for a learner that does anything
    with its training rows: the losses of all rows, and the same minus the risk of the model."""
    rng, n = np.random.default_rng(seed), trained.shape[1]
    # loss of either value, by the number of ones among the training rows
    rule = rng.normal(size=(n + 1, 2)) * rng.choice([0.1, 1, 3], size=(n + 1, 1))
    for values in map(np.array, product(range(2), repeat=n)):
        losses, risk = rule[trained @ values][:, values], rule[trained @ values] @ [0.6, 0.4]
        error = np.where(trained, 0, losses - risk[:, None])
        yield np.prod(np.where(values, 0.4, 0.6)), losses, error


@pytest.mark.parametrize("rounds", [2, 3])
def test_the_reading_from_rounds_is_exact_on_average(rounds):
    """Two folds of four rows, and two rows in every cell of two rounds: all 256 data sets."""
    folds = np.array(list(product(range(2), repeat=3)))[:, :rounds].T
    trained, place, _ = models_of(folds)
    found = truth = bound = one_round = used = 0.0
    for p, losses, error in every_data_set(trained):
        table = np.where(folds == 0, losses[::2], losses[1::2])
        pairs = _Pairs(_read(table, folds))
        D, G = pairs.within, pairs.half_change
        found += p * (pairs.once * D + pairs.twice.sum() * (D - G) + pairs.mutual[0])
        bound += p * (pairs._lend(pairs.same_round)[0] @ pairs.change)
        used += p * pairs.with_reading()[0]
        truth += p * np.mean(error.sum(axis=1) / 4) ** 2
        one_round += p * (np.mean((error.sum(axis=1).reshape(rounds, 2).sum(axis=1) / 8) ** 2)
                          - D / 8) / rounds
    assert found + one_round == pytest.approx(truth, rel=1e-10)
    assert bound > one_round and used > found + bound - 1e-12


def test_the_reading_from_splits_is_exact_on_average():
    """Seven splits, four test rows each, two of them shared by any two splits: 128 data sets."""
    lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    trained = np.array([np.isin(range(7), line) for line in lines])
    found = truth = 0.0
    for p, losses, error in every_data_set(trained):
        pairs = _Pairs(_read(np.where(trained, np.nan, losses), trained))
        D, G = pairs.within, pairs.half_change
        found += p * (pairs.once * D + pairs.twice.sum() * (D - G) + pairs.mutual[0])
        truth += p * (error.sum() / 28) ** 2
    assert found == pytest.approx(truth, rel=1e-10)


def test_uneven_folds_are_read_as_by_regression(data):
    """Folds of 12 and 13 rows, cells of any size: the projections written out row by row."""
    X, y = data[0][:62], data[1][:62]
    n, K, R = 62, 5, 5
    folds = rounds_of(n, K, R, seed=2)
    losses, total = ridge_rounds(X, y, folds), 0.0
    for r, s in combinations(range(R), 2):
        cell, change = folds[r] * K + folds[s], losses[r] - losses[s]
        size = np.bincount(cell, minlength=K * K)
        assert size.min() < 2 < size.max()
        keep = size[cell] > 1  # a single row has no spread
        by_cell, by_fold = np.eye(K * K)[cell[keep]], np.concatenate(
            [np.eye(K)[folds[r, keep]], np.eye(K)[folds[s, keep]]], axis=1)
        interaction = by_cell @ np.linalg.pinv(by_cell) - by_fold @ np.linalg.pinv(by_fold)
        spread = [change[cell == c].var(ddof=1) for c in cell[keep]]
        excess = np.diag(interaction) @ spread - change[keep] @ interaction @ change[keep]
        crossed = sum((np.sum(folds[r] == k) - size[k * K + j]) * (np.sum(folds[s] == j)
                                                                  - size[k * K + j])
                      for k in range(K) for j in range(K))
        total += crossed * excess / 2 / (np.diag(interaction) @ size[cell[keep]])
    pairs = _Pairs(_read(losses, folds))
    assert pairs.mutual[0] == pytest.approx(2 * total / (n * R) ** 2)
    bar = swap_bar(losses, folds)
    assert bar["method"] == "read" and bar["half"] == pytest.approx(
        Z * sqrt(pairs.with_reading()[0]))


def test_empty_cells_count_once(data):
    """Ten rounds of ten folds of ten rows: the three terms of the variance written out."""
    n, K, R = 100, 10, 10
    folds = rounds_of(n, K, R)
    losses = ridge_rounds(data[0][:n], data[1][:n], folds)
    spread, gap, kept, empty = 0.0, 0, [], 0
    for r, s in combinations(range(R), 2):
        for k, j in product(range(K), repeat=2):
            change = (losses[r] - losses[s])[(folds[r] == k) & (folds[s] == j)]
            rows = len(change)
            empty += rows == 0
            half = change.var(ddof=1) / 2 if rows > 1 else np.sum(change**2) / 2
            spread, gap = spread + rows * half, gap + rows * (n / K - rows)
            kept += [half] * rows if rows > 1 else []
    assert empty > K * K * R  # more than a fifth of the cells
    D = np.mean([losses[r, folds[r] == k].var(ddof=1) for r in range(R) for k in range(K)])
    same_round = (n - n / K) * spread / gap / R
    mutual = n * _Pairs(_read(losses, folds)).mutual[0]
    variance = D + same_round - (1 - 1 / R) * np.mean(kept) + max(mutual, 0)
    assert swap_bar(losses, folds)["half"] == pytest.approx(Z * sqrt(max(variance, D) / n))


# ------------------------------------------------------------------------------- which of the two
@pytest.mark.parametrize("rounds, K, method, words", [
    (5, 5, "read", "5 rounds of 5 folds are enough"),
    (4, 5, "bound", "5 rounds or more give a shorter interval"),
    (2, 2, "read", "2 rounds of 2 folds are enough"),
    (2, 10, "bound", "10 rounds or more")])
def test_the_splits_decide_and_the_result_says_why(data, rounds, K, method, words):
    folds = rounds_of(150, K, rounds)
    losses = ridge_rounds(*data, folds)
    bar = swap_bar(losses, folds)
    assert bar["method"] == method and words in bar["why"]
    assert bar["half"] == swap_bar(losses, folds, method=method)["half"]
    assert np.isnan(bar["noise_sd"]) == (method == "bound") and bar["df"] == inf
    assert (bar["half"] == bar["safe_half"]) == (method == "bound")
    trained, place, _ = models_of(folds)  # the same rounds as a list of training sets
    assert swap_bar(losses[place], trained)["half"] == pytest.approx(bar["half"])
    assert swap_bar(losses, folds, method="curve")["half"] <= bar["safe_half"]


def splits_of(X, y, **options):
    """Squared errors and training rows of ``ShuffleSplit``."""
    splits = list(ShuffleSplit(random_state=0, **options).split(X))
    trained, losses = np.zeros((len(splits), len(y)), dtype=bool), np.full((len(splits), len(y)),
                                                                           np.nan)
    for t, (train, test) in enumerate(splits):
        trained[t, train] = True
        losses[t, test] = (y[test] - Ridge().fit(X[train], y[train]).predict(X[test])) ** 2
    return losses, trained


def test_random_splits(data):
    many = swap_bar(*splits_of(*data, n_splits=25, test_size=0.2))
    assert many["method"] == "read" and 1 < many["df"] < inf and many["noise_sd"] > 0
    few = swap_bar(*splits_of(*data, n_splits=10, test_size=0.2))
    assert few["method"] == "bound" and "25 splits or more" in few["why"]
    idle = splits_of(*data, n_splits=30, test_size=0.2, train_size=0.7)
    assert swap_bar(*idle)["method"] == "bound" and "leave out rows" in swap_bar(*idle)["why"]
    with pytest.raises(ValueError, match="not possible: the test sets differ"):
        swap_bar(*idle, method="read")


def test_two_rounds_and_a_new_fold_are_too_little_to_read(data):
    folds = rounds_of(150, 5, 2)
    losses = ridge_rounds(*data, folds)
    assert swap_bar(losses, folds, method="read")["method"] == "read"  # noisy, but possible
    folds[1] = np.where(folds[1] == 0, 0, -1)
    assert "a new fold" in swap_bar(losses, folds)["why"]
    with pytest.raises(ValueError, match="not possible: one round"):
        swap_bar(losses, folds, method="read")
    with pytest.raises(ValueError, match="method must be"):
        swap_bar(losses, folds, method="short")


def test_the_curve_is_the_largest_variance_for_the_measured_correlation():
    """Learners of a single order are on or below it, and it is level on the left of its top."""
    folds = rounds_of(60, 3, 4)
    pairs = _Pairs(_read(np.random.default_rng(0).random(folds.shape), folds))
    curve, grid = pairs.most(), np.linspace(0, 1, 101)
    value = np.array([curve(u) for u in grid])
    assert value[-1] == pytest.approx(0) and value.max() == pytest.approx(curve.top) == value[0]
    assert (np.diff(value) <= 1e-12).all() and (np.diff(value, 2)[value[1:-1] < curve.top - 1e-9]
                                                <= 1e-12).all()
    weight = np.maximum(pairs.weight, 0)
    for order in (1, 2, 3, 6):
        L, c = pairs.sizes[0], pairs.shared
        rho, more = (np.prod([(c + s - i) / (L - i) for i in range(order)], axis=0) for s in (0, 1))
        variance = (pairs.once + pairs.twice @ rho + pairs.crossed @ (more - rho)) * 60 - 1
        assert variance <= curve(weight @ rho / weight.sum()) + 1e-9


def test_a_new_fold_takes_rows_from_the_others():
    for n, K in ((150, 5), (100, 10), (80, 20), (12, 3)):
        fold = np.random.default_rng(n).permutation(np.arange(n) % K)
        rows, b = planned_fold(fold, seed=4), n // K
        count = np.bincount(fold[rows], minlength=K)
        assert len(set(rows)) == len(rows) == b and set(count) <= {0, *range(2, b)}
        assert np.ptp(count[count > 0]) <= 1 and (count > 0).sum() == min(K, b // 2)
        assert np.array_equal(rows, planned_fold(fold, seed=4))
    label = np.arange(1000) % 4 == 0
    fold = np.random.default_rng(0).permutation(np.arange(1000) % 5)
    assert abs(label[planned_fold(fold, label)].mean() - 0.25) < 0.03
    with pytest.raises(ValueError, match="four rows"):
        planned_fold(np.arange(15) % 5)


@pytest.mark.parametrize("features, alpha", [(8, 1.0), (20, 1e-3)])
def test_the_variance_is_not_too_small_on_average(features, alpha):
    """Pure noise, 100 rows: n times the variance of the score, against its reading."""
    runs, rng = 400, np.random.default_rng(1)
    found, error = [], []
    for run in range(runs):
        X, y = rng.normal(size=(100, features)), rng.normal(size=100)
        folds = rounds_of(100, 5, 3, seed=run)
        losses = ridge_rounds(X, y, folds, alpha)
        # the true risk of a fold model on this noise is 1 + |w|^2
        risk = [[1 + np.sum(Ridge(alpha=alpha).fit(X[f != k], y[f != k]).coef_ ** 2)
                 + Ridge(alpha=alpha).fit(X[f != k], y[f != k]).intercept_ ** 2 for k in range(5)]
                for f in folds]
        planned = np.full((1, 100), -1)
        planned[0, planned_fold(folds[0], seed=run)] = 0
        once = np.concatenate([folds[:1], planned])
        many = swap_bar(losses, folds, limit=inf)
        one = swap_bar(np.concatenate([losses[:1], ridge_rounds(X, y, planned, alpha)]), once,
                       limit=inf)
        found.append([100 * (bar["half"] / Z) ** 2 for bar in (one, many)])
        error.append([losses[0].mean() - np.mean(risk[0]), losses.mean() - np.mean(risk)])
    truth = 100 * np.mean(np.square(error), axis=0)
    # The simulation knows the truth to about 7% (one standard error, chi-square).
    assert (np.mean(found, axis=0) > 0.85 * truth).all()
    assert (np.mean(found, axis=0) < 1.35 * truth).all()


# -------------------------------------------------------------------------------- the front layer
@pytest.mark.parametrize("rows", [150, 148])
def test_repeated_cross_validation_needs_no_other_fit(data, rows):
    X, y = data[0][:rows], data[1][:rows]
    result = cross_val_ci(Ridge(), X, y, cv=RepeatedKFold(n_splits=5, n_repeats=3, random_state=2),
                          scoring="mean_squared_error")
    assert (result.method, result.extra_fits, result.fold_fits) == ("repeats", 0, 15)
    assert result.rounds == 3 and result.cv == 5 and result.folds.shape == (3, rows)
    bar = swap_bar(ridge_rounds(X, y, result.folds), result.folds)
    assert result.interval == pytest.approx((bar["low"], bar["high"]))
    assert result.score == pytest.approx(bar["estimate"]) and len(result.fold_scores) == 15
    assert len(result.splits()) == 15 and (rows > 148 or result.n_scored == 145)
    assert "repeated 3 times" in str(result) and "none extra" in str(result)
    if rows == 150:  # every row is tested in every round
        assert result.values.mean() == pytest.approx(result.score)
        again = cross_val_ci(Ridge(), X, y, cv=result.splits(), scoring="mean_squared_error",
                             n_jobs=2)
        assert again.interval == result.interval


def test_every_fit_of_repeated_cross_validation_has_its_own_seed(data):
    """A learner that shuffles has to do it anew in every fit. A seed of the user is kept."""
    seeds = []

    class Shuffler(RegressorMixin, BaseEstimator):
        def __init__(self, random_state=None):
            self.random_state = random_state

        def fit(self, X, y):
            seeds.append(self.random_state)
            return self

        def predict(self, X):
            return X[:, 0]

    for model in (Shuffler(), Shuffler(random_state=7)):
        cross_val_ci(model, *data, cv=RepeatedKFold(n_splits=5, n_repeats=3), random_state=20)
    assert seeds == [*range(20, 35), *[7] * 15]


def test_as_many_rounds_as_folds_are_read(data):
    X, y = data
    many, few = (cross_val_ci(DecisionTreeRegressor(max_depth=2, random_state=0), X, y,
                              cv=RepeatedKFold(n_splits=5, n_repeats=repeats, random_state=0))
                 for repeats in (5, 4))
    assert many.method == few.method == "repeats"
    assert np.isfinite(many.noise_sd) and "up to about" not in str(many)
    assert np.isnan(few.noise_sd) and "up to about" in str(few)
    assert "5 rounds of 5 folds are enough" in str(many) and "5 rounds or more" in str(few)


@pytest.mark.parametrize("rows", [150, 148])
def test_one_new_fold(data, rows):
    X, y = data[0][:rows], data[1][:rows]
    result = cross_val_ci(Ridge(), X, y, scoring="mean_squared_error", extra_fits=1)
    assert (result.method, result.extra_fits, result.fold_fits) == ("new_fold", 1, 5)
    again, scored = np.full(rows, -1), np.flatnonzero(result.folds >= 0)
    again[scored[planned_fold(result.folds[scored], seed=0)]] = 0
    folds = np.stack([result.folds, again])
    bar = swap_bar(ridge_rounds(X, y, folds), folds)
    assert result.interval == pytest.approx((bar["low"], bar["high"]))
    assert result.ratio == pytest.approx(bar["ratio"])
    assert "up to about" in str(result) and "a new fold" in str(result)
    formula = cross_val_ci(Ridge(), X, y, scoring="mean_squared_error")
    assert result.score == pytest.approx(formula.score)
    assert cross_val_ci(Ridge(), X, y, scoring="mean_squared_error", extra_fits=1,
                        n_jobs=2).interval == result.interval


def test_the_printout_suggests_a_new_fold_for_erratic_learners():
    """Two fits say too little, the printout suggests a new fold, and that shortens the interval.

    Both hold for 182 of the seeds 0 to 199 as ``random_state``, with folds for ``extra_fits=1``
    that are drawn without a look at the classes, and by class for ``extra_fits=2``.
    """
    rng = np.random.default_rng(0)
    X = rng.normal(size=(200, 20))
    y = X[:, 0] + rng.normal(size=200)
    X, label = X[:, :5], (y > np.median(y)).astype(int)
    trees = BaggingClassifier(DecisionTreeClassifier(), n_estimators=20, random_state=0)
    options = dict(cv=10, scoring="brier_score", random_state=1)
    result = cross_val_ci(trees, X, label, extra_fits=2, **options)
    assert result.longest and "extra_fits=1, often does" in str(result)
    assert not cross_val_ci(trees, X, label, extra_fits=1, **options).longest
    # Scores of a whole fold have no such reading.
    whole = cross_val_ci(trees, X, label, extra_fits=2, **options | {"scoring": "f1"})
    assert "extra_fits=1" not in str(whole)


def test_the_limit_is_above_the_covariance_on_average():
    """A single reading may fall below the covariance that the formula gives."""
    rng, found = np.random.default_rng(0), []
    for seed in range(30):
        X, y = rng.normal(size=(150, 40)), rng.normal(size=150)
        options = dict(scoring="mean_squared_error", random_state=seed)
        splits = RepeatedKFold(n_splits=5, n_repeats=4, random_state=seed)
        found.append([cross_val_ci(Ridge(), X, y, **options).ratio,
                      cross_val_ci(Ridge(), X, y, extra_fits=1, **options).ratio,
                      cross_val_ci(Ridge(), X, y, cv=splits, **options).ratio])
    formula, one, many = np.mean(found, axis=0)
    assert 0.3 < formula < one < mu_bound(5, 30) and many < one


def test_groups_stay_together(data):
    X, y = data
    group, label = np.arange(150) // 3, (y > 0).astype(int)
    result = cross_val_ci(LogisticRegression(), X, label, groups=group, scoring="brier_score",
                          extra_fits=1)
    unit, fold = group_units(group), result.folds[::3]
    again = np.full(50, -1)
    again[planned_fold(fold, seed=0)] = 0

    def brier(test):
        fitted = LogisticRegression().fit(X[~test], label[~test])
        return (label[test] - fitted.predict_proba(X[test])[:, 1]) ** 2

    losses = np.zeros((2, 150))
    for k in range(5):
        losses[0, result.folds == k] = brier(result.folds == k)
    losses[1, again[unit] == 0] = brier(again[unit] == 0)
    center = losses[0].mean()
    table = np.stack([unit_losses(row, unit, center) for row in losses])
    bar = swap_bar(table, np.stack([fold, again]))
    assert result.interval == pytest.approx((bar["low"], bar["high"]))
    assert result.n_groups == 50 and "in 50 groups" in str(result)


def test_comparisons(data):
    X, y = data
    both = compare(Ridge(), Ridge(alpha=500.0), X, y, scoring="mean_squared_error", extra_fits=1)
    again = np.full(150, -1)
    again[planned_fold(both.folds, seed=0)] = 0
    folds = np.stack([both.folds, again])
    bar = swap_bar(ridge_rounds(X, y, folds) - ridge_rounds(X, y, folds, 500.0), folds)
    assert both.interval == pytest.approx((bar["low"], bar["high"])) and both.extra_fits == 2
    assert (both.p_value < 0.05) == (not both.low <= 0 <= both.high)
    with pytest.raises(ValueError, match="swap_bar"):
        compare(Ridge(), Ridge(alpha=500.0), X, y, cv=RepeatedKFold(n_splits=5, n_repeats=2))


# -------------------------------------------------------------------------------- difficult data
def test_erratic_learners_and_equal_losses(data):
    X, y = data
    guess = np.random.default_rng(3).integers(0, 2, 150)
    longest = cross_val_ci(DecisionTreeClassifier(), X, guess, extra_fits=1)
    assert longest.widening == pytest.approx(sqrt(1 + mu_bound(5, 30))) and longest.longest
    assert any("extra_fits=2" in note for note in longest.notes)
    label = (y > 0).astype(int)
    for options in ({"extra_fits": 1}, {"cv": TWICE}):
        perfect = cross_val_ci(DecisionTreeClassifier(), label[:, None], label, **options)
        assert perfect.method == "certificate" and perfect.score == perfect.high == 1 > perfect.low
    folds = rounds_of(150, 5, 2)
    right = swap_bar(np.zeros((2, 150), dtype=bool), folds)
    assert right["branch"] == "zero_bridge" and right["low"] == 0 < right["high"]
    with pytest.warns(RuntimeWarning, match="width zero"):
        assert swap_bar(np.zeros((2, 150)), folds)["branch"] == "undetermined"


def test_scores_of_a_whole_fold_need_pairs(data):
    X, y = data
    for options, words in (({"extra_fits": 1}, "in pairs"), ({"cv": TWICE}, "not available")):
        with pytest.raises(ValueError, match=words):
            cross_val_ci(LogisticRegression(), X, y > 0, scoring="roc_auc", **options)


def test_repeats_take_no_extra_fits(data):
    X, y = data
    with pytest.raises(ValueError, match="no extra fits"):
        cross_val_ci(Ridge(), X, y, cv=RepeatedKFold(n_splits=5, n_repeats=2), extra_fits=2)


@pytest.mark.parametrize("change, words", [
    (dict(losses=np.zeros(12)), "shape"),
    (dict(folds=np.arange(12)[None] % 3), "shape"),
    (dict(folds=np.full((2, 12), 0.5)), "labelled"),
    (dict(folds=np.full((2, 12), np.nan)), "labelled"),
    (dict(folds=np.array([["a", None] * 6] * 2, dtype=object)), "labelled"),
    (dict(folds=np.array([[0] * 12, [-1] * 12])), "labelled"),
    (dict(folds=np.stack([np.arange(12) % 3, [0] * 9 + [1] * 3])), "same number|about one size"),
    (dict(losses=np.full((2, 12), np.nan)), "not a number"),
    (dict(folds=np.arange(12) % 2 == [[0], [1]]), "no two models"),
    (dict(own_seeds="yes"), "own_seeds"),
    (dict(folds=np.ones((2, 12), dtype=bool)), "True for the training rows"),
    (dict(folds=np.zeros((2, 12), dtype=int) + [[0], [1]]), "hold out every fold"),
    (dict(folds=np.stack([np.arange(12) % 3, np.where(np.arange(12) < 2, 0, -1)])),
     "about one size"),
    (dict(limit=0.5), "limit"), (dict(level=2), "level"),
])
def test_errors(change, words):
    rng = np.random.default_rng(0)
    options = dict(losses=rng.random((2, 12)), folds=rounds_of(12, 2, 2)) | change
    with pytest.raises(ValueError, match=words):
        swap_bar(**options)
