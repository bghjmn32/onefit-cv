"""The interval from one more fit of each learner, against a version written from the theorem."""

import warnings
from itertools import product
from math import sqrt

import numpy as np
import pytest
from sklearn.dummy import DummyClassifier
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.model_selection import GroupKFold, KFold, StratifiedKFold
from sklearn.naive_bayes import GaussianNB

from cvtrace import compare, cross_val_ci, mu_bound, onefit, planned_fold, swap_bar
from cvtrace.onefit import ONEFIT_CRITICAL, _interval, onefit_bar

Z = 1.959963984540054
EVEN = [(2, 4), (2, 10), (3, 6), (3, 12), (4, 8), (5, 10), (5, 40), (10, 20), (10, 50)]
UNEVEN = [(2, 5), (3, 7), (5, 11), (5, 12), (5, 13), (5, 88), (10, 25), (5, 6), (10, 8)]


def reference(d, fold, d_new, new_rows, critical):
    """Written from the theorem alone.

    ``d`` holds ``e_i``, the difference of the losses of row ``i`` under the two models that were
    trained without its fold; ``d_new`` the same under the models trained without ``new_rows``.
    """
    N, K = len(d), int(np.max(fold)) + 1
    in_new = np.zeros(N, dtype=bool)
    in_new[new_rows] = True
    variances, cells = [], []
    for k in range(K):
        e = d[fold == k]
        variances.append(np.sum((e - np.mean(e)) ** 2) / (len(e) - 1))
        u = (d - d_new)[(fold == k) & in_new]
        cells.append(0.5 * np.sum((u - np.mean(u)) ** 2) / (len(u) - 1) if len(u) > 1 else np.nan)
    estimate, D, G = np.sum(d) / N, np.sum(variances) / K, np.sum(cells) / K
    half = critical * np.sqrt((D + K * G) / N)
    return {"estimate": estimate, "D": D, "G": G, "low": estimate - half, "high": estimate + half,
            "half": half, "cells": np.array(cells)}


def example(K, b, seed, scale=1.0):
    rng = np.random.default_rng(seed)
    fold = rng.permutation(np.arange(K * b) % K)
    rows = planned_fold(fold, seed=seed)
    d = scale * (rng.normal(size=K * b) + rng.normal(size=K)[fold])
    d_new = d + scale * rng.normal(scale=0.7, size=K * b) + 0.3 * scale
    return d, fold, d_new, rows


def table(d, fold, d_new, rows):
    second = np.full(len(d), -1)
    second[rows] = 0
    return np.stack([d, d_new]), np.stack([fold, second])


@pytest.mark.parametrize("K, b", EVEN)
def test_program_is_the_theorem_if_the_square_of_k_divides_the_rows(K, b):
    for seed in range(20):
        for scale in (1.0, 1e-4, 1e4):
            data = example(K, b, seed, scale)
            assert np.bincount(data[1][data[3]], minlength=K).tolist() == [b // K] * K
            exact = reference(*data, Z)
            for method in ("bound", "auto"):
                bar = swap_bar(*table(*data), method=method)
                assert bar["method"] == "bound" and bar["df"] == np.inf
                for name in ("estimate", "low", "high", "half"):
                    assert bar[name] == pytest.approx(exact[name], rel=1e-10, abs=1e-10 * scale)
                assert bar["conventional_half"] == pytest.approx(
                    Z * sqrt(exact["D"] / (K * b)), rel=1e-10)
                assert bar["ratio"] * exact["D"] == pytest.approx(K * exact["G"], rel=1e-10)
            losses, folds = table(*data)
            mine = _interval(losses[0], folds[0], losses[1], folds[1], ONEFIT_CRITICAL)
            exact = reference(*data, ONEFIT_CRITICAL)
            assert mine["within"] == pytest.approx(exact["D"], rel=1e-10)
            assert mine["reading"] == pytest.approx(K * exact["G"], rel=1e-10)
            assert mine["half"] == pytest.approx(exact["half"], rel=1e-10)


@pytest.mark.parametrize("K, b", UNEVEN)
def test_otherwise_the_cells_are_weighted_by_their_sizes(K, b):
    for seed in range(20):
        data = example(K, b, seed)
        exact, a = reference(*data, Z), np.bincount(data[1][data[3]], minlength=K)
        assert a.sum() == b and a[a > 0].min() >= 2
        used = a > 0  # with fewer than 2 K rows in a fold some folds are not used at all
        weighted = (K - 1) * b * np.sum((a * exact["cells"])[used]) / np.sum(a * (b - a))
        bar = swap_bar(*table(*data), method="bound")
        assert bar["half"] == pytest.approx(Z * sqrt((exact["D"] + weighted) / (K * b)), rel=1e-10)


def weights(fold, rows):
    """What the program multiplies half the sample variance of every cell with, read off the bar.

    The losses are zero but for the new model on the rows of one cell at a time.
    """
    N, K, found = len(fold), int(fold.max()) + 1, []
    for k in range(K):
        own = rows[fold[rows] == k]
        d_new = np.zeros(N)
        if len(own) > 1:
            d_new[own] = np.arange(len(own))
            half = d_new[own].var(ddof=1) / 2
            losses, folds = table(np.zeros(N), fold, d_new, rows)
            bar = swap_bar(losses, folds, method="bound")
            assert _interval(losses[0], fold, d_new, folds[1], Z)["half"] == pytest.approx(
                bar["half"], rel=1e-10)
            found.append(N * (bar["half"] / Z) ** 2 / half)
        else:
            found.append(0.0)
    return np.array(found)


@pytest.mark.parametrize("n", [103, 250, 1001])
@pytest.mark.parametrize("K", [2, 3, 5, 10])
def test_the_weights_are_large_enough_for_any_number_of_rows(n, K):
    """The theorem asks for ``sum_k w_k (b - a_k) >= N - b`` with ``w_k >= 0`` and equal folds."""
    N, b = n // K * K, n // K  # the rows left over only train
    fold = np.random.default_rng(n).permutation(np.arange(N) % K)
    rows = planned_fold(fold, seed=K)
    a = np.bincount(fold[rows], minlength=K)
    w = weights(fold, rows)
    assert (w >= 0).all() and a.sum() == b and (a >= 2).sum() == min(K, b // 2)
    assert w @ (b - a) == pytest.approx(N - b, rel=1e-10)
    assert w == pytest.approx((N - b) * a / np.sum(a * (b - a)), rel=1e-10)
    # with the rows left over in the table the result is the same
    spare = np.full(n - N, -1)
    losses, folds = table(*example(K, b, 0))
    full = swap_bar(np.c_[losses, np.zeros((2, n - N))], np.c_[folds, np.tile(spare, (2, 1))])
    assert full["half"] == pytest.approx(swap_bar(losses, folds)["half"], rel=1e-10)


def test_folds_of_different_sizes_are_refused_or_warned_about():
    fold = np.arange(103) % 5
    with pytest.raises(ValueError, match="one size"):
        planned_fold(fold)
    d, second = np.random.default_rng(0).normal(size=(2, 103)), np.full(103, -1)
    second[:20] = 0
    with pytest.warns(RuntimeWarning, match="does not cover"):
        swap_bar(d, np.stack([fold, second]))
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        fold[100:] = -1
        swap_bar(d, np.stack([fold, second]))
        # a second full round is another theorem
        swap_bar(d, np.stack([np.arange(103) % 5, np.arange(103)[::-1] // 21]))


def test_folds_with_equal_losses_keep_the_reading():
    """The width is ``z sqrt(K G / N)`` if ``D`` is zero, and zero only if ``G`` is zero as well."""
    fold = np.arange(50) % 5
    rows, d = planned_fold(fold), 1.0 * fold
    d_new = np.random.default_rng(0).normal(size=50)
    losses, folds = table(d, fold, d_new, rows)
    exact = reference(d, fold, d_new, rows, Z)
    assert exact["D"] == 0 < exact["half"]
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        for method in ("auto", "bound"):
            bar = swap_bar(losses, folds, method=method)
            assert bar["half"] == bar["safe_half"] == pytest.approx(exact["half"], rel=1e-10)
            assert bar["half"] == pytest.approx(Z * sqrt(5 * exact["G"] / 50), rel=1e-10)
            assert (bar["branch"], bar["conventional_half"]) == ("studentized", 0)
        assert _interval(d, fold, d_new, folds[1], Z)["half"] == pytest.approx(exact["half"])
    with pytest.warns(RuntimeWarning, match="width zero"):  # at most sqrt(limit) times zero
        assert swap_bar(losses, folds, limit=2)["half"] == 0
    with pytest.warns(RuntimeWarning, match="width zero"):
        bar = swap_bar(table(d, fold, d, rows)[0], folds)
        assert (bar["half"], bar["branch"]) == (0, "undetermined")
    with pytest.warns(RuntimeWarning, match="width zero"):
        assert _interval(d, fold, d, folds[1], Z)["half"] == 0


def ridge_losses(X, y, train, penalties):
    """Squared error under the first penalty minus that under the second one, for every row."""
    gram, moment = X[train].T @ X[train], X[train].T @ y[train]
    a, b = (np.linalg.solve(gram + p * np.eye(X.shape[1]), moment) for p in penalties)
    return (y - X @ a) ** 2 - (y - X @ b) ** 2, a, b


def test_one_step_from_two_learners_and_data():
    rng = np.random.default_rng(1)
    X = rng.normal(size=(200, 4))
    y = X[:, 0] + rng.normal(size=200)
    seen = []

    def learner(penalty):
        def fit(X_train, y_train):
            seen.append(len(y_train))
            model = Ridge(alpha=penalty, fit_intercept=False).fit(X_train, y_train)
            return model.predict
        return fit

    bar = onefit_bar(learner(1.0), learner(30.0), X, y, scoring="neg_mean_squared_error",
                     random_state=3)
    assert seen == [160] * 12 and bar["extra_fits"] == 2 and bar["balanced"]
    fold = np.empty(200, dtype=int)
    fold[np.random.default_rng(3).permutation(200)] = np.arange(200) % 5
    rows, d = planned_fold(fold, seed=3), np.empty(200)
    for k in range(5):
        d[fold == k] = ridge_losses(X, y, fold != k, (1.0, 30.0))[0][fold == k]
    d_new = ridge_losses(X, y, ~np.isin(np.arange(200), rows), (1.0, 30.0))[0]
    exact = reference(d, fold, d_new, rows, 2.05)
    assert bar["estimate"] == pytest.approx(-exact["estimate"], rel=1e-8)  # a score, not a loss
    for mine, name in (("half", "half"), ("within", "D")):
        assert bar[mine] == pytest.approx(exact[name], rel=1e-8)
    assert bar["reading"] == pytest.approx(5 * exact["G"], rel=1e-8)
    same = onefit_bar(learner(1.0), learner(30.0), X, y, scoring="neg_mean_squared_error",
                      random_state=3, shuffle_train_rows=False)
    assert same["half"] == pytest.approx(bar["half"], rel=1e-8)
    assert not onefit_bar(Ridge(1), Ridge(9), X[:190], y[:190])["balanced"]
    assert not onefit_bar(Ridge(1), Ridge(9), X[:52], y[:52])["balanced"]
    with pytest.raises(ValueError, match="mean over rows"):
        onefit_bar(Ridge(1), Ridge(9), X, y, scoring="r2")


def test_folds_do_not_look_at_the_classes_and_all_fits_share_the_seed():
    rng, seen = np.random.default_rng(0), []

    class Watch(DummyClassifier):
        def fit(self, X, y):
            seen.append((self.random_state, X[:, 0].astype(int)))
            return super().fit(X, y)

    X, y = np.c_[np.arange(100), rng.normal(size=100)], np.arange(100) < 30
    for label in (y, ~y[::-1]):
        onefit_bar(Watch(strategy="stratified"), DummyClassifier(), X, label, random_state=7)
    assert {seed for seed, _ in seen} == {7} and len(seen) == 12
    for one, other in zip(seen[:6], seen[6:], strict=True):
        assert np.array_equal(one[1], other[1])
    held = [y[np.setdiff1d(np.arange(100), rows)].sum() for _, rows in seen[:5]]
    assert sum(held) == 30 and np.ptp(held) > 1


def by_position(X, y):
    """The prediction is a sum of the training responses with a weight for every position."""
    m = np.array([2.0, 3.0, 2.0, 4.0]) @ y
    return lambda new: np.full(len(new), m)


def zero(X, y):
    return lambda new: np.zeros(len(new))


ROWS, SEED = 8, 34  # two folds of four rows; with these folds the order of the rows does harm


def excess(y, **options):
    """``D + K G`` minus ``N`` times the squared error, for rows ``y`` of mean zero.

    The loss of A minus that of B is ``m**2 - 2 m y`` with the risk ``m**2``.
    """
    seen = []

    def watched(X, y):
        predict = by_position(X, y)
        seen.append(predict([0])[0])
        return predict

    bar = onefit_bar(watched, zero, np.arange(ROWS)[:, None], y, cv=2, random_state=SEED,
                     scoring="neg_mean_squared_error", **options)
    risk = np.mean(np.square(seen[:2]))
    return bar["within"] + bar["reading"] - ROWS * (-bar["estimate"] - risk) ** 2


def test_a_learner_that_goes_by_the_order_of_the_rows_needs_the_shuffle(monkeypatch):
    """All data sets of eight rows with the values 1 and -1."""
    sets = np.array(list(product([-1.0, 1.0], repeat=ROWS)))
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)  # some data sets have equal losses
        plain = np.mean([excess(y, shuffle_train_rows=False) for y in sets])
        assert plain < -1  # exact: -17, with a squared error of 253
        fresh = np.random.default_rng(0)  # the folds stay, the order is new every time
        monkeypatch.setattr(onefit, "_order", lambda seed, fit, rows: fresh.permutation(rows))
        found = np.array([np.mean([excess(y) for y in sets]) for _ in range(12)])
    assert found.mean() > 3 * found.std(ddof=1) / sqrt(len(found))


def test_the_training_rows_come_in_a_new_order_in_every_fit():
    rows, seen = np.arange(40), []

    def fit(X, y):
        seen.append(X[:, 0].astype(int))
        return lambda new: np.zeros(len(new)) + y[0]

    y = np.random.default_rng(0).normal(size=40)
    options = dict(X=rows[:, None], y=y, cv=4, scoring="neg_mean_squared_error")
    with pytest.warns(RuntimeWarning, match="width zero"):
        onefit_bar(fit, fit, random_state=1, **options)
    first, second = seen[:5], seen[5:]  # learner A, then learner B
    for one, other in zip(first, second, strict=True):
        assert np.array_equal(one, other) and not np.array_equal(one, np.sort(one))
    ranks = [np.argsort(np.argsort(one)) for one in first]
    assert len({bytes(rank) for rank in ranks}) == 5
    # over many seeds every place is equally likely, and two fits are not related
    place = np.array([[onefit._order(seed, k, np.arange(4)) for k in range(3)]
                      for seed in range(6000)])
    share = (place[..., None] == np.arange(4)).mean(axis=0)
    assert abs(share - 0.25).max() < 0.03
    assert abs(np.mean(place[:, 0, 0] == place[:, 2, 0]) - 0.25) < 0.03
    with pytest.raises(ValueError, match="boolean"):
        onefit_bar(fit, fit, shuffle_train_rows=1, **options)


def simulate(repeats, N=600, K=5, p=5, penalties=(1.0, 20.0), signal=0.3, seed=0):
    """``N`` times the squared error, ``D + K G`` and the width, for normal rows."""
    rng, beta, out = np.random.default_rng(seed), np.zeros(p), []
    beta[0] = signal
    for r in range(repeats):
        X = rng.normal(size=(N, p))
        y = X @ beta + rng.normal(size=N)
        fold = rng.permutation(np.arange(N) % K)
        rows, d, risk = planned_fold(fold, seed=r), np.empty(N), []
        for k in range(K):
            loss, a, b = ridge_losses(X, y, fold != k, penalties)
            d[fold == k] = loss[fold == k]
            risk.append(np.sum((a - beta) ** 2) - np.sum((b - beta) ** 2))  # new row, given a, b
        d_new = ridge_losses(X, y, ~np.isin(np.arange(N), rows), penalties)[0]
        exact = reference(d, fold, d_new, rows, 2.05)
        if r < 25:
            losses, folds = table(d, fold, d_new, rows)
            assert swap_bar(losses, folds, method="bound")["half"] == pytest.approx(
                exact["half"] * Z / 2.05, rel=1e-8)
        out.append((exact["estimate"] - np.mean(risk), exact["D"], K * exact["G"]))
    return np.array(out).T


@pytest.mark.slow
def test_variance_on_average_and_coverage_near_a_tie():
    N = 600
    error, D, reading = simulate(2000, N)
    excess = D + reading - N * error**2  # the error has mean zero
    assert excess.mean() > -3 * excess.std(ddof=1) / sqrt(len(excess))
    assert np.mean(np.abs(error) <= 2.05 * np.sqrt((D + reading) / N)) >= 0.935


# ------------------------------------------------------------------- folds drawn class by class
def six_of_a_class(z, held):
    """Losses with a mean of zero on new rows of a learner that adds up the rows it is trained on.

    ``z`` holds a row per data set: 0 for a row of the first class, 1 or -1 for one of the second.
    """
    return np.where(held, z * (z * ~held).sum(axis=1, keepdims=True), 0.0)


def two_folds_and_a_new_one(z, fold, rows):
    new = np.isin(np.arange(z.shape[1]), rows)
    old = six_of_a_class(z, fold == 0) + six_of_a_class(z, fold == 1)
    return old, six_of_a_class(z, new), np.stack([fold, np.where(new, 0, -1)])


def test_classes_that_are_rounded_to_whole_rows_make_the_variance_too_small():
    """Six rows of each of two classes, two folds: three rows of a class cannot be halved."""
    label, fold = np.array([1, 1, 1, 0, 0, 0] * 2), np.repeat([0, 1], 6)
    z = np.zeros((64, 12))
    z[:, label == 1] = list(product([-1, 1], repeat=6))
    found = []
    for seed in range(4):
        old, new, folds = two_folds_and_a_new_one(z, fold, planned_fold(fold, label, seed))
        assert 12 * np.mean(old.mean(axis=1) ** 2) == pytest.approx(3)
        half = [swap_bar(np.stack(pair), folds, method="bound")["half"]
                for pair in zip(old, new, strict=True)]
        found.append(12 * np.mean(np.square(half)) / Z**2)
    assert found == pytest.approx([3.5, 17 / 6, 2.5, 2.5])
    assert min(found) < 3


def test_without_a_look_at_the_classes_the_variance_is_large_enough():
    """All data sets of twelve independent rows with a class each, weighted by their chance."""
    z = np.array(list(product([0, -1, 1], repeat=12)), dtype=np.int8)
    chance = np.prod(np.where(z == 0, 0.5, 0.25), axis=1)
    fold = np.repeat([0, 1], 6)
    assert chance.sum() == pytest.approx(1)
    for seed in range(4):
        rows = planned_fold(fold, seed=seed)
        old, new, folds = two_folds_and_a_new_one(z, fold, rows)
        in_new = folds[1] == 0
        within = np.mean([old[:, fold == k].var(axis=1, ddof=1) for k in (0, 1)], axis=0)
        cells = [(old - new)[:, (fold == k) & in_new].var(axis=1, ddof=1) / 2 for k in (0, 1)]
        variance = within + 2 * np.mean(cells, axis=0)
        for i in np.random.default_rng(seed).choice(len(z), 100):  # the formula is the program
            if within[i] > 0:
                bar = swap_bar(np.stack([old[i], new[i]]), folds, method="bound")
                assert 12 * (bar["half"] / Z) ** 2 == pytest.approx(variance[i])
        truth = 12 * np.sum(chance * old.mean(axis=1) ** 2)
        assert np.sum(chance * variance) >= truth * (1 - 1e-12)


def test_one_extra_fit_draws_no_fold_by_class():
    """``compare`` and ``cross_val_ci`` with ``extra_fits=1``; all else keeps equal shares."""
    rng = np.random.default_rng(1)
    X, y = rng.normal(size=(103, 3)), np.arange(103) % 3 == 0
    A, B = LogisticRegression(), GaussianNB()
    for extra, by_class in ((1, False), (0, True), (2, True), ("seed", True)):
        both = compare(A, B, X, y, scoring="brier_score", extra_fits=extra)
        one = cross_val_ci(A, X, y, scoring="brier_score", extra_fits=extra)
        assert np.array_equal(one.folds, both.folds)
        count = np.bincount(both.folds[y & (both.folds >= 0)])
        assert (np.ptp(count) <= 1) == by_class and not any("class by class" in text for text in
                                                            both.warnings + one.warnings)
    # The folds are those of numbers, and the new one is planned without the classes.
    one = cross_val_ci(A, X, y, scoring="brier_score", extra_fits=1)
    assert np.array_equal(one.folds, cross_val_ci(Ridge(), X, X[:, 0], extra_fits=1).folds)
    held = one.folds >= 0
    folds = np.stack([one.folds, np.full(103, -1)])
    folds[1, np.flatnonzero(held)[planned_fold(one.folds[held], seed=0)]] = 0
    losses = np.zeros((2, 103))
    for t, k in [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0)]:
        test = folds[t] == k
        fitted = LogisticRegression().fit(X[~test], y[~test])
        losses[t, test] = (y[test] - fitted.predict_proba(X[test])[:, 1]) ** 2
    bar = swap_bar(losses[:, held], folds[:, held])
    limit = 1 + mu_bound(5, 20)
    half = min(bar["half"], sqrt(limit) * bar["conventional_half"])
    assert one.interval == pytest.approx((bar["estimate"] - half, bar["estimate"] + half))


def test_folds_by_class_from_the_user_get_a_warning():
    rng = np.random.default_rng(1)
    X, y, group = rng.normal(size=(103, 3)), np.arange(103) % 3 == 0, np.arange(103) // 2
    A, B = LogisticRegression(), GaussianNB()
    by_class, plain = StratifiedKFold(5, shuffle=True, random_state=0), KFold(5)

    def warned(model, target, **options):
        options = {"extra_fits": 1, "scoring": "brier_score"} | options
        results = [cross_val_ci(model, X, target, **options)]
        if model is A:
            results.append(compare(A, B, X, target, **options))
        found = {any("class by class" in text for text in one.warnings) for one in results}
        assert len(found) == 1
        return found.pop()

    label = np.zeros(103, dtype=int)
    for k, (_, test) in enumerate(by_class.split(X, y)):
        label[test] = k
    skewed = np.argsort(np.argsort(y + 0.5 * rng.random(103))) * 5 // 103
    for cv in (by_class, list(by_class.split(X, y)), label):
        assert warned(A, y, cv=cv) and not warned(A, y, cv=cv, extra_fits=2)
    assert not warned(A, rng.random(103) < 0.3, cv=plain)
    assert not warned(A, y, cv=skewed)
    assert warned(A, y, cv=GroupKFold(5), groups=group)  # there is no telling
    assert not warned(A, y, cv=5, groups=group)
    assert not warned(Ridge(), X[:, 0], cv=plain, scoring="neg_mean_squared_error")


def test_a_class_that_is_too_small_for_folds_without_a_look_at_it():
    """Two rows of a class in a hundred: some seeds put both into one fold, the old or the new."""
    X, y = np.random.default_rng(0).normal(size=(100, 2)), np.arange(100) < 2
    A, B = LogisticRegression(), GaussianNB()
    failed = 0
    for seed in range(20):
        options = dict(extra_fits=1, scoring="brier_score", random_state=seed)
        found = []
        for run, models in ((cross_val_ci, (A,)), (compare, (A, B))):
            try:
                run(*models, X, y, **options)
            except ValueError as error:
                found.append(str(error))
        assert len(found) in (0, 2) and len(set(found)) <= 1
        failed += len(found) > 0
        for words in ("no row of class True, which has 2 of 100 rows", "not drawn class by class",
                      "Use more rows", "has no guarantee"):
            assert all(words in text for text in found)
    assert failed == 8
    # The second way out.  ``cross_val_ci`` gives a bound for small samples here, without a reading.
    folds = StratifiedKFold(5, shuffle=True, random_state=0)
    result = compare(A, B, X, y, cv=folds, extra_fits=1, scoring="brier_score")
    assert any("class by class" in text for text in result.warnings)
    with pytest.raises(ValueError, match="in pairs"):
        cross_val_ci(A, X, y, extra_fits=1, scoring="roc_auc")
