"""``onefit_from_losses``: the interval of ``onefit_bar`` from losses, and whom it favours."""

import inspect
import warnings
from math import sqrt

import numpy as np
import pytest
from scipy.stats import norm
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.naive_bayes import GaussianNB
from sklearn.tree import DecisionTreeRegressor

from cvtrace import onefit_bar, onefit_from_losses, planned_fold, swap_bar


@pytest.mark.parametrize("shift", [0.0, 1e8, -1e9])
def test_constant_shift_on_shared_rows_preserves_variance(shift):
    folds = np.repeat(np.arange(5), 20)
    rows = np.flatnonzero(np.arange(100) % 20 < 4)
    a = np.arange(100) % 2
    b = np.zeros(100)
    again = a[rows] + np.tile([-1.0, 1.0], 10) + shift
    bar = onefit_from_losses(a, b, folds, again, b[rows], rows)
    assert bar.reading == pytest.approx(10 / 3)
    assert bar.half == pytest.approx(2.05 * sqrt((5 / 19 + 10 / 3) / 100))


def example(K, b, spare=0, seed=0, change=0.4):
    """Losses of two learners on random folds, with ``spare`` rows that train every model."""
    rng = np.random.default_rng(seed)
    fold = rng.permutation(np.r_[np.arange(K * b) % K, np.full(spare, -1)])
    scored = np.flatnonzero(fold >= 0)
    rows = scored[planned_fold(fold[scored], seed=seed)]
    old = rng.normal(size=(2, len(fold))) + [[1.0], [1.2]]
    new = old[:, rows] + rng.normal(scale=change, size=(2, b))
    return dict(losses_a=old[0], losses_b=old[1], fold=fold, new_losses_a=new[0],
                new_losses_b=new[1], new_rows=rows)


def by_hand(losses_a, losses_b, fold, new_losses_a, new_losses_b, new_rows, critical=2.05):
    """The estimate and half the length, from the definition with the weights of the cells."""
    d, K, cells = losses_a - losses_b, fold.max() + 1, []
    change = d[new_rows] - (new_losses_a - new_losses_b)
    b, N = np.sum(fold == 0), np.sum(fold >= 0)
    D = np.mean([d[fold == k].var(ddof=1) for k in range(K)])
    for k in range(K):
        own = change[fold[new_rows] == k]
        if len(own):
            half_change = own.var(ddof=1) / 2 if len(own) > 1 else own[0] ** 2 / 2
            cells.append((len(own), half_change))
    a, v = np.array(cells).T
    reading = (N - b) * np.sum(a * v) / np.sum(a * (b - a))
    return d[fold >= 0].mean(), critical * sqrt((D + reading) / N)


@pytest.mark.parametrize("K, b, spare", [(2, 4, 0), (5, 40, 0), (10, 20, 0),  # equal cells
                                         (5, 11, 0), (10, 25, 4), (5, 40, 2),
                                         (10, 10, 0), (10, 4, 3), (3, 5, 1)])
def test_the_interval_is_the_definition(K, b, spare):
    for seed in range(10):
        data = example(K, b, spare, seed)
        bar, (estimate, half) = onefit_from_losses(**data), by_hand(**data)
        assert bar["estimate"] == pytest.approx(estimate, rel=1e-10)
        assert bar["half"] == pytest.approx(half, rel=1e-10)
        assert (bar["low"], bar["high"]) == (bar["estimate"] - bar["half"],
                                             bar["estimate"] + bar["half"])
        assert bar["balanced"] is (spare == 0 and b % K == 0 and b >= 2 * K)
        assert bar["extra_fits"] == 2 and bar["critical"] == 2.05


TREE = DecisionTreeRegressor(max_depth=3, random_state=0)
SCORES = {"neg_mean_squared_error": (Ridge(1.0), TREE),
          "accuracy": (LogisticRegression(), GaussianNB()),
          "neg_brier_score": (LogisticRegression(), GaussianNB())}


@pytest.mark.parametrize("scoring", SCORES)
@pytest.mark.parametrize("rows, K", [(200, 5), (103, 5), (100, 10)])
def test_the_same_as_onefit_bar_but_for_the_sign(rows, K, scoring):
    """Losses here and scores there; the folds are those that ``onefit_bar`` draws."""
    rng, b = np.random.default_rng(rows), rows // K
    X = rng.normal(size=(rows, 3))
    y = X[:, 0] + rng.normal(size=rows)
    if scoring != "neg_mean_squared_error":
        y = (y > 0).astype(int)

    def losses(model, test):
        fitted = model.fit(X[~test], y[~test])
        if scoring == "neg_brier_score":
            return (fitted.predict_proba(X[test])[:, 1] - y[test]) ** 2
        guess = fitted.predict(X[test])
        return guess != y[test] if scoring == "accuracy" else (guess - y[test]) ** 2

    seed, models = 3, SCORES[scoring]
    order, fold = np.random.default_rng(seed).permutation(rows), np.full(rows, -1)
    fold[order[rows - K * b:]] = np.arange(K * b) % K
    scored = np.flatnonzero(fold >= 0)
    new_rows = scored[planned_fold(fold[scored], seed=seed)]
    old, new = np.zeros((2, rows)), []
    for i, model in enumerate(models):
        for k in range(K):
            old[i, fold == k] = losses(model, fold == k)
        new.append(losses(model, np.isin(np.arange(rows), new_rows)))  # booleans for the accuracy
    mine = onefit_from_losses(*old, fold, *new, new_rows)
    bar = onefit_bar(*models, X, y, cv=K, scoring=scoring, random_state=seed,
                     shuffle_train_rows=False)
    assert [mine[name] for name in ("half", "within", "reading")] == pytest.approx(
        [bar[name] for name in ("half", "within", "reading")], rel=1e-9, abs=1e-12)
    assert [mine[name] for name in ("estimate", "low", "high")] == pytest.approx(
        [-bar[name] for name in ("estimate", "high", "low")], rel=1e-9, abs=1e-12)
    assert list(mine) == [*bar, "better"]
    assert all(mine[name] == bar[name] for name in ("critical", "extra_fits", "balanced"))


# ----------------------------------------------------------------------- A, B, or neither
def exact_example(shift):
    """Two folds of eight rows.  ``D`` is 4, nothing changes: half the length is ``critical / 2``.

    All numbers are exact in binary.  The mean loss of A minus that of B is ``shift``."""
    d, fold = np.tile([3.0, -3, 1, -1, 2, -2, 0, 0], 2), np.repeat([0, 1], 8)
    rows = np.array([0, 1, 2, 3, 8, 9, 10, 11])
    return dict(losses_a=d + shift, losses_b=np.zeros(16), fold=fold,
                new_losses_a=(d + shift)[rows], new_losses_b=np.zeros(8), new_rows=rows)


@pytest.mark.parametrize("shift, better", [
    (-1.25, "A"), (-1 - 2.0**-40, "A"), (-1.0, None), (-1 + 2.0**-40, None), (0.0, None),
    (1 - 2.0**-40, None), (1.0, None), (1 + 2.0**-40, "B"), (1.25, "B")])
def test_the_favoured_learner_is_the_one_on_whose_side_the_whole_interval_lies(shift, better):
    bar = onefit_from_losses(**exact_example(shift), critical=2.0)
    assert (bar["low"], bar["high"], bar["better"]) == (shift - 1, shift + 1, better)


def test_an_end_at_zero_and_the_default_critical_value():
    """Half the length is 1.025 by default; the critical value decides, not the estimate."""
    data = exact_example(-1.01)
    assert onefit_from_losses(**data)["better"] is None
    assert onefit_from_losses(**data, critical=1.96)["better"] == "A"
    assert onefit_from_losses(**data)["half"] == 2.05 / 2


@pytest.mark.parametrize("method", ["bound", "envelope"])
def test_the_learners_can_change_places(method):
    seen = set()
    for seed in range(40):
        data = example(5, 20, seed=seed)
        names = ("losses_a", "losses_b", "new_losses_a", "new_losses_b")
        swapped = data | {name: data[name[:-1] + "ba"["ab".index(name[-1])]] for name in names}
        one, two = (onefit_from_losses(**d, method=method) for d in (data, swapped))
        assert (one["estimate"], one["low"], one["high"]) == (
            -two["estimate"], -two["high"], -two["low"])
        assert one["better"] == {"A": "B", "B": "A", None: None}[two["better"]]
        assert one["better"] == ("A" if one["high"] < 0 else "B" if one["low"] > 0 else None)
        seen.add(one["better"])
    assert None in seen and len(seen) > 1


@pytest.mark.parametrize("gap", [0.0, 0.5])
def test_an_interval_of_width_zero_favours_nobody(gap):
    """The losses differ by a constant, or not at all: the interval means nothing."""
    data = example(5, 10)
    data |= {"losses_b": np.zeros(50), "losses_a": np.full(50, gap),
             "new_losses_b": np.zeros(10), "new_losses_a": np.full(10, gap)}
    for method in ("bound", "envelope"):
        with pytest.warns(RuntimeWarning, match="width zero and means nothing") as caught:
            bar = onefit_from_losses(**data, method=method)
        assert caught[0].filename == __file__
        assert (bar["estimate"], bar["half"], bar["better"]) == (gap, 0, None)


# ------------------------------------------------------------------- defaults and conventions
def test_the_defaults_are_those_of_onefit_bar():
    ours, theirs = (inspect.signature(f).parameters for f in (onefit_from_losses, onefit_bar))
    for name, value in (("critical", 2.05), ("method", "bound")):
        assert ours[name].default == theirs[name].default == value
    data = example(5, 20, change=1.0)  # with little change the two methods give one number
    usual = onefit_from_losses(**data)
    assert usual == onefit_from_losses(**data, critical=2.05, method="bound")
    shorter = onefit_from_losses(**data, method="envelope")
    assert list(shorter) == list(usual) and shorter["half"] < usual["half"]
    assert all(shorter[name] == usual[name] for name in ("estimate", "within", "reading"))
    folds = np.full((2, 100), -1)
    folds[0], folds[1, data["new_rows"]] = data["fold"], 0
    d = np.zeros((2, 100))
    d[0] = data["losses_a"] - data["losses_b"]
    d[1, data["new_rows"]] = data["new_losses_a"] - data["new_losses_b"]
    for method, bar in (("bound", usual), ("envelope", shorter)):
        same = swap_bar(d, folds, level=1 - 2 * norm.sf(2.05), method=method)
        assert bar["half"] == pytest.approx(same["half"], rel=1e-12)


def test_rows_that_train_every_model_are_not_used_and_the_new_rows_have_no_order():
    data = example(5, 20, spare=3)
    bar, spare = onefit_from_losses(**data), data["fold"] < 0
    assert bar["balanced"] is False
    for value in (np.nan, np.inf, 1e9):
        other = {name: np.where(spare, value, data[name]) for name in ("losses_a", "losses_b")}
        assert onefit_from_losses(**data | other) == bar
    without = {name: data[name][~spare] for name in ("losses_a", "losses_b", "fold")}
    without["new_rows"] = np.cumsum(~spare)[data["new_rows"]] - 1
    assert onefit_from_losses(**data | without) == bar | {"balanced": True}
    order = np.random.default_rng(0).permutation(20)
    turned = {name: data[name][order] for name in ("new_losses_a", "new_losses_b", "new_rows")}
    assert onefit_from_losses(**data | turned) == bar
    lists = {name: value.tolist() for name, value in data.items()}
    assert onefit_from_losses(**lists) == bar


def test_a_new_fold_with_cells_of_one_row():
    data = example(4, 7)
    fold = data["fold"]
    rows = np.r_[[np.flatnonzero(fold == k)[0] for k in range(3)], np.flatnonzero(fold == 3)[:4]]
    data["new_rows"] = rows
    bar, (estimate, half) = onefit_from_losses(**data), by_hand(**data)
    assert [bar["estimate"], bar["half"]] == pytest.approx([estimate, half], rel=1e-10)
    # one row from every old fold: equal cells, but too small to be called balanced
    data = example(4, 4)
    data["new_rows"] = np.array([np.flatnonzero(data["fold"] == k)[1] for k in range(4)])
    bar, (estimate, half) = onefit_from_losses(**data), by_hand(**data)
    assert [bar["estimate"], bar["half"]] == pytest.approx([estimate, half], rel=1e-10)
    assert bar["balanced"] is False


# -------------------------------------------------------------------------------------- errors
@pytest.mark.parametrize("change, words", [
    (lambda d: {"losses_a": d["losses_a"][:-1]}, "losses_a must hold one loss per row, shape"),
    (lambda d: {"new_losses_b": d["losses_b"]}, "new_losses_b must hold one loss per row, shape"),
    (lambda d: {"losses_b": np.where(d["fold"] == 1, np.nan, 0)}, "losses_b contain NaN"),
    (lambda d: {"new_losses_a": np.full(20, np.inf)}, "new_losses_a contain NaN or infinite"),
    (lambda d: {"fold": d["fold"] + 0.5}, "one integer label per row"),
    (lambda d: {"fold": d["fold"] == 1}, "one integer label per row"),
    (lambda d: {"fold": d["fold"] - 2}, "one integer label per row"),
    (lambda d: {"fold": np.arange(100) % 7}, "have one size"),
    (lambda d: {"fold": d["fold"] + 1}, "labelled 0..K-1"),
    (lambda d: {"fold": np.zeros(100, dtype=int)}, "labelled 0..K-1"),
    (lambda d: {"new_rows": np.isin(np.arange(100), d["new_rows"])}, "numbers of the rows"),
    (lambda d: {"new_rows": d["new_rows"] / 1.0}, "numbers of the rows"),
    (lambda d: {"new_rows": d["new_rows"][:-1]}, "20 different rows between 0 and 99"),
    (lambda d: {"new_rows": np.r_[d["new_rows"][:-1], d["new_rows"][0]]}, "20 different rows"),
    (lambda d: {"new_rows": d["new_rows"] - 100}, "20 different rows between 0 and 99"),
    (lambda d: {"new_rows": d["new_rows"] + 100}, "20 different rows between 0 and 99"),
    (lambda d: {"new_rows": np.flatnonzero(d["fold"] == 2)}, "fold 2 once more"),
    (lambda d: {"critical": 0}, "critical must be positive"),
    (lambda d: {"critical": np.nan}, "critical must be finite"),
    (lambda d: {"method": "curve"}, "'bound' or 'envelope', not 'curve'"),
])
def test_what_does_not_fit_together_is_an_error(change, words):
    data = example(5, 20)
    with pytest.raises(ValueError, match=words):
        onefit_from_losses(**data | change(data))


def test_a_new_row_that_trains_every_model_is_an_error():
    data = example(5, 20, spare=2)
    data["new_rows"] = np.r_[data["new_rows"][1:], np.flatnonzero(data["fold"] < 0)[0]]
    with pytest.raises(ValueError, match="a row that trains every model"):
        onefit_from_losses(**data)


@pytest.mark.parametrize("K, b, spare", [(5, 20, 1), (5, 11, 0), (5, 5, 0), (10, 10, 0)])
def test_the_envelope_needs_equal_cells(K, b, spare):
    data = example(K, b, spare)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        assert onefit_from_losses(**data)["half"] > 0
    with pytest.raises(ValueError, match="'envelope' needs a new fold with equally many rows"):
        onefit_from_losses(**data, method="envelope")
