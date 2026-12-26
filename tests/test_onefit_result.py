"""What ``onefit_bar`` and ``onefit_from_losses`` return: a dictionary that states its verdict."""

import copy
import json
import pickle

import numpy as np
import pytest
from sklearn.dummy import DummyClassifier
from sklearn.linear_model import Ridge
from sklearn.model_selection import KFold
from sklearn.naive_bayes import GaussianNB

from cvtrace import onefit_bar, onefit_from_losses, planned_fold
from cvtrace.onefit import OneFitResult

KEYS = ["estimate", "low", "high", "half", "within", "reading", "critical", "extra_fits",
        "balanced"]


def result(low, high, critical=2.05, **more):
    return OneFitResult(estimate=(low + high) / 2, low=low, high=high, half=(high - low) / 2,
                        critical=critical, **more)


@pytest.fixture(scope="module")
def data():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(200, 3))
    return X, (X[:, 0] + rng.normal(size=200) > 0).astype(int)


@pytest.mark.parametrize("low, high, better", [
    (0.5, 1.0, "A"), (-1.0, -0.5, "B"), (-1.0, 1.0, None), (0.0, 1.0, None), (-1.0, 0.0, None),
    (2.0**-40, 1.0, "A"), (-1.0, -(2.0**-40), "B"), (0.5, 0.5, None), (-0.5, -0.5, None)])
def test_the_verdict_is_the_side_on_which_the_whole_interval_lies(low, high, better):
    bar, other = result(low, high), {"A": "B", "B": "A", None: None}[better]
    assert (bar.better, bar.decision) == (better, better or "undecided")
    bar.greater_is_better = False  # a difference of losses
    assert (bar.better, bar.decision) == (other, other or "undecided")
    assert str(bar).endswith(f"{other} is ahead" if other else "undecided")


@pytest.mark.parametrize("low, high, line", [
    (0.0199, 0.0961, "+0.058, 95% interval [+0.020, +0.096]: A is ahead"),
    (-0.009, 0.029, "+0.010, 95% interval [-0.009, +0.029]: undecided"),
    (1448.2, 2407.9, "+1928, 95% interval [+1448, +2408]: A is ahead"),
    (-0.00031, -0.00011, "-0.00021, 95% interval [-0.00031, -0.00011]: B is ahead"),
    (0.25, 0.25, "+0.250, interval of width zero, which means nothing: undecided")])
def test_one_line_with_two_digits_of_half_the_length(low, high, line):
    assert str(result(low, high)) == line


def test_the_line_calls_only_the_default_critical_value_95_percent():
    assert "95% interval [" in str(result(1.0, 2.0))
    assert "interval with critical value 1.96 [" in str(result(1.0, 2.0, critical=1.96))


def test_it_is_the_dictionary_of_before(data):
    bar = onefit_bar(GaussianNB(), DummyClassifier(), *data)
    assert isinstance(bar, dict) and list(bar) == KEYS
    plain = dict(bar)
    assert type(plain) is type({**bar}) is type(bar | {}) is dict and plain == bar
    assert json.loads(json.dumps(bar)) == plain and repr(bar) == repr(plain)
    assert "better" not in bar  # a key of onefit_from_losses only
    for twin in (pickle.loads(pickle.dumps(bar)), copy.copy(bar), copy.deepcopy(bar)):
        assert type(twin) is OneFitResult and twin == bar and str(twin) == str(bar)


def test_every_entry_is_an_attribute(data):
    bar = onefit_bar(GaussianNB(), DummyClassifier(), *data)
    assert all(getattr(bar, name) == bar[name] and name in dir(bar) for name in KEYS)
    assert {"better", "decision"} <= set(dir(bar)) and not hasattr(bar, "p_value")
    with pytest.raises(AttributeError, match="'OneFitResult' object has no attribute 'hihg'"):
        _ = bar.hihg
    with pytest.raises(AttributeError):  # it would differ from the entry
        bar.low = 0.0


def test_scores_and_losses_name_the_same_learner(data):
    A, B = GaussianNB(), DummyClassifier(strategy="prior")
    for models, name in (((A, B), "A"), ((B, A), "B"), ((A, A), None)):
        if name is None:
            with pytest.warns(RuntimeWarning, match="width zero"):
                found = [onefit_bar(*models, *data, scoring="brier_score")]
        else:
            found = [onefit_bar(*models, *data, scoring=s)
                     for s in ("brier_score", "neg_brier_score", "accuracy")]
            assert np.sign(found[0].estimate) == -np.sign(found[1].estimate) != 0
        assert {bar.better for bar in found} == {name}
        assert {bar.decision for bar in found} == {name or "undecided"}


def test_a_function_of_the_user_may_be_a_cost(data):
    """The higher value counts as better, and the line says no more than "higher"."""
    def share_wrong(model, X, y):
        return (model.predict(X) != y).astype(float)

    bar = onefit_bar(DummyClassifier(), GaussianNB(), *data, scoring=share_wrong)
    assert bar.better == "A" and str(bar).endswith("A is higher")


def test_the_same_verdict_from_losses():
    rng = np.random.default_rng(1)
    fold = rng.permutation(200) % 5
    rows = planned_fold(fold)
    a, b = rng.normal(size=(2, 200)) + [[0.0], [2.0]]
    bar = onefit_from_losses(a, b, fold, a[rows], b[rows], rows)
    assert type(bar) is OneFitResult and list(bar) == [*KEYS, "better"]
    assert bar.estimate < 0 and bar["better"] == bar.better == bar.decision == "A"
    assert str(bar).endswith("A is ahead")
    tie = onefit_from_losses(a, a[::-1], fold, a[rows], a[::-1][rows], rows)
    assert (tie["better"], tie.better, tie.decision) == (None, None, "undecided")


def test_messages_say_what_to_use_instead(data):
    for cv in (KFold(5), [(np.arange(100), np.arange(100, 200))], np.arange(200) % 5):
        with pytest.raises(ValueError, match="cv must be an integer.*use onefit_from_losses"):
            onefit_bar(Ridge(1), Ridge(9), *data, cv=cv)
    with pytest.raises(ValueError, match="^cv must be an integer, got 5.0$"):
        onefit_bar(Ridge(1), Ridge(9), *data, cv=5.0)
    for score, name in (("r2", "R squared"), ("roc_auc", "AUC")):
        with pytest.raises(ValueError, match=f"{name} is not a mean over rows.*use compare"):
            onefit_bar(GaussianNB(), DummyClassifier(), *data, scoring=score)
