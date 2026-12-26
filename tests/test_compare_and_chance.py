"""``compare`` and ``test_against_chance``: values, symmetry, p-values that match the intervals."""

import json

import numpy as np
import pytest
from scipy.stats import binomtest
from sklearn.base import clone
from sklearn.datasets import make_classification, make_regression
from sklearn.dummy import DummyRegressor
from sklearn.linear_model import LinearRegression, LogisticRegression, Ridge, RidgeClassifier
from sklearn.metrics import roc_auc_score
from sklearn.model_selection import StratifiedKFold, cross_val_score
from sklearn.neighbors import KNeighborsClassifier, KNeighborsRegressor
from sklearn.tree import DecisionTreeClassifier, DecisionTreeRegressor

import cvtrace as cv


@pytest.fixture(scope="module")
def regression():
    return make_regression(100, 6, noise=30.0, random_state=0)


@pytest.fixture(scope="module")
def binary():
    return make_classification(150, 8, n_informative=3, flip_y=0.2, random_state=2)


def test_difference_equals_that_of_the_paired_test_of_this_package(regression):
    X, y = regression
    result = cv.compare(cv.Ridge(lam=0.01), cv.Ridge(lam=1.0), X, y)
    folds = np.argsort(result.folds, kind="stable").reshape(5, 20)
    direct = cv.paired_cv_test(cv.Ridge(lam=0.01), cv.Ridge(lam=1.0), X, y, folds=folds)
    assert result.difference == pytest.approx(direct.difference)
    assert result.interval == pytest.approx(direct.interval, rel=1e-6)
    assert result.p_value == pytest.approx(direct.p_value, rel=1e-6)
    assert result.better == "A" and result.extra_fits == 0


@pytest.mark.parametrize("pair, score", [
    ((Ridge(), KNeighborsRegressor(3)), None),
    ((Ridge(), LinearRegression()), "root_mean_squared_error"),
    ((DecisionTreeRegressor(max_depth=2), DummyRegressor()), "neg_mean_absolute_error"),
    ((DecisionTreeRegressor(max_depth=3), Ridge()), "r2"),
], ids=["formula", "root", "trees", "mixed"])
def test_swapping_the_models_changes_only_the_sign(regression, pair, score):
    X, y = regression
    one = cv.compare(*pair, X, y, scoring=score)
    two = cv.compare(*pair[::-1], X, y, scoring=score)
    assert two.difference == pytest.approx(-one.difference)
    assert two.interval == pytest.approx((-one.high, -one.low))
    assert two.p_value == pytest.approx(one.p_value) and two.score_a == one.score_b
    assert {one.better, two.better} in ({"A", "B"}, {None})


def test_swapping_a_classifier_and_a_regressor_keeps_the_folds():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(200, 50))
    y = (X[:, 0] + rng.normal(size=200) > 0.8).astype(int)
    one = cv.compare(RidgeClassifier(), Ridge(), X, y, scoring="mean_squared_error")
    two = cv.compare(Ridge(), RidgeClassifier(), X, y, scoring="mean_squared_error")
    assert np.array_equal(one.folds, two.folds)
    assert two.interval == pytest.approx((-one.high, -one.low))
    assert two.p_value == pytest.approx(one.p_value)


def test_scores_are_those_of_cross_val_ci(regression):
    X, y = regression
    models = Ridge(), DecisionTreeRegressor(max_depth=2)
    for score in ("r2", "root_mean_squared_error", "mean_absolute_error"):
        both = cv.compare(*models, X, y, scoring=score)
        single = [cv.cross_val_ci(m, X, y, scoring=score, extra_fits=0) for m in models]
        assert (both.score_a, both.score_b) == pytest.approx([s.score for s in single])
        assert both.difference == pytest.approx(both.score_a - both.score_b)
        np.testing.assert_allclose(both.fold_differences,
                                   single[0].fold_scores - single[1].fold_scores)
        better = "A" if (both.difference > 0) == both.greater_is_better else "B"
        assert both.better in (better, None)


def test_root_mean_squared_errors_differ_by_the_linearised_amount(regression):
    X, y = regression
    root = cv.compare(Ridge(), Ridge(alpha=5.0), X, y, scoring="root_mean_squared_error")
    square = cv.compare(Ridge(), Ridge(alpha=5.0), X, y, scoring="mean_squared_error")
    # for two nearly equal errors the difference of the roots is that of the squares / (a + b)
    scale = root.score_a + root.score_b
    assert root.difference == pytest.approx(square.difference / scale)
    assert root.high - root.low == pytest.approx((square.high - square.low) / scale, rel=0.02)


@pytest.mark.parametrize("extra", ["auto", 0, 2, 4])
@pytest.mark.parametrize("score", ["r2", "mean_squared_error"])
def test_p_value_is_the_level_at_which_the_interval_touches_zero(regression, extra, score):
    X, y = regression
    models = DecisionTreeRegressor(max_depth=3), DecisionTreeRegressor(max_depth=2)
    result = cv.compare(*models, X, y, scoring=score, extra_fits=extra)
    assert 0 < result.p_value < 1
    for factor, inside in ((0.999, True), (1.001, False)):
        level = 1 - result.p_value * factor
        other = cv.compare(*models, X, y, scoring=score, extra_fits=extra, level=level)
        assert (other.low <= 0 <= other.high) is inside
        assert other.p_value == pytest.approx(result.p_value)


@pytest.mark.parametrize("seed", [12, 31])
def test_p_value_by_formula_matches_the_interval_in_small_samples(seed):
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(20, 3))
    y = 2 * X[:, 0] + rng.normal(size=20)
    models = KNeighborsRegressor(1), Ridge()
    result = cv.compare(*models, X, y, cv=2, scoring="mean_squared_error")
    assert result.method == "formula" and 0 < result.p_value < 1
    assert (result.p_value >= 0.05) == (result.low <= 0 <= result.high)
    for factor, inside in ((0.999, True), (1.001, False)):
        level = 1 - result.p_value * factor
        other = cv.compare(*models, X, y, cv=2, scoring="mean_squared_error", level=level)
        assert (other.low <= 0 <= other.high) is inside


def test_accuracy_agrees_with_the_exact_sign_test_if_few_rows_differ():
    truth = np.arange(200) % 2
    wrong_a, wrong_b = np.arange(200) < 20, np.arange(200) < 25  # B errs on five more rows

    def constant(wrong):
        return lambda X, y: (lambda Z: np.where(wrong, 1 - truth, truth)[Z[:, 0].astype(int)])

    X = np.arange(200.0)[:, None]
    result = cv.compare(constant(wrong_a), constant(wrong_b), X, truth)
    exact = binomtest(0, 5).pvalue
    assert result.difference == pytest.approx(0.025)
    assert result.usual_p_value < 0.05 < exact == pytest.approx(result.p_value)
    assert result.low <= 0 < result.high and result.better is None
    assert "only 5 rows tell the models apart" in str(result)


@pytest.mark.parametrize("seed", range(6))
def test_interval_for_accuracy_contains_zero_exactly_if_p_is_large(binary, seed):
    X, y = binary
    result = cv.compare(KNeighborsClassifier(1), KNeighborsClassifier(9), X, y, random_state=seed,
                        level=0.8)
    assert (result.p_value >= 1 - result.level) == (result.low <= 0 <= result.high)
    assert (result.better is None) == (result.low <= 0 <= result.high)


@pytest.mark.parametrize("right_in_b", [0, 1])
def test_a_model_that_is_always_right_beats_one_that_is_almost_never(right_in_b):
    X, y = np.arange(100.0)[:, None], np.arange(100) % 2
    labels = np.where(np.arange(100) < right_in_b, y, 1 - y)

    def constant(labels):
        return lambda X, y: (lambda Z: labels[Z[:, 0].astype(int)])

    result = cv.compare(constant(y), constant(labels), X, y)
    assert result.better == "A" and result.p_value < 1e-6
    assert 0.9 < result.low < result.difference <= result.high <= 1
    assert result.usual_high <= 1
    swapped = cv.compare(constant(labels), constant(y), X, y)
    assert swapped.better == "B" and swapped.interval == pytest.approx((-result.high, -result.low))


def test_a_model_against_itself(binary, regression):
    X, y = binary
    same = cv.compare(RidgeClassifier(), RidgeClassifier(), X, y)
    assert same.difference == 0 and same.p_value == 1 and same.low < 0 < same.high < 0.05
    X, y = regression
    same = cv.compare(DecisionTreeRegressor(), DecisionTreeRegressor(), X, y)
    assert same.interval == (0, 0) and same.p_value == 1 and same.better is None
    assert "same score" in str(same)


def test_extra_fits_are_counted_for_both_models(regression, binary):
    X, y = regression
    calls = []

    def learner(model):
        def fit(X, y):
            calls.append(1)
            return clone(model).fit(X, y).predict
        return fit

    result = cv.compare(learner(Ridge()), learner(DecisionTreeRegressor(max_depth=2)), X, y)
    assert len(calls) == 14 == result.fold_fits + result.extra_fits
    assert result.method == "two_fits"
    groups = np.repeat(np.arange(50), 2)
    grouped = cv.compare(Ridge(), DecisionTreeRegressor(max_depth=2), X, y, groups=groups)
    assert grouped.n_groups == 50 and "50 groups" in str(grouped)


@pytest.mark.parametrize("kind", [int, np.int64])
def test_an_odd_number_of_extra_fits_is_refused(regression, kind):
    X, y = regression
    models = DecisionTreeRegressor(max_depth=2), DummyRegressor()
    with pytest.raises(ValueError, match="even number"):
        cv.compare(*models, X, y, extra_fits=kind(3))
    assert cv.compare(*models, X, y, extra_fits=kind(2)).extra_fits == 4


def test_comparison_prints_and_goes_to_json(regression):
    X, y = regression
    result = cv.compare(Ridge(), DummyRegressor(), X, y)
    data = json.loads(json.dumps(result.to_dict(), allow_nan=False))
    assert data["better"] == "A" and data["difference"] == result.difference
    text = str(result)
    assert "A is better" in text and len(text.splitlines()) <= 6
    assert "better='A'" in repr(result)


def test_a_function_of_the_user_has_no_known_direction(regression):
    """The printout must not call the model with the higher cost the better one."""
    X, y = regression

    def cost(model, X, y):
        return (model.predict(X) - y) ** 2

    dear = cv.compare(DummyRegressor(), Ridge(), X, y, scoring=cost)
    assert dear.difference > 0 and "A is higher" in str(dear) and "is better" not in str(dear)
    known = cv.compare(DummyRegressor(), Ridge(), X, y, scoring="mean_squared_error")
    assert known.better == "B" and "B is better" in str(known)


def test_wrong_pairs(regression, binary):
    X, y = regression
    with pytest.raises(ValueError, match="another one of this package"):
        cv.compare(cv.Ridge(), Ridge(), X, y)
    with pytest.raises(ValueError, match="scored by"):
        cv.compare(cv.Ridge(), cv.NearestNeighbors(3, "zero_one"), X, y)
    X, y = binary
    with pytest.raises(ValueError, match="name the score"):
        cv.compare(RidgeClassifier(), Ridge(), X, y)


# ------------------------------------------------------------------------------------------- chance
def test_chance_statistics_equal_the_textbook_ones(binary):
    X, y = binary
    y = np.random.default_rng(0).permutation(np.arange(150) % 2)
    folds = StratifiedKFold(5, shuffle=True, random_state=0)
    model = RidgeClassifier(alpha=5.0)
    result = cv.test_against_chance(model, X, y, cv=folds)
    accuracy = cross_val_score(model, X, y, cv=folds)
    np.testing.assert_allclose(result.fold_scores, accuracy)
    usual = (accuracy.mean() - 0.5) / np.sqrt(0.25 / 150)
    assert result.statistic == pytest.approx(usual / np.sqrt(1 + 2 / np.pi))
    assert result.chance == 0.5 and result.factor == pytest.approx(1.2793, abs=1e-4)
    area = cv.test_against_chance(model, X, y, cv=folds, scoring="roc_auc")
    theirs = [roc_auc_score(
        y[test], clone(model).fit(X[train], y[train]).decision_function(X[test]))
        for train, test in folds.split(X, y)]
    np.testing.assert_allclose(area.fold_scores, theirs)
    usual = (np.mean(theirs) - 0.5) / np.sqrt(31 / (3 * 30**2) / 5)
    assert area.statistic == pytest.approx(usual / np.sqrt(1 + 3 / np.pi))


@pytest.mark.parametrize("score, factor", [("accuracy", 1.28), ("roc_auc", 1.40)])
def test_false_alarms_without_signal(score, factor):
    rng = np.random.default_rng(3)
    usual, corrected, labels = [], [], np.arange(100) % 2
    for seed in range(400):
        X = rng.normal(size=(100, 200))
        result = cv.test_against_chance(RidgeClassifier(), X, labels, scoring=score,
                                        random_state=seed)
        usual.append(result.usual_p_value < 0.05)
        corrected.append(result.p_value < 0.05)
    assert result.factor == pytest.approx(factor, abs=0.005)
    assert np.mean(usual) > 0.075 and np.mean(corrected) < 0.08


def test_probabilities_and_functions_give_the_same_ranking(binary):
    X, y = binary
    model = LogisticRegression()
    one = cv.test_against_chance(model, X, y, scoring="roc_auc")
    two = cv.test_against_chance(
        lambda X, y: clone(model).fit(X, y).predict_proba, X, y, scoring="roc_auc")
    assert one.p_value == pytest.approx(two.p_value) and one.p_value < 0.001
    tree = cv.test_against_chance(DecisionTreeClassifier(max_depth=2), X, y, scoring="roc_auc")
    assert 0.5 < tree.score < 1


def test_unequal_classes_and_groups_use_the_largest_factor(binary):
    X, _ = binary
    y = (np.arange(150) % 5 == 0).astype(int)
    rare = cv.test_against_chance(RidgeClassifier(), X, y)
    assert rare.chance == pytest.approx(0.8) and rare.factor == pytest.approx(
        np.sqrt(1 + cv.mu_bound(5, 30)))
    assert "unequal size" in str(rare)
    three = cv.test_against_chance(RidgeClassifier(), X, np.arange(150) % 3)
    assert three.chance == pytest.approx(1 / 3) and "3 classes" in str(three)
    grouped = cv.test_against_chance(RidgeClassifier(), X, np.arange(150) // 3 % 2,
                                     groups=np.arange(150) // 3)
    assert "groups" in str(grouped) and 0 <= grouped.p_value <= 1


def test_chance_test_refuses_what_it_cannot_do(regression, binary):
    X, y = regression
    with pytest.raises(ValueError, match="DummyRegressor"):
        cv.test_against_chance(Ridge(), X, y)
    X, y = binary
    with pytest.raises(ValueError, match="DummyClassifier"):
        cv.test_against_chance(RidgeClassifier(), X, y, scoring="log_loss")
    with pytest.raises(ValueError, match="two classes"):
        cv.test_against_chance(RidgeClassifier(), X, np.arange(150) % 3, scoring="roc_auc")


def test_chance_test_prints_and_is_not_collected_by_pytest(binary):
    X, y = binary
    result = cv.test_against_chance(RidgeClassifier(), X, y)
    assert "for guessing" in str(result) and "ChanceTest(accuracy=" in repr(result)
    assert json.dumps(result.to_dict(), allow_nan=False)
    assert cv.test_against_chance.__test__ is False
