"""``cross_val_ci``: formulas against refits, scores against scikit-learn, and the printout."""

import json

import numpy as np
import pytest
from sklearn.base import clone
from sklearn.cluster import KMeans
from sklearn.datasets import make_classification, make_regression
from sklearn.ensemble import (
    BaggingRegressor,
    GradientBoostingClassifier,
    RandomForestClassifier,
    RandomForestRegressor,
)
from sklearn.kernel_ridge import KernelRidge
from sklearn.linear_model import (
    LinearRegression,
    LogisticRegression,
    PoissonRegressor,
    Ridge,
    RidgeClassifier,
)
from sklearn.metrics import accuracy_score, make_scorer, mean_squared_error
from sklearn.model_selection import GroupKFold, KFold, StratifiedKFold, cross_val_score
from sklearn.neighbors import KNeighborsClassifier, KNeighborsRegressor
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.tree import DecisionTreeClassifier, DecisionTreeRegressor

import cvtrace as cv
from cvtrace._formulas import find_formula
from cvtrace._scoring import ROW_SCORES


@pytest.fixture(scope="module")
def regression():
    X, y = make_regression(60, 4, noise=20.0, random_state=0)
    return X, y


@pytest.fixture(scope="module")
def classes():
    return make_classification(90, 6, n_informative=4, n_classes=3, random_state=1)


@pytest.fixture(scope="module")
def binary():
    return make_classification(100, 6, n_informative=3, flip_y=0.2, random_state=2)


FORMULAS = [
    (Ridge(alpha=2.0), "neg_mean_squared_error"),
    (Ridge(alpha=0.5, fit_intercept=False), "neg_mean_absolute_error"),
    (LinearRegression(), "neg_mean_squared_error"),
    (KernelRidge(alpha=0.3, kernel="rbf", gamma=0.05), "neg_mean_squared_error"),
    (KNeighborsRegressor(3), "neg_mean_squared_error"),
    (KNeighborsRegressor(4, weights="distance"), "neg_mean_absolute_error"),
]


@pytest.mark.parametrize("model, score", FORMULAS, ids=lambda v: str(v)[:24])
def test_deletions_equal_refits_for_regressors(regression, model, score):
    X, y = regression
    X, y = X[:30], y[:30]
    make = find_formula(model, "predict")
    fitted, new = make(X[:22], y[:22]), X[22:]
    np.testing.assert_allclose(fitted.output(new), clone(model).fit(X[:22], y[:22]).predict(new))
    table = fitted.deleted(new, np.arange(22))
    for j in range(22):
        rest = np.delete(np.arange(22), j)
        np.testing.assert_allclose(table[:, j], clone(model).fit(X[rest], y[rest]).predict(new),
                                   rtol=1e-7, atol=1e-7)


@pytest.mark.parametrize("model", [Ridge(alpha=1e-3), Ridge(alpha=1e-3, fit_intercept=False),
                                   LinearRegression(fit_intercept=False)], ids=str)
def test_deletions_equal_refits_with_more_features_than_rows(model):
    rng = np.random.default_rng(3)
    d = 6 if isinstance(model, LinearRegression) else 40
    X, y = rng.normal(size=(20, d)), rng.normal(size=20)
    fitted = find_formula(model, "predict")(X[:14], y[:14])
    table = fitted.deleted(X[14:], np.arange(14))
    for j in range(14):
        rest = np.delete(np.arange(14), j)
        np.testing.assert_allclose(table[:, j], clone(model).fit(X[rest], y[rest]).predict(X[14:]),
                                   rtol=1e-6)


@pytest.mark.parametrize("needs", ["predict", "proba"])
@pytest.mark.parametrize("model", [
    KNeighborsClassifier(3), KNeighborsClassifier(6, weights="distance"), RidgeClassifier(alpha=3),
], ids=str)
def test_deletions_equal_refits_for_classifiers(classes, model, needs):
    X, y = classes
    if isinstance(model, RidgeClassifier) and needs == "proba":
        assert find_formula(model, needs) is None
        return
    names = np.array(["a", "b", "c"])[y]
    fitted = find_formula(model, needs)(X[:60], names[:60])
    table = fitted.deleted(X[60:], np.arange(60))
    for j in range(60):
        rest = np.delete(np.arange(60), j)
        refit = clone(model).fit(X[rest], names[rest])
        if needs == "predict":
            np.testing.assert_array_equal(table[:, j], refit.predict(X[60:]))
        else:
            np.testing.assert_allclose(table[:, j], refit.predict_proba(X[60:]), atol=1e-12)


def test_deletions_of_ridge_classifier_scores(binary):
    X, y = binary
    model = RidgeClassifier(alpha=1.0)
    fitted = find_formula(model, "predict")(X[:70], y[:70])
    rest = np.arange(1, 70)
    np.testing.assert_allclose(fitted._raw_deleted(X[70:], [0]).reshape(-1),
                               clone(model).fit(X[rest], y[rest]).decision_function(X[70:]))


@pytest.mark.parametrize("model", [
    RandomForestRegressor(60, random_state=0), BaggingRegressor(random_state=0, n_estimators=60),
    BaggingRegressor(LinearRegression(), n_estimators=60, max_features=0.5, random_state=0),
], ids=lambda m: type(m).__name__)
def test_forest_without_a_row_is_the_average_of_the_trees_that_never_saw_it(regression, model):
    X, y = regression
    fitted = find_formula(model, "predict")(X[:40], y[:40])
    forest = clone(model).fit(X[:40], y[:40])
    np.testing.assert_allclose(fitted.output(X[40:]), forest.predict(X[40:]))
    table = fitted.deleted(X[40:], np.array([7, 11]))
    for j, row in enumerate((7, 11)):
        free = [i for i, rows in enumerate(forest.estimators_samples_) if row not in rows]
        features = getattr(forest, "estimators_features_", None)
        parts = [forest.estimators_[i].predict(
            X[40:] if features is None else X[40:][:, features[i]]) for i in free]
        np.testing.assert_allclose(table[:, j], np.mean(parts, axis=0))


@pytest.mark.parametrize("model, score, loss", [
    (Ridge(alpha=2.0), "mean_squared_error", "squared"),
    (KNeighborsRegressor(3), "mean_absolute_error", "absolute"),
    (LinearRegression(), "mean_squared_error", "squared"),
], ids=["ridge", "neighbours", "least squares"])
def test_covariance_between_folds_equals_that_of_all_refits(regression, model, score, loss):
    X, y = regression
    result = cv.cross_val_ci(model, X[:30], y[:30], cv=3, scoring=score)
    folds = np.argsort(result.folds, kind="stable").reshape(3, 10)
    every = cv.cv_trace(clone(model), X[:30], y[:30], loss=loss, folds=folds, method="refit")
    assert every.n_extra_fits == 60 and result.method == "formula" and result.extra_fits == 0
    np.testing.assert_allclose(result.values, every.losses)
    np.testing.assert_allclose(result.ratio, every.C / every.D, rtol=1e-6)
    np.testing.assert_allclose(result.interval, np.clip(every.interval(), 0, None), rtol=1e-6)


def test_covariance_of_accuracy_equals_that_of_all_refits(binary):
    X, y = binary
    model = KNeighborsClassifier(3)
    result = cv.cross_val_ci(model, X[:60], y[:60], cv=3)
    folds = np.argsort(result.folds, kind="stable").reshape(3, 20)
    every = cv.cv_trace(clone(model), X[:60], y[:60], loss="zero_one", folds=folds,
                        method="refit")
    np.testing.assert_allclose(1 - result.score, every.estimate)
    np.testing.assert_allclose(result.ratio, every.C / every.D, rtol=1e-6)


# --------------------------------------------------------------------------------- scores and folds
CLASSIFIERS = [DecisionTreeClassifier(max_depth=3, random_state=0), RidgeClassifier(),
               KNeighborsClassifier(), RandomForestClassifier(40, random_state=0)]


@pytest.mark.parametrize("model", CLASSIFIERS, ids=lambda m: type(m).__name__)
def test_fold_scores_are_those_of_cross_val_score(classes, model):
    X, y = classes
    result = cv.cross_val_ci(model, X, y)
    theirs = cross_val_score(model, X, y, cv=result.splits())
    np.testing.assert_allclose(result.fold_scores, theirs)
    assert result.score == pytest.approx(theirs.mean())


@pytest.mark.parametrize("score", sorted(name for name in ROW_SCORES if name.startswith("neg_"))
                         + ["r2"])
def test_every_score_of_scikit_learn_has_its_value(score, regression, classes):
    if score in ("neg_log_loss", "neg_brier_score"):
        X, y = classes
        model = LogisticRegression()
        if score == "neg_brier_score":
            X, y = X[y < 2], y[y < 2]
    else:
        X, y = regression
        y = np.exp(y / 60)
        model = make_pipeline(StandardScaler(), PoissonRegressor(alpha=0.1))
    result = cv.cross_val_ci(model, X, y, scoring=score)
    theirs = cross_val_score(model, X, y, cv=result.splits(), scoring=score)
    np.testing.assert_allclose(result.fold_scores, theirs, rtol=1e-7)
    assert result.low <= result.score <= result.high and result.greater_is_better
    if score.startswith("neg_"):
        loss = cv.cross_val_ci(model, X, y, scoring=score[4:])
        assert loss.score == pytest.approx(-result.score) and not loss.greater_is_better
        assert loss.interval == pytest.approx((-result.high, -result.low))


def test_r_squared_uses_one_denominator_for_all_folds(regression):
    X, y = regression
    result = cv.cross_val_ci(Ridge(), X, y)
    error = cv.cross_val_ci(Ridge(), X, y, scoring="mean_squared_error")
    assert result.score == pytest.approx(1 - error.score / np.var(y))
    assert np.mean(result.values) == pytest.approx(result.score)


def test_scorer_objects_and_functions(regression):
    X, y = regression
    model = DecisionTreeRegressor(max_depth=3, random_state=0)
    named = cv.cross_val_ci(model, X, y, scoring="neg_mean_squared_error")
    scorer = make_scorer(mean_squared_error, greater_is_better=False)
    assert cv.cross_val_ci(model, X, y, scoring=scorer).interval == named.interval
    loss = cv.cross_val_ci(model, X, y, scoring=make_scorer(mean_squared_error))
    assert loss.score == pytest.approx(-named.score)

    def within_ten(fitted, X, y):
        return np.abs(fitted.predict(X) - y) < 10

    share = cv.cross_val_ci(model, X, y, scoring=within_ten)
    assert share.metric == "within_ten" and 0 < share.score < 1
    with pytest.raises(ValueError, match="one value per row"):
        cv.cross_val_ci(model, X, y, scoring=make_scorer(np.max))
    with pytest.raises(ValueError, match="do not average"):
        cv.cross_val_ci(model, X, y, scoring=lambda m, X, y: 0.5)
    with pytest.raises(ValueError, match="unknown or unsupported"):
        cv.cross_val_ci(model, X, y, scoring="nonsense")


def test_left_over_rows_train_every_model_and_are_never_scored(binary):
    X, y = binary
    sizes = []

    def fit(X_train, y_train):
        sizes.append(len(X_train))
        return DecisionTreeClassifier(max_depth=2, random_state=0).fit(X_train, y_train).predict

    result = cv.cross_val_ci(fit, X[:98], y[:98], extra_fits=0)
    assert sizes == [98 - 19] * 5
    assert result.n_rows == 98 and result.n_scored == 95
    assert np.sum(result.folds == -1) == np.sum(np.isnan(result.values)) == 3
    assert np.nanmean(result.values) == pytest.approx(result.score)
    assert "3 rows beyond folds of equal size" in str(result)


def test_classes_have_equal_shares_in_all_folds(binary):
    X, y = binary
    result = cv.cross_val_ci(RidgeClassifier(), X, y)
    share = [y[result.folds == k].sum() for k in range(5)]
    assert max(share) - min(share) <= 1


@pytest.mark.parametrize("splitter", [KFold(4), StratifiedKFold(5, shuffle=True, random_state=1)],
                         ids=str)
def test_splitters_and_lists_of_splits(binary, splitter):
    X, y = binary
    model = RidgeClassifier()
    result = cv.cross_val_ci(model, X, y, cv=splitter)
    pairs = list(splitter.split(X, y))
    assert [set(test) for _, test in result.splits()] == [set(test) for _, test in pairs]
    np.testing.assert_allclose(result.fold_scores, cross_val_score(model, X, y, cv=splitter))
    assert cv.cross_val_ci(model, X, y, cv=pairs).interval == result.interval
    assert cv.cross_val_ci(model, X, y, cv=result.folds).interval == result.interval


def test_no_cv_means_five_folds(binary):
    X, y = binary
    model = DecisionTreeClassifier(max_depth=2)
    assert cv.cross_val_ci(model, X, y, cv=None).interval == cv.cross_val_ci(model, X, y).interval


def test_splits_that_do_not_hold_out_every_row_once_per_round_are_refused(binary):
    from sklearn.model_selection import ShuffleSplit, TimeSeriesSplit

    X, y = binary
    for splitter in (ShuffleSplit(5), TimeSeriesSplit(4)):
        with pytest.raises(ValueError):
            cv.cross_val_ci(RidgeClassifier(), X, y, cv=splitter)
    with pytest.raises(ValueError, match="needs at least"):
        cv.cross_val_ci(RidgeClassifier(), X[:9], y[:9])


# --------------------------------------------------------------------------------------- extra fits
class Counter:
    """A training function that remembers how often it was called."""

    def __init__(self, model):
        self.model, self.calls = model, 0

    def __call__(self, X, y):
        self.calls += 1
        return clone(self.model).fit(X, y).predict


@pytest.mark.parametrize("extra, fits", [("auto", 7), (0, 5), (1, 6), (2, 7), (4, 9), (6, 11)])
def test_number_of_fits(binary, extra, fits):
    X, y = binary
    learner = Counter(DecisionTreeClassifier(max_depth=3, random_state=0))
    result = cv.cross_val_ci(learner, X, y, scoring="accuracy", extra_fits=extra)
    # a fit is saved if no row was drawn that could be left out
    assert learner.calls == result.fold_fits + result.extra_fits
    assert fits - 1 <= learner.calls <= fits
    assert result.low <= result.usual_low or result.widening < 1 or result.method == "certificate"


def test_two_extra_fits_are_those_of_echo_bar(regression):
    X, y = regression
    model = DecisionTreeRegressor(max_depth=3, random_state=0)
    result = cv.cross_val_ci(model, X, y, scoring="mean_absolute_error", level=0.9, random_state=4)

    def fit(w):
        return np.abs(clone(model).fit(X[w > 0], y[w > 0]).predict(X) - y)

    direct = cv.echo_bar(fit, result.folds, level=0.9, seed=4, limit=1 + cv.mu_bound(5, 12))
    assert result.interval == pytest.approx((max(direct["low"], 0), direct["high"]))
    assert result.ratio == pytest.approx(direct["ratio"])
    assert result.noise_sd == pytest.approx(direct["noise_sd"])


def test_estimator_and_function_agree(binary):
    X, y = binary
    model = GradientBoostingClassifier(n_estimators=10, random_state=0)
    first = cv.cross_val_ci(model, X, y)
    second = cv.cross_val_ci(lambda X, y: clone(model).fit(X, y).predict, X, y, scoring="accuracy")
    assert first.interval == second.interval and first.metric == second.metric


@pytest.mark.parametrize("names", [(0, 1), ("ill", "well"), (0, 1, 2)])
def test_functions_may_return_probabilities_where_labels_are_scored(names):
    """The more probable class counts, as if the function had returned labels."""
    X, y = make_classification(100, 6, n_informative=4, n_classes=len(names), random_state=1)
    y, model = np.array(names)[y], LogisticRegression()
    expected = cv.cross_val_ci(model, X, y)
    assert 0.4 < expected.score < 1
    outputs = [lambda fitted, Z: fitted.predict(Z), lambda fitted, Z: fitted.predict_proba(Z)]
    if len(names) == 2:
        outputs.append(lambda fitted, Z: fitted.predict_proba(Z)[:, 1])
    for output in outputs:
        def train(X, y, output=output):
            fitted = clone(model).fit(X, y)
            return lambda Z: output(fitted, Z)

        result = cv.cross_val_ci(train, X, y)
        assert result.metric == "accuracy" and result.interval == expected.interval


def test_accuracy_of_numbers_that_are_no_labels_is_refused(binary, regression):
    X, y = binary
    for model in (Ridge(), LinearRegression(), DecisionTreeRegressor(max_depth=2),
                  lambda X, y: (lambda Z: Z[:, 0])):
        with pytest.raises(ValueError, match="accuracy needs predicted labels"):
            cv.cross_val_ci(model, X, y, scoring="accuracy")
    ratings = np.arange(100) % 5  # few whole numbers count as classes unless a score is named

    def mean(X, y):
        return lambda Z: np.full(len(Z), y.mean() + 0.1)

    with pytest.raises(ValueError, match="scoring='r2'"):
        cv.cross_val_ci(mean, X, ratings)
    assert cv.cross_val_ci(mean, X, ratings, scoring="r2").score < 0.01


def test_unset_seeds_are_fixed_and_the_model_is_left_alone(binary):
    X, y = binary
    model = make_pipeline(StandardScaler(), DecisionTreeClassifier(max_features=1))
    results = [cv.cross_val_ci(model, X, y, random_state=3).to_dict() for _ in range(2)]
    assert results[0] == results[1]
    assert model.get_params()["decisiontreeclassifier__random_state"] is None
    assert not hasattr(model[0], "mean_")


def test_parallel_fits_change_nothing(binary):
    X, y = binary
    model = DecisionTreeClassifier(max_depth=3)
    one, two = (cv.cross_val_ci(model, X, y, n_jobs=jobs).to_dict() for jobs in (None, 2))
    assert one == two


def test_without_extra_fits_and_formula_both_bars_are_reported(regression):
    X, y = regression
    model = DecisionTreeRegressor(max_depth=3)
    result = cv.cross_val_ci(model, X, y, extra_fits=0, scoring="mean_squared_error")
    factor = np.sqrt(1 + cv.mu_bound(5, 12))
    assert result.method == "worst_case" and result.extra_fits == 0
    usual = result.usual_high - result.usual_low
    assert result.high - result.score == pytest.approx(factor * usual / 2)
    assert result.widening == pytest.approx(factor)
    assert "up to" in str(result) and "extra_fits=2 would measure" in str(result)


def test_formula_and_two_fits_agree_for_ridge():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(200, 60))
    y = X[:, 0] + rng.normal(size=200)
    exact = cv.cross_val_ci(Ridge(alpha=5.0), X, y, scoring="mean_squared_error")
    ratios, noise = [], []
    for seed in range(40):
        folds = exact.folds
        bar = cv.cross_val_ci(Ridge(alpha=5.0), X, y, cv=folds, scoring="mean_squared_error",
                              extra_fits=2, random_state=seed)
        ratios.append(bar.ratio)
        noise.append(bar.noise_sd)
    assert exact.method == "formula" and bar.method == "two_fits"
    assert abs(np.mean(ratios) - exact.ratio) < 4 * np.std(ratios) / np.sqrt(40)
    assert 0.5 < np.std(ratios) / np.mean(noise) < 2


# ------------------------------------------------------------------------------------------- groups
@pytest.fixture(scope="module")
def patients():
    rng = np.random.default_rng(5)
    group = np.repeat(np.arange(43), rng.integers(1, 6, size=43))
    own = rng.normal(size=43)[group]
    X = np.column_stack([own + rng.normal(size=len(group)), rng.normal(size=len(group))])
    y = (own + rng.normal(size=len(group)) > 0).astype(int)
    return X, y, np.array([f"p{g}" for g in group])


def test_groups_stay_together_and_are_the_units(patients):
    X, y, group = patients
    result = cv.cross_val_ci(DecisionTreeClassifier(max_depth=2), X, y, groups=group)
    for name in np.unique(group):
        assert len(set(result.folds[group == name])) == 1
    assert result.n_groups == 40 and result.extra_fits == 2
    assert "40 groups" in str(result)
    scored = result.folds >= 0
    assert result.score == pytest.approx(np.mean(result.values[scored]))
    # the interval uses one value per group, with the average as centre
    unit = cv.group_units(group[scored])
    losses = cv.unit_losses(result.values[scored], unit, result.score)
    fold = np.array([result.folds[scored][unit == u][0] for u in range(40)])
    within = np.mean([losses[fold == k].var(ddof=1) for k in range(5)])
    half = (result.usual_high - result.usual_low) / 2
    assert half == pytest.approx(1.959964 * np.sqrt(within / 40), rel=1e-5)


def test_groups_with_a_splitter_and_split_groups(patients):
    X, y, group = patients
    keep = np.isin(group, np.unique(group)[:40])
    X, y, group = X[keep], y[keep], group[keep]
    model = DecisionTreeClassifier(max_depth=2)
    with pytest.raises(ValueError, match="split between folds"):
        cv.cross_val_ci(model, X, y, groups=group, cv=KFold(5, shuffle=True, random_state=0))
    pairs = list(GroupKFold(5).split(X, y, group))
    count = [len(np.unique(group[test])) for _, test in pairs]
    if max(count) == min(count):
        assert cv.cross_val_ci(model, X, y, groups=group, cv=GroupKFold(5)).n_groups == 40


def test_groups_of_one_row_are_rows(binary):
    X, y = binary
    model = DecisionTreeClassifier(max_depth=2)
    plain = cv.cross_val_ci(model, X, y)
    single = cv.cross_val_ci(model, X, y, groups=np.arange(len(y))[::-1])
    assert plain.interval == single.interval and single.n_groups is None


# ----------------------------------------------------------------------------- results and messages
def test_containers(binary):
    pd = pytest.importorskip("pandas")
    from scipy import sparse

    X, y = binary
    model = DecisionTreeClassifier(max_depth=3)
    reference = cv.cross_val_ci(model, X, y)
    frame, labels = pd.DataFrame(X), pd.Series(np.array(["no", "yes"])[y], index=range(5, 105))
    assert cv.cross_val_ci(model, frame, labels).interval == reference.interval
    assert cv.cross_val_ci(model, sparse.csr_matrix(X), list(y)).interval == reference.interval
    ridge = cv.cross_val_ci(RidgeClassifier(), sparse.csr_matrix(X), y)
    assert ridge.method == "two_fits"  # no formula for sparse features


def test_result_is_ready_for_json_and_prints_in_words(regression):
    X, y = regression
    result = cv.cross_val_ci(DecisionTreeRegressor(max_depth=3), X, y)
    data = json.loads(json.dumps(result.to_dict(), allow_nan=False))
    assert data["score"] == result.score and data["extra_fits"] == 2
    assert len(data["fold_scores"]) == 5
    lines = str(result).splitlines()
    assert 4 <= len(lines) <= 7 and all(len(line) < 140 for line in lines)
    assert lines[0].startswith("R squared")
    assert "WARNING" in lines[1] and "of the variance" in lines[1] and "usual error" in lines[2]
    assert "\n" not in repr(result)
    assert result.interval == (result.low, result.high)
    assert result.usual_interval == (result.usual_low, result.usual_high)
    assert result.widening == pytest.approx(
        (result.high - result.low) / (result.usual_high - result.usual_low))


def test_perfect_score_gives_a_bound_and_not_a_point():
    X = np.arange(100.0)[:, None]
    y = (X[:, 0] >= 50).astype(int)
    result = cv.cross_val_ci(lambda X, y: (lambda Z: (Z[:, 0] >= 50).astype(int)), X, y)
    assert result.score == result.high == result.usual_low == result.usual_high == 1
    assert 0.7 < result.low < 1 and result.method == "certificate"
    assert "a single point" in str(result) and result.widening == float("inf")
    assert json.dumps(result.to_dict(), allow_nan=False)
    zero = cv.cross_val_ci(lambda X, y: (lambda Z: Z[:, 0]), X, X[:, 0],
                           scoring="mean_absolute_error")
    assert zero.score == 0 and zero.high == float("inf")
    assert "no interval can be given" in str(zero)


def test_warnings_in_the_printout(binary):
    X, y = binary
    rng = np.random.default_rng(0)
    target = rng.normal(size=100)
    target[7] = 60.0
    heavy = cv.cross_val_ci(DecisionTreeRegressor(max_depth=1), X, target,
                            scoring="mean_squared_error")
    assert "of the variance" in str(heavy)
    small = cv.cross_val_ci(DecisionTreeRegressor(max_depth=1), X[:30], target[:30])
    assert "only 30 rows are scored" in str(small)
    truth = np.arange(100) % 2
    wrong = np.isin(np.arange(100), (3, 40, 77))

    def rare(X_train, y_train):
        return lambda Z: np.where(wrong, 1 - truth, truth)[Z[:, 0].astype(int)]

    few = cv.cross_val_ci(rare, np.arange(100.0)[:, None], truth)
    assert few.method == "certificate" or "only 3 rows are wrong" in str(few)


@pytest.mark.parametrize("arguments, words", [
    (dict(extra_fits=3), "even number"), (dict(extra_fits="two"), "extra_fits"),
    (dict(level=1.0), "level"), (dict(cv=1), "cv"), (dict(scoring=3), "scoring"),
    (dict(groups=[1, 2]), "one identifier per row"), (dict(cv="5"), "number of folds"),
    (dict(cv=5.0), "number of folds"), (dict(cv=True), "number of folds"),
    (dict(scoring=accuracy_score), "accuracy_score compares two arrays"),
    (dict(cv=[np.nan] * 4 + [0, 1, 2, 3] * 24), "no fold for some rows"),
    (dict(groups=[np.nan] * 4 + [0, 1, 2, 3] * 24), "no entry for 4 rows"),
    (dict(groups=[None] * 4 + ["a", "b", "c", "d"] * 24), "no entry for 4 rows"),
])
def test_bad_arguments_name_the_argument(binary, arguments, words):
    X, y = binary
    with pytest.raises((ValueError, TypeError), match=words):
        cv.cross_val_ci(DecisionTreeClassifier(), X, y, **arguments)


def test_a_model_of_another_kind_needs_a_named_score(regression):
    X, y = regression
    model = KMeans(2, n_init=1)
    with pytest.raises(ValueError, match="neither a classifier nor a regressor"):
        cv.cross_val_ci(model, X, y)
    assert cv.cross_val_ci(model, X, y, scoring="neg_mean_squared_error").score < 0


def test_wrong_shapes(binary):
    X, y = binary
    with pytest.raises(ValueError, match="has 100 rows and y has 99"):
        cv.cross_val_ci(DecisionTreeClassifier(), X, y[:-1])
    with pytest.raises(TypeError, match="estimator or a function"):
        cv.cross_val_ci("ridge", X, y)
    with pytest.raises(ValueError, match="one probability per class"):
        cv.cross_val_ci(lambda X, y: (lambda Z: np.zeros(len(Z))), X, y % 2 + np.arange(100) % 3,
                        scoring="log_loss")


def test_models_of_this_package(regression):
    X, y = regression
    result = cv.cross_val_ci(cv.Ridge(lam=0.1), X, y)
    folds = np.argsort(result.folds, kind="stable").reshape(5, 12)
    direct = cv.cv_trace(cv.Ridge(lam=0.1), X, y, folds=folds)
    assert result.score == pytest.approx(direct.estimate) and result.method == "formula"
    assert result.interval == pytest.approx(direct.interval())
    with pytest.raises(ValueError, match="carry their own loss"):
        cv.cross_val_ci(cv.Ridge(lam=0.1), X, y, scoring="r2")


def test_large_data_use_the_faster_way():
    """The table of all deletions grows with the square of the rows; linear learners leave first."""
    rng = np.random.default_rng(0)
    X = rng.normal(size=(2100, 3))
    y = X[:, 0] + rng.normal(size=2100)
    assert cv.cross_val_ci(Ridge(), X[:2000], y[:2000]).method == "formula"
    large = cv.cross_val_ci(Ridge(), X, y)
    assert large.method == "two_fits" and large.noise_sd < 0.1 and large.widening < 1.1
    assert cv.cross_val_ci(KNeighborsRegressor(), X, y).method == "formula"
    # the formula is used for both if it is worth its time for one of them
    assert cv.compare(Ridge(), KNeighborsRegressor(), X, y).method == "formula"
