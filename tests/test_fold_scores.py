"""Scores of a whole fold (AUC, F1, ...) in ``cross_val_ci`` and ``compare``."""

import numpy as np
import pytest
from sklearn.calibration import CalibratedClassifierCV
from sklearn.datasets import load_wine
from sklearn.linear_model import LogisticRegression
from sklearn.model_selection import cross_val_score
from sklearn.naive_bayes import GaussianNB
from sklearn.neighbors import KNeighborsClassifier
from sklearn.svm import SVC
from sklearn.tree import DecisionTreeClassifier

from cvtrace import audit, compare, cross_val_ci, mu_bound
from cvtrace._scoring import FOLD_SCORES
from cvtrace.echo_metric import metric_bar
from cvtrace.metrics import get_metric

SCIKIT = [name for name in FOLD_SCORES if name != "specificity"]


def data(n=400, features=8, seed=0):
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(n, features))
    y = X[:, :3].sum(axis=1) + 1.5 * rng.logistic(size=n) > 0.5
    return X, y.astype(int)


@pytest.mark.parametrize("model", [LogisticRegression(), KNeighborsClassifier(), GaussianNB(),
                                   SVC(), DecisionTreeClassifier(max_depth=3, random_state=0)],
                         ids=lambda m: type(m).__name__)
@pytest.mark.parametrize("name", SCIKIT)
def test_scores_are_those_of_scikit_learn(name, model):
    X, y = data()
    result = cross_val_ci(model, X, y, scoring=name)
    theirs = cross_val_score(model, X, y, cv=result.splits(), scoring=name)
    np.testing.assert_allclose(result.fold_scores, theirs, atol=1e-12)
    assert result.score == pytest.approx(theirs.mean(), abs=1e-12)
    assert result.low < result.score < result.high
    assert result.extra_fits == 2 and result.metric == name
    longest = cross_val_ci(model, X, y, scoring=name, extra_fits=0)
    assert longest.usual_interval == pytest.approx(result.usual_interval)
    assert longest.low <= result.low + 1e-6 and result.high <= longest.high + 1e-6
    assert longest.longest and longest.extra_fits == 0


def test_same_as_metric_bar():
    """The front layer adds folds, labels and printing, and no other statistics."""
    X, y = data()
    model = LogisticRegression()
    result = cross_val_ci(model, X, y, scoring="roc_auc", random_state=3, extra_fits=4)

    def fit(w):
        return model.fit(X[w > 0], y[w > 0]).decision_function(X)

    direct = metric_bar(fit, y, result.folds, "roc_auc", rounds=2, seed=3,
                         limit=1 + mu_bound(5, 80))
    assert result.ratio == pytest.approx(direct["ratio"], rel=1e-9)
    assert result.noise_sd == pytest.approx(direct["noise_sd"], rel=1e-9)
    assert result.score == pytest.approx(direct["estimate"], rel=1e-12)


def test_auc_variance_is_that_of_delong():
    X, y = data(200)
    result = cross_val_ci(LogisticRegression(), X, y, scoring="roc_auc", extra_fits=0)
    total = 0
    for train, test in result.splits():
        s = LogisticRegression().fit(X[train], y[train]).decision_function(X[test])
        a, b = s[y[test] == 1], s[y[test] == 0]
        wins = (a[:, None] > b) + 0.5 * (a[:, None] == b)
        total += wins.mean(axis=1).var(ddof=1) / len(a) + wins.mean(axis=0).var(ddof=1) / len(b)
    half = 1.959963984540054 * np.sqrt(total / 25)
    assert result.usual_high - result.score == pytest.approx(half, rel=1e-9)


def test_labels_of_any_type_and_more_classes():
    X, y = data()
    words = np.array(["no", "yes"])[y]
    a = cross_val_ci(LogisticRegression(), X, y, scoring="f1")
    b = cross_val_ci(LogisticRegression(), X, words, scoring="f1")
    assert a.interval == b.interval
    X, y = load_wine(return_X_y=True)
    for name in ("balanced_accuracy", "f1_macro"):
        result = cross_val_ci(GaussianNB(), X, y, scoring=name)
        theirs = cross_val_score(GaussianNB(), X, y, cv=result.splits(), scoring=name)
        np.testing.assert_allclose(result.fold_scores, theirs)
    with pytest.raises(ValueError, match="for two classes, and y has 3"):
        cross_val_ci(GaussianNB(), X, y, scoring="roc_auc")


def test_training_functions():
    X, y = data()

    def fit(X_train, y_train):
        model = LogisticRegression().fit(X_train, y_train)
        return lambda Z: model.predict_proba(Z)[:, 1]

    def labels(X_train, y_train):
        return LogisticRegression().fit(X_train, y_train).predict

    for name in ("roc_auc", "f1", "balanced_accuracy"):
        a = cross_val_ci(fit, X, y, scoring=name)
        b = cross_val_ci(LogisticRegression(), X, y, scoring=name)
        np.testing.assert_allclose(a.fold_scores, b.fold_scores, atol=1e-12)
    a = cross_val_ci(labels, X, y, scoring="f1")
    b = cross_val_ci(LogisticRegression(), X, y, scoring="f1")
    np.testing.assert_allclose(a.fold_scores, b.fold_scores, atol=1e-12)
    assert a.usual_interval == pytest.approx(b.usual_interval)


class ColumnTree(DecisionTreeClassifier):
    """Predicts a matrix with one column, as CatBoost does for more than two classes."""

    def predict(self, X, check_input=True):
        return super().predict(X, check_input)[:, None]


@pytest.mark.parametrize("name", [None, "balanced_accuracy", "f1_macro"])
def test_predictions_in_one_column(name):
    X, y = load_wine(return_X_y=True)
    one, two = (cross_val_ci(model(max_depth=2, random_state=0), X, y, scoring=name)
                for model in (ColumnTree, DecisionTreeClassifier))
    assert one.interval == two.interval and np.array_equal(one.fold_scores, two.fold_scores)


@pytest.mark.parametrize("name", ["accuracy", "log_loss", "brier_score", "roc_auc", "f1", "r2"])
def test_training_functions_with_one_column_of_output(name):
    """Network libraries return a matrix with one column."""
    X, y = data()

    def fit(X, y, column=True):
        fitted = LogisticRegression().fit(X, y)
        return lambda Z: fitted.predict_proba(Z)[:, 1:] if column else fitted.predict_proba(Z)[:, 1]

    one = cross_val_ci(fit, X, y, scoring=name)
    two = cross_val_ci(lambda X, y: fit(X, y, column=False), X, y, scoring=name)
    assert one.interval == two.interval and one.low < one.score < one.high


def test_classifier_with_its_own_threshold():
    """Predictions count, also if the classifier does not cut its score at one half."""

    class Careful(LogisticRegression):
        def predict(self, X):
            return self.classes_[(self.decision_function(X) > 1).astype(int)]

    X, y = data()
    result = cross_val_ci(Careful(), X, y, scoring="recall")
    theirs = cross_val_score(Careful(), X, y, cv=result.splits(), scoring="recall")
    np.testing.assert_allclose(result.fold_scores, theirs)
    assert result.score < cross_val_ci(LogisticRegression(), X, y, scoring="recall").score


def test_compare_is_antisymmetric():
    X, y = data()
    for name in ("roc_auc", "f1"):
        a = compare(LogisticRegression(), KNeighborsClassifier(), X, y, scoring=name)
        b = compare(KNeighborsClassifier(), LogisticRegression(), X, y, scoring=name)
        assert a.interval == pytest.approx((-b.high, -b.low))
        assert a.p_value == pytest.approx(b.p_value) and a.extra_fits == 4
        assert {a.better, b.better} in ({None}, {"A", "B"})
        assert a.difference == pytest.approx(a.score_a - a.score_b)
        assert (a.p_value < 0.05) == (a.low > 0 or a.high < 0)
    same = compare(LogisticRegression(), LogisticRegression(), X, y, scoring="roc_auc")
    assert same.difference == 0 and same.p_value == 1 and same.better is None


def test_warnings_and_errors():
    X, y = data(300)
    rare = np.where(np.arange(300) < 25, 1, 0)
    text = str(cross_val_ci(LogisticRegression(), X, rare, scoring="roc_auc"))
    assert "rows of the smallest class per fold" in text or "rows decide this score" in text
    with pytest.raises(ValueError, match="extra fits in pairs"):
        cross_val_ci(LogisticRegression(), X, y, scoring="roc_auc", extra_fits=1)
    with pytest.raises(ValueError, match="groups= is not available"):
        cross_val_ci(LogisticRegression(), X, y, scoring="roc_auc", groups=np.arange(300) // 3)
    with pytest.raises(ValueError, match="at least two classes"):
        cross_val_ci(LogisticRegression(), X, np.ones(300, int), scoring="roc_auc")
    perfect = cross_val_ci(DecisionTreeClassifier(), np.c_[y, X], y, scoring="roc_auc")
    assert "end of its range" in str(perfect) and perfect.score == 1


def test_calibrated_and_parallel():
    X, y = data(200)
    model = CalibratedClassifierCV(GaussianNB(), cv=3)
    one = cross_val_ci(model, X, y, scoring="roc_auc")
    two = cross_val_ci(model, X, y, scoring="roc_auc", n_jobs=2)
    assert one.interval == two.interval


def test_every_name_has_a_metric():
    for name in FOLD_SCORES:
        if name != "f1_macro":
            assert get_metric(name).name == name


@pytest.mark.parametrize("name", ["roc_auc", "f1"])
def test_coverage_in_a_small_simulation(name):
    """At least 90% of 150 intervals contain the average score of the fold models."""
    hits = 0
    big, truth = data(20_000, seed=999)
    scorer = {"roc_auc": "roc_auc", "f1": "f1"}[name]
    from sklearn.metrics import get_scorer

    for seed in range(150):
        X, y = data(200, seed=seed)
        result = cross_val_ci(LogisticRegression(), X, y, scoring=name, random_state=seed)
        target = np.mean([get_scorer(scorer)(LogisticRegression().fit(X[a], y[a]), big, truth)
                          for a, _ in result.splits()])
        hits += result.low <= target <= result.high
    assert hits >= 135


@pytest.mark.parametrize("name", ["roc_auc", "average_precision", "f1", "balanced_accuracy",
                                  "f1_macro"])
def test_audit_of_old_predictions_equals_the_direct_call(name):
    """Two extra models trained by the plan of the audit give the interval of cross_val_ci."""
    X, y = data(300)
    model = LogisticRegression()
    result = cross_val_ci(model, X, y, scoring=name, random_state=0)
    ranking = name in ("roc_auc", "average_precision")

    def output(fitted, rows):
        return fitted.predict_proba(X[rows])[:, 1] if ranking else fitted.predict(X[rows])

    column = "y_prob" if ranking else "y_pred"
    table = {"fold": result.folds, "y_true": y, column: np.zeros(300, float if ranking else int)}
    for train, test in result.splits():
        table[column][test] = output(model.fit(X[train], y[train]), test)
    extra, report = [], audit(table, metric=name)
    assert report.score == pytest.approx(result.score)
    assert report.usual_interval == pytest.approx(result.usual_interval)
    longest = cross_val_ci(model, X, y, scoring=name, extra_fits=0)
    assert report.interval == pytest.approx(longest.interval)
    while report.next_fit is not None:
        fit = report.next_fit
        extra.append({"row": fit.predict,
                      column: output(model.fit(X[fit.train], y[fit.train]), fit.predict)})
        report = audit(table, metric=name, extra=extra)
    assert report.extra_fits == 2 and report.metric == name
    if not ranking:
        # labels carry no distance to the threshold, so the smoothing differs a little
        assert report.widening >= 1
    elif name == "roc_auc":
        assert 1 <= report.widening <= longest.widening + 1e-9
    assert "1.40 times" in str(audit(table, metric=name)) or name != "roc_auc"


def test_audit_finds_the_columns_for_the_auc():
    X, y = data(300)
    p = LogisticRegression().fit(X, y).predict_proba(X)[:, 1]
    fold = np.arange(300) % 5
    words = np.array(["healthy", "ill"])[y]
    a = audit({"fold": fold, "y_true": words, "y_prob": p, "y_pred": words}, metric="roc_auc")
    b = audit({"fold": fold, "y": y, "score": p}, metric="roc_auc")
    c = audit({"fold": fold, "y": y, "proba_0": 1 - p, "proba_1": p}, metric="roc_auc")
    assert a.interval == b.interval == c.interval and a.columns["probability"] == "y_prob"
    f = audit({"fold": fold, "y_true": y, "y_prob": p}, metric="f1")
    g = audit({"fold": fold, "y_true": y, "y_pred": (p > 0.5).astype(int)}, metric="f1")
    assert f.score == g.score and f.interval == pytest.approx(g.interval)
    with pytest.raises(ValueError, match="needs a column with probabilities"):
        audit({"fold": fold, "y_true": y, "y_pred": y}, metric="roc_auc")
    with pytest.raises(ValueError, match="not available for groups"):
        audit({"fold": fold, "y_true": y, "y_prob": p, "patient": np.arange(300)},
              metric="roc_auc")
    with pytest.raises(ValueError, match="needs a column with the truth"):
        audit({"fold": fold, "loss": p}, metric="roc_auc")
