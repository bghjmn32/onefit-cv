"""What a new user runs into: mistakes that would mislead, and messages that say what to do."""

import numpy as np
import pytest
from sklearn.base import BaseEstimator, ClassifierMixin
from sklearn.datasets import load_breast_cancer, load_digits, load_iris, make_classification
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.metrics import f1_score, make_scorer, roc_auc_score
from sklearn.model_selection import LeaveOneOut, cross_val_score
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.tree import DecisionTreeClassifier

from cvtrace import audit, compare, cross_val_ci, test_against_chance
from cvtrace._copies import copies_between_folds
from cvtrace.cli import main


@pytest.fixture(scope="module")
def binary():
    return make_classification(200, 6, n_informative=3, flip_y=0.2, random_state=0)


# ------------------------------------------------------------------------------- positive class
def test_the_positive_class_is_named(binary):
    X, y = binary
    names = np.where(y == 1, "churned", "stayed")
    second = cross_val_ci(LogisticRegression(), X, names, scoring="f1")
    assert str(second).startswith("F1 (positive class 'stayed') ")
    assert any("y == 'churned'" in note for note in second.notes)
    other = cross_val_ci(LogisticRegression(), X, names == "churned", scoring="f1")
    assert str(other).startswith("F1 0.") and other.notes == ()
    assert other.score == pytest.approx(
        cross_val_ci(LogisticRegression(), X, y, scoring="f1").score, abs=0.03)
    assert str(cross_val_ci(LogisticRegression(), X, names, scoring="roc_auc")).startswith("AUC 0.")


def test_scorers_with_a_positive_label_say_how_to_go_on(binary):
    X, y = binary
    scorer = make_scorer(f1_score, pos_label="churned")
    with pytest.raises(ValueError, match="scoring='f1'.*y == 'churned'"):
        cross_val_ci(LogisticRegression(), X, y, scoring=scorer)
    with pytest.raises(ValueError, match="pass scoring='roc_auc'"):
        cross_val_ci(LogisticRegression(), X, y, scoring=make_scorer(roc_auc_score))


def test_a_ranking_by_labels_or_upside_down_is_noticed():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(200, 3))
    y = (X[:, 0] + 0.8 * rng.normal(size=200) > 0).astype(int)

    def labels(X, y):
        return LogisticRegression().fit(X, y).predict

    def first_column(X, y):
        model = LogisticRegression().fit(X, y)
        return lambda Z: model.predict_proba(Z)[:, 0]

    assert "are labels" in cross_val_ci(labels, X, y, scoring="roc_auc").warnings[0]
    turned = cross_val_ci(first_column, X, y, scoring="roc_auc")
    assert turned.score < 0.3 and "the other class" in turned.warnings[0]
    assert cross_val_ci(LogisticRegression(), X, y, scoring="roc_auc").warnings == ()


# --------------------------------------------------------------------------------------- copies
def test_copies_of_rows_in_other_folds_are_reported(binary):
    X, y = binary
    again, target = np.repeat(X[:60], 5, axis=0), np.repeat(np.arange(60) % 2, 5)
    tree, line = DecisionTreeClassifier(), LogisticRegression()
    results = [cross_val_ci(tree, again, target), compare(tree, line, again, target),
               test_against_chance(tree, again, target)]
    for result in results:
        assert "300 of 300 rows have an exact copy in another fold" in result.warnings[0]
        assert "WARNING" in str(result) and "groups=" in str(result)
    together = cross_val_ci(tree, again, target, groups=np.repeat(np.arange(60), 5))
    assert together.score < 0.7 and not any("copy" in text for text in together.warnings)


@pytest.mark.parametrize("load", [load_iris, load_breast_cancer, load_digits])
def test_ordinary_tables_have_no_copies(load):
    X, y = load(return_X_y=True)
    assert copies_between_folds(X, y, np.arange(len(y)) % 5) == 0


def test_rows_that_agree_by_chance_are_no_copies():
    rng = np.random.default_rng(0)
    age, region, y = rng.integers(18, 80, 1000), rng.integers(0, 4, 1000), rng.integers(0, 2, 1000)
    fold = np.arange(1000) % 5
    assert copies_between_folds(np.c_[age, region], y, fold) == 0
    assert copies_between_folds(rng.integers(0, 2, (1000, 6)), y, fold) == 0


def test_copies_in_other_containers():
    rng = np.random.default_rng(1)
    X, y = rng.normal(size=(200, 3)), np.arange(200) % 2
    X[::7, 1] = np.nan
    rows, fold = np.r_[np.arange(200), np.arange(40)], np.arange(240) % 7
    found = copies_between_folds(X[rows], y[rows], fold)
    assert found == 80 == copies_between_folds(X[rows].tolist(), y[rows], fold)
    text = [f"the document with the number {i}" for i in rows]
    assert copies_between_folds(text, y[rows], fold) == 80
    assert copies_between_folds([f"{i}" for i in rows], y[rows], fold) == 0  # short: cannot tell
    pd = pytest.importorskip("pandas")
    frame = pd.DataFrame(X, columns=list("abc")).assign(
        kind=pd.Categorical(np.where(y, "u", "v")), day=pd.Timestamp("2020-01-01"))
    assert copies_between_folds(frame.iloc[rows], y[rows], fold) == 80
    assert copies_between_folds(frame, y, np.arange(200) % 5) == 0


# ------------------------------------------------------------------------------ few rows, no rows
def test_doubts_come_before_everything_else():
    rng = np.random.default_rng(1)
    X, y = rng.normal(size=(40, 6)), np.isin(np.arange(40), (2, 9, 17, 25, 33)).astype(int)
    X[y == 1, 0] += 2
    result = cross_val_ci(LogisticRegression(), X, y, scoring="roc_auc")
    lines = str(result).splitlines()
    assert "WARNING" in lines[1] and "rows decide this score" in lines[1]
    assert "hardly interact" not in str(result)
    assert result.to_dict()["warnings"] == list(result.warnings)


def test_missing_targets_and_too_few_rows(binary):
    X, y = binary
    holes = np.where(np.arange(200) < 4, None, np.where(y == 1, "a", "b"))
    with pytest.raises(ValueError, match="y is missing in 4 of 200 rows"):
        cross_val_ci(LogisticRegression(), X, holes)
    with pytest.raises(ValueError, match="there are 6; cv=3 is the most"):
        cross_val_ci(Ridge(), X[:6], X[:6, 0])
    with pytest.raises(ValueError, match="instead of leaving out one at a time.*cv=10"):
        cross_val_ci(Ridge(), X[:40], X[:40, 0], cv=LeaveOneOut())


@pytest.mark.parametrize("typed, meant", [
    ("auc", "roc_auc"), ("RMSE", "root_mean_squared_error"), ("mcc", "matthews_corrcoef"),
    ("log loss", "log_loss"), ("acuracy", "accuracy"), ("neg_mean_square_error",
                                                        "neg_mean_squared_error")])
def test_a_name_that_is_not_known_gets_a_proposal(binary, typed, meant):
    with pytest.raises(ValueError, match=f"unknown .*did you mean '{meant}'"):
        cross_val_ci(LogisticRegression(), *binary, scoring=typed)


# --------------------------------------------------------------------- models that are no estimator
class Centers:
    """A model that scikit-learn cannot copy."""

    def fit(self, X, y):
        self.center, self.normal = X.mean(axis=0), X[y == 1].mean(axis=0) - X[y == 0].mean(axis=0)
        return self

    def predict(self, X):
        return ((X - self.center) @ self.normal > 0).astype(int)


class AnyArguments(ClassifierMixin, BaseEstimator):
    def __init__(self, *arguments):
        self.model = LogisticRegression()

    def fit(self, X, y):
        self.model.fit(X, y)
        return self

    def predict(self, X):
        return self.model.predict(X)

    def predict_proba(self, X):
        return self.model.predict_proba(X)


def test_models_that_cannot_be_copied_work_as_the_message_says(binary):
    X, y = binary
    for model in (Centers(), AnyArguments(1)):
        name = type(model).__name__
        with pytest.raises(TypeError, match=rf"lambda X, y: {name}\(\.\.\.\)\.fit\(X, y\)"):
            cross_val_ci(model, X, y)
    whole = cross_val_ci(lambda X, y: Centers().fit(X, y), X, y)
    method = cross_val_ci(lambda X, y: Centers().fit(X, y).predict, X, y)
    assert whole.interval == method.interval and whole.score > 0.5
    for name in ("log_loss", "roc_auc", "f1", "f1_macro"):
        own = cross_val_ci(lambda X, y: AnyArguments(1).fit(X, y), X, y, scoring=name)
        assert own.score == pytest.approx(
            cross_val_ci(LogisticRegression(), X, y, scoring=name).score)
    with pytest.raises(TypeError, match="not ndarray"):
        cross_val_ci(lambda X, y: np.ones(3), X, y)


# --------------------------------------------------------------------------- arguments of training
@pytest.mark.parametrize("scoring", ["accuracy", "neg_log_loss", "roc_auc", "recall"])
def test_sample_weights_give_the_scores_of_scikit_learn(binary, scoring):
    X, y = binary
    params = {"sample_weight": np.where(y == 1, 4.0, 1.0) * np.linspace(0.5, 2, 200)}
    result = cross_val_ci(LogisticRegression(), X, y, scoring=scoring, params=params)
    theirs = cross_val_score(LogisticRegression(), X, y, scoring=scoring, params=params,
                             cv=result.splits())
    np.testing.assert_allclose(result.fold_scores, theirs, atol=1e-10)
    plain = cross_val_ci(LogisticRegression(), X, y, scoring=scoring)
    assert not np.allclose(plain.fold_scores, theirs)


def test_params_reach_functions_pipelines_and_both_models(binary):
    X, y = binary
    weight = np.where(y == 1, 4.0, 1.0)

    def fit(X, y, sample_weight):
        assert len(sample_weight) == len(y)
        return LogisticRegression().fit(X, y, sample_weight=sample_weight)

    params = {"sample_weight": weight}
    assert cross_val_ci(fit, X, y, params=params).interval == cross_val_ci(
        LogisticRegression(), X, y, params=params).interval
    pipe = make_pipeline(StandardScaler(), LogisticRegression())
    assert cross_val_ci(pipe, X, y, params={"logisticregression__sample_weight": weight}).score > 0
    both = compare(LogisticRegression(), LogisticRegression(C=0.01), X, y, params=params)
    assert both.score_a == cross_val_ci(LogisticRegression(), X, y, params=params).score


def test_formulas_are_not_used_with_weights():
    rng = np.random.default_rng(0)
    X = rng.normal(size=(100, 4))
    y = X[:, 0] + rng.normal(size=100)
    assert cross_val_ci(Ridge(), X, y).method == "formula"
    weighted = cross_val_ci(Ridge(), X, y, params={"sample_weight": rng.random(100)})
    assert weighted.method == "two_fits"


# ----------------------------------------------------------------------------- files of predictions
@pytest.fixture(scope="module")
def churn():
    """An old run: labels in words, and the risk of the first of the two in sorted order."""
    rng = np.random.default_rng(0)
    left = rng.random(400) < 0.3
    risk = np.clip(0.35 + 0.15 * left + 0.15 * rng.normal(size=400), 0.01, 0.99)
    return {"CV split": np.arange(400) % 5, "status": np.where(left, "churned", "stayed"),
            "churn_risk": risk}, left, risk


def test_probabilities_of_the_other_class_are_noticed(churn):
    table, left, risk = churn
    names = dict(fold="CV split", truth="status", proba="churn_risk")
    by_fold = [roc_auc_score(left[k::5], risk[k::5]) for k in range(5)]
    wrong = audit(table, metric="roc_auc", **names)
    assert wrong.score == pytest.approx(1 - np.mean(by_fold))
    assert "--positive" in wrong.warnings[0] and wrong.columns["positive class"] == "stayed"
    assert "WARNING" in str(wrong).splitlines()[5]
    right = audit(table, metric="roc_auc", positive="churned", **names)
    assert right.score == pytest.approx(np.mean(by_fold)) and right.warnings == ()
    assert audit(table, **names).warnings and not audit(table, positive="churned", **names).warnings
    loss = -np.mean(np.where(left, np.log(risk), np.log(1 - risk)))
    assert audit(table, positive="churned", **names).score == pytest.approx(loss)
    with pytest.raises(ValueError, match="holds churned, stayed"):
        audit(table, positive="gone", **names)


def test_the_positive_class_of_labels(churn):
    table, left, risk = churn
    table = {"fold": table["CV split"], "y": table["status"],
             "y_pred": np.where(risk > 0.5, "churned", "stayed")}
    found = audit(table, metric="f1", positive="churned").score
    assert found == pytest.approx(np.mean([f1_score(left[k::5], risk[k::5] > 0.5)
                                           for k in range(5)]))
    assert "positive class 'stayed'" in str(audit(table, metric="f1"))
    with pytest.raises(ValueError, match="needs probabilities"):
        audit(table, metric="roc_auc", pred="y_pred")


@pytest.mark.parametrize("named", [False, True])
def test_errors_of_probabilities_are_those_of_the_numbers(churn, named):
    _, left, risk = churn
    table = {"fold": np.arange(400) % 5, "y": left.astype(int), "pred": risk}
    options = {"pred": "pred"} if named else {}
    square, size = np.mean((left - risk) ** 2), np.mean(np.abs(left - risk))
    assert audit(table, metric="mean_squared_error", **options).score == pytest.approx(square)
    assert audit(table, metric="mean_absolute_error", **options).score == pytest.approx(size)
    assert audit(table, metric="brier_score", **options).score == pytest.approx(square)
    assert audit(table, metric="r2", **options).score == pytest.approx(1 - square / left.var())
    assert audit(table, metric="accuracy", **options).score == np.mean((risk > 0.5) == left)
    words = table | {"y": np.where(left, "b", "a")}
    assert audit(words, **options).metric == "log_loss"
    with pytest.raises(ValueError, match="'brier_score'"):
        audit(words, metric="mean_squared_error", **options)


def test_the_command_line_proposes_the_missing_options(churn, tmp_path, capsys):
    table, *_ = churn
    path = tmp_path / "old.csv"
    path.write_text("\n".join([",".join(table), *(
        f"{a},{b},{c}" for a, b, c in zip(*table.values(), strict=True))]), encoding="utf-8")
    assert main(["audit", str(path)]) == 2
    proposal = "--fold 'CV split' --truth status --proba churn_risk"
    assert proposal in capsys.readouterr().err
    assert main(["audit", str(path), "--fold", "CV split", "--truth", "status", "--proba",
                 "churn_risk", "--positive", "churned", "--metric", "roc_auc"]) == 0
    assert "positive class = churned" in capsys.readouterr().out
