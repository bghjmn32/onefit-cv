"""The front layer with the real LightGBM, XGBoost and CatBoost, as far as they are installed.

    pip install lightgbm xgboost catboost
    python -m pytest tests/test_boosting_libraries.py
"""

import numpy as np
import pytest
from sklearn.base import clone
from sklearn.datasets import make_classification, make_regression
from sklearn.model_selection import cross_val_score

from cvtrace import compare, cross_val_ci


def models(library, **options):
    """A classifier and a regressor of ``library``, small, quiet and on one thread."""
    module = pytest.importorskip(library)
    if library == "lightgbm":
        options = {"n_estimators": 15, "num_leaves": 7, "n_jobs": 1, "verbose": -1, **options}
        return module.LGBMClassifier(**options), module.LGBMRegressor(**options)
    if library == "xgboost":
        options = {"n_estimators": 15, "max_depth": 3, "n_jobs": 1, **options}
        return module.XGBClassifier(**options), module.XGBRegressor(**options)
    options = {"iterations": 15, "depth": 3, "thread_count": 1, "verbose": False,
               "allow_writing_files": False, **options}
    return module.CatBoostClassifier(**options), module.CatBoostRegressor(**options)


LIBRARIES = ["lightgbm", "xgboost", "catboost"]


def same_folds(model, result, X, y, scoring):
    """Scores of scikit-learn for the folds of ``result``, with the seed that it used."""
    model = clone(model)
    if "random_state" in model.get_params():
        model.set_params(random_state=0)
    return cross_val_score(model, X, y, cv=result.splits(), scoring=scoring)


@pytest.mark.parametrize("scoring", ["accuracy", "neg_log_loss", "roc_auc", "f1"])
@pytest.mark.parametrize("library", LIBRARIES)
def test_two_classes(library, scoring):
    classifier, _ = models(library)
    X, y = make_classification(200, 6, random_state=1)
    result = cross_val_ci(classifier, X, y, scoring=scoring)
    assert result.extra_fits == 2 and result.fold_fits == 5
    assert result.low < result.score < result.high
    np.testing.assert_allclose(result.fold_scores, same_folds(classifier, result, X, y, scoring),
                               atol=1e-6)


@pytest.mark.parametrize("library", LIBRARIES)
def test_three_classes(library):
    classifier, _ = models(library)
    X, y = make_classification(240, 6, n_informative=4, n_classes=3, random_state=2)
    for scoring in ("accuracy", "neg_log_loss", "balanced_accuracy"):
        result = cross_val_ci(classifier, X, y, scoring=scoring)
        np.testing.assert_allclose(
            result.fold_scores, same_folds(classifier, result, X, y, scoring), atol=1e-6)


@pytest.mark.parametrize("library", LIBRARIES)
def test_regression_data_frames_and_the_planned_fit(library):
    pd = pytest.importorskip("pandas")
    _, regressor = models(library)
    X, y = make_regression(200, 5, noise=30.0, random_state=3)
    frame = pd.DataFrame(X, columns=list("abcde"))
    for extra in ("auto", 1):
        result = cross_val_ci(regressor, frame, pd.Series(y), extra_fits=extra)
        assert result.extra_fits == (1 if extra == 1 else 2)
        assert result.low < result.score < result.high
    plain = cross_val_ci(regressor, X, y, scoring="neg_mean_squared_error")
    np.testing.assert_allclose(
        plain.fold_scores, same_folds(regressor, plain, X, y, "neg_mean_squared_error"), rtol=1e-5)


@pytest.mark.parametrize("library", LIBRARIES)
def test_two_settings_on_the_same_folds(library):
    small, _ = models(library)
    trees = "iterations" if library == "catboost" else "n_estimators"
    large = clone(small).set_params(**{trees: 40})
    X, y = make_classification(200, 6, random_state=4)
    result = compare(small, large, X, y, scoring="neg_log_loss")
    assert result.low < result.difference < result.high
    again = compare(small, large, X, y, scoring="neg_log_loss")
    assert (again.low, again.high) == (result.low, result.high)
