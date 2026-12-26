"""What ``scoring=`` means: turn a name or a function into one value per row.

Every interval of this package starts from a table with one value per held-out row. Accuracy,
squared error and log loss are averages of such values. Scores that are not averages, such as R
squared, enter through values whose mean is the score and whose spread is that of the score (its
linearisation), see :func:`_r2_pool`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from difflib import get_close_matches
from math import sqrt

import numpy as np

from .models.base import class_loss

__all__ = ["Scoring", "resolve_scoring", "supported_scores"]


@dataclass(frozen=True)
class Scoring:
    """A score, given by the values of the rows of one held-out fold.

    Parameters
    ----------
    name, label
        The name used in ``scoring=`` and the words used in print.
    needs
        Output of the model that is scored: ``"predict"``, ``"proba"``, or ``"model"`` for a
        function that is called with the fitted model, given as ``rows_of_model``.
    rows
        ``rows(y, output, classes)`` returns one value per row of a fold. The mean is the score.
    greater_is_better
        False for losses.
    bounds
        Range of the values if it is known from the definition of the score.
    limits
        Values that the score cannot leave. Intervals are cut there.
    pool
        For scores that divide by a property of the whole sample. ``pool(y, values)`` gets all
        scored rows and returns ``finish(y, values)``, which turns the values of some rows into
        their final form.
    fold_score
        ``fold_score(y, values)`` is the score of one fold alone. The default is the mean.
    root
        Report the signed square root of the mean, as for the root mean squared error.
    """

    name: str
    label: str
    needs: str
    rows: Callable
    greater_is_better: bool = True
    bounds: tuple[float, float] | None = None
    limits: tuple[float, float] = (-np.inf, np.inf)
    pool: Callable | None = None
    fold_score: Callable | None = None
    root: bool = False
    rows_of_model: Callable | None = None

    def report(self, value: float) -> float:
        """Value on the scale of the user, from a value on the scale of the rows."""
        if not self.root:
            return float(value)
        return float(np.copysign(sqrt(abs(value)), value))


# ------------------------------------------------------------------------ values of the rows
def one_column(output):
    """A vector for a matrix with one column, which CatBoost and many network libraries return."""
    output = np.asarray(output)
    return output[:, 0] if output.ndim == 2 and output.shape[1] == 1 else output


def _numbers(y, output):
    y, output = np.asarray(y, dtype=float), one_column(output).astype(float)
    if y.ndim != 1 or output.shape != y.shape:
        raise ValueError(f"predictions of shape {output.shape} do not match {y.shape} targets")
    return y, output


def _correct(y, output, classes):
    output = one_column(output)
    if output.shape != np.shape(y):
        raise ValueError("accuracy needs one predicted label per row")
    if output.dtype.kind == "f" and np.any(output != np.round(output)) and (
            not np.isin(output, classes).all()):
        raise ValueError("accuracy needs predicted labels, but the predictions are numbers that "
                         "are no labels; choose another score, for example scoring='r2'")
    return output == np.asarray(y)


def most_probable(output, classes):
    """Labels from one column of probabilities per class, or from that of the second of two."""
    best = (output > 0.5).astype(int) if output.ndim == 1 else output.argmax(axis=1)
    return classes[best]


def likely_labels(output, classes):
    """The more probable class if a training function returns probabilities, else its labels."""
    output = one_column(output)
    if output.dtype.kind != "f" or not output.size or output.min() < 0 or output.max() > 1:
        return output
    per_class = output.ndim == 2 and output.shape[1] == len(classes)
    second = output.ndim == 1 and len(classes) == 2 and not np.isin(output, classes).all()
    return most_probable(output, classes) if per_class or second else output


def _squared(y, output, classes):
    y, output = _numbers(y, output)
    return (y - output) ** 2


def _absolute(y, output, classes):
    y, output = _numbers(y, output)
    return np.abs(y - output)


def _percentage(y, output, classes):
    y, output = _numbers(y, output)
    return np.abs(y - output) / np.maximum(np.abs(y), np.finfo(float).eps)


def _squared_log(y, output, classes):
    y, output = _numbers(y, output)
    if min(y.min(), output.min()) < 0:
        raise ValueError("the squared logarithmic error needs nonnegative targets and predictions")
    return (np.log1p(y) - np.log1p(output)) ** 2


def _poisson(y, output, classes):
    y, output = _numbers(y, output)
    if y.min() < 0 or output.min() <= 0:
        raise ValueError("the Poisson deviance needs y >= 0 and positive predictions")
    ratio = np.where(y > 0, y / output, 1.0)
    return 2 * (y * np.log(ratio) - y + output)


def _gamma(y, output, classes):
    y, output = _numbers(y, output)
    if min(y.min(), output.min()) <= 0:
        raise ValueError("the Gamma deviance needs positive targets and predictions")
    return 2 * (np.log(output / y) + y / output - 1)


def probabilities(output, classes):
    """Class probabilities as a matrix; a vector holds those of the second of two classes."""
    if len(classes) == 1:
        raise ValueError("this score needs two classes or more, but all rows, or all rows of a "
                         f"training set, are of the class {classes[0]}")
    output = one_column(output).astype(float)
    if output.ndim == 1 and len(classes) == 2:
        output = np.column_stack([1 - output, output])
    if output.ndim != 2 or output.shape[1] != len(classes):
        raise ValueError(f"need one probability per class, {len(classes)} columns")
    return output


def _log_loss(y, output, classes):
    return class_loss("log_loss", probabilities(output, classes), classes, np.asarray(y))


def _brier(y, output, classes):
    half = class_loss("brier", probabilities(output, classes), classes, np.asarray(y))
    return half if len(classes) == 2 else 2 * half  # scikit-learn halves it for two classes only


def _r2_pool(y, a):
    """Values with the R squared of the whole run as their mean, from squared errors ``a``.

    With ``A`` the mean squared error and ``B`` the variance of the targets over all scored rows, R
    squared is ``1 - A / B``. A small change of the sample moves it by the mean of
    ``-(a - (A / B) b) / B``, where ``b`` is the squared deviation of a target from the mean. One
    denominator for all folds avoids the downward bias that small folds give to R squared.
    """
    y = np.asarray(y, dtype=float)
    center, A = y.mean(), np.mean(a)
    B = np.mean((y - center) ** 2)
    if B == 0:
        raise ValueError("R squared is not defined: all targets are equal")

    def finish(y, a):
        b = (np.asarray(y, dtype=float) - center) ** 2
        return 1 - A / B - (a - A / B * b) / B

    return finish


def _r2_fold(y, a):
    spread = np.var(np.asarray(y, dtype=float))
    return float(1 - np.mean(a) / spread) if spread > 0 else float("nan")


def _negative(rows):
    def values(y, output, classes):
        return -rows(y, output, classes)

    return values


_LOSSES = {
    # name: (label, output that is scored, values, range)
    "mean_squared_error": ("mean squared error", "predict", _squared, None),
    "mean_absolute_error": ("mean absolute error", "predict", _absolute, None),
    "mean_absolute_percentage_error": ("mean absolute percentage error", "predict", _percentage,
                                       None),
    "mean_squared_log_error": ("mean squared log error", "predict", _squared_log, None),
    "mean_poisson_deviance": ("mean Poisson deviance", "predict", _poisson, None),
    "mean_gamma_deviance": ("mean Gamma deviance", "predict", _gamma, None),
    "log_loss": ("log loss", "proba", _log_loss, None),
    "brier_score": ("Brier score", "proba", _brier, (0.0, 1.0)),
}
_ROOTS = {
    "root_mean_squared_error": ("root mean squared error", "mean_squared_error"),
    "root_mean_squared_log_error": ("root mean squared log error", "mean_squared_log_error"),
}


def _table():
    out = {
        "accuracy": Scoring("accuracy", "accuracy", "predict", _correct, bounds=(0.0, 1.0),
                           limits=(0.0, 1.0)),
        "r2": Scoring("r2", "R squared", "predict", _squared, limits=(-np.inf, 1.0),
                     pool=_r2_pool, fold_score=_r2_fold),
    }
    for name, (label, needs, rows, bounds) in _LOSSES.items():
        out[name] = Scoring(name, label, needs, rows, False, bounds, bounds or (0.0, np.inf))
        flipped = None if bounds is None else (-bounds[1], -bounds[0])
        out["neg_" + name] = Scoring("neg_" + name, "neg_" + name, needs, _negative(rows),
                                    True, flipped, flipped or (-np.inf, 0.0))
    for name, (label, square) in _ROOTS.items():
        out[name] = replace(out[square], name=name, label=label, root=True)
        out["neg_" + name] = replace(out["neg_" + square], name="neg_" + name,
                                     label="neg_" + name, root=True)
    return out


ROW_SCORES = _table()

#: scores of a whole fold, see _fold_scores.py: words for print, and what the score looks at
FOLD_SCORES = {
    "roc_auc": ("AUC", "ranking"),
    "average_precision": ("average precision", "ranking"),
    "f1": ("F1", "threshold"),
    "precision": ("precision", "threshold"),
    "recall": ("recall", "threshold"),
    "specificity": ("specificity", "threshold"),
    "matthews_corrcoef": ("Matthews correlation", "threshold"),
    "balanced_accuracy": ("balanced accuracy", "threshold"),
    "f1_macro": ("macro F1", "labels"),
}
#: functions of scikit-learn whose ``make_scorer`` objects are understood
_FUNCTIONS = {
    "accuracy_score": "accuracy", "r2_score": "r2", "log_loss": "neg_log_loss",
    "brier_score_loss": "neg_brier_score",
}
_FUNCTIONS |= {name: "neg_" + name for name in (*_LOSSES, *_ROOTS)
               if name.endswith(("error", "deviance"))}
#: the same for the scores of a whole fold
_FOLD_FUNCTIONS = {
    "roc_auc_score": "roc_auc", "average_precision_score": "average_precision",
    "f1_score": "f1", "precision_score": "precision", "recall_score": "recall",
    "balanced_accuracy_score": "balanced_accuracy", "matthews_corrcoef": "matthews_corrcoef",
}
#: short names that other programs use, for the message about a name that is not known
_ALSO_CALLED = {
    "auc": "roc_auc", "auroc": "roc_auc", "ap": "average_precision", "auprc": "average_precision",
    "pr_auc": "average_precision", "acc": "accuracy", "sensitivity": "recall",
    "mcc": "matthews_corrcoef", "macro_f1": "f1_macro", "logloss": "log_loss",
    "cross_entropy": "log_loss", "brier": "brier_score", "mse": "mean_squared_error",
    "rmse": "root_mean_squared_error", "mae": "mean_absolute_error", "r_squared": "r2",
    "mape": "mean_absolute_percentage_error", "msle": "mean_squared_log_error",
}


def supported_scores() -> list[str]:
    """Names accepted by ``scoring=``. Those of scikit-learn with ``neg_`` also work without it.

    >>> from cvtrace import supported_scores
    >>> {"roc_auc", "neg_log_loss", "log_loss"} <= set(supported_scores())
    True
    """
    return sorted([*ROW_SCORES, *FOLD_SCORES])


def _from_scorer(scorer) -> Scoring:
    """The metric behind an object made by ``sklearn.metrics.make_scorer``."""
    function, options = getattr(scorer._score_func, "__name__", ""), getattr(scorer, "_kwargs", {})
    if function in _FOLD_FUNCTIONS and set(options) <= {"pos_label"}:
        name, label = _FOLD_FUNCTIONS[function], options.get("pos_label", 1)
        what = "" if label == 1 else f", and y == {label!r} as the target"
        raise ValueError(f"pass scoring={name!r} instead of {scorer!r}{what}")
    name = _FUNCTIONS.get(function)
    if name is None or options:
        raise ValueError(
            f"cannot split {scorer!r} into one value per row; pass a name such as 'accuracy', or a "
            "function scorer(model, X, y) that returns one value per row"
        )
    if getattr(scorer, "_sign", 1) > 0:  # make_scorer negates if greater_is_better is False
        name = name.removeprefix("neg_")
    return ROW_SCORES[name]


def _from_function(scorer) -> Scoring:
    name = getattr(scorer, "__name__", type(scorer).__name__)
    return Scoring(name, name, "model", _as_given, rows_of_model=scorer)


def _as_given(y, output, classes):
    return output


def _unknown(name: str) -> str:
    """The message about a name that is not known, with the name that was probably meant."""
    known, plain = supported_scores(), name.strip().lower().replace("-", "_").replace(" ", "_")
    close = [_ALSO_CALLED[plain]] if plain in _ALSO_CALLED else get_close_matches(plain, known, 1)
    if close:
        return (f"unknown or unsupported score {name!r}: did you mean {close[0]!r}? "
                "cvtrace.supported_scores() lists all names")
    names = ", ".join(one for one in known if not one.startswith("neg_"))
    return (f"unknown or unsupported score {name!r}; choose from {names}. In Python, a function "
            "scorer(model, X, y) that returns one value per row works as well")


def resolve_scoring(scoring, classifier: bool, y) -> Scoring:
    """The metric for a value of ``scoring=``.

    ``None`` means what it means in scikit-learn: accuracy for a classifier, R squared otherwise.
    """
    if scoring is None:
        scoring = "accuracy" if classifier else "r2"
    if isinstance(scoring, Scoring):
        return scoring
    if callable(scoring):
        module = str(getattr(scoring, "__module__", ""))
        if module.startswith("sklearn.metrics.") and "._scorer" not in module:
            raise ValueError(f"{getattr(scoring, '__name__', scoring)} compares two arrays; pass a "
                             "name such as 'accuracy' or 'neg_mean_absolute_error', or a function "
                             "scorer(model, X, y) that returns one value per row")
        return _from_scorer(scoring) if hasattr(scoring, "_score_func") else _from_function(scoring)
    if not isinstance(scoring, str):
        raise ValueError("scoring must be a name or a function scorer(model, X, y)")
    if scoring in FOLD_SCORES:
        from ._fold_scores import fold_scoring

        return fold_scoring(scoring, y)
    if scoring not in ROW_SCORES:
        raise ValueError(_unknown(scoring))
    metric = ROW_SCORES[scoring]
    if scoring.endswith("brier_score") and len(np.unique(y)) > 2:
        wide = tuple(2 * v for v in metric.bounds)
        metric = replace(metric, bounds=wide, limits=wide)
    return metric
