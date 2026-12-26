"""Scores that belong to a whole fold and not to a row: AUC, F1, balanced accuracy and others.

:func:`cvtrace.cross_val_ci` and :func:`cvtrace.compare` come here for ``FOLD_SCORES``. The
score of every fold is that of scikit-learn, and the K values are averaged. For the interval,
:mod:`cvtrace.metrics` turns a score into one number per row, its share in the score, and
:func:`cvtrace.metric_bar` reads the covariance between folds from two extra fits.
"""

from __future__ import annotations

import warnings
from dataclasses import dataclass
from math import sqrt

import numpy as np

from ._engine import Bar, Candidate, Engine, prediction, take
from ._formulas import NoFormula
from ._scoring import FOLD_SCORES, Scoring, one_column
from .echo_metric import metric_bar
from .metrics import (
    MIN_CLASS_ROWS,
    MIN_EFFECTIVE_ROWS,
    effective_rows,
    get_metric,
    macro_f1,
    macro_recall,
)


@dataclass(frozen=True)
class FoldScoring(Scoring):
    """A score of a whole fold, computed by ``score``, an object of :mod:`cvtrace.metrics`.

    ``looks_at`` is ``"ranking"``, ``"threshold"`` or ``"labels"``: the order of the scores, the
    side of the threshold on which they lie, or the predicted labels alone.
    """

    looks_at: str = "ranking"
    score: object = None
    classes: np.ndarray = None


#: scores that change if the two classes trade places
ONE_SIDED = {"f1", "precision", "recall", "specificity", "average_precision"}


def positive_class(classes) -> str | None:
    """The second of two classes, in print, unless the labels say themselves which one counts."""
    if len(classes) != 2 or (classes[1] == 1 and classes[0] in (0, -1)):  # also False and True
        return None
    return repr(classes[1].item() if isinstance(classes[1], np.generic) else classes[1])


def fold_scoring(name: str, y) -> FoldScoring:
    """The metric for one name of ``FOLD_SCORES`` and these labels."""
    label, looks_at = FOLD_SCORES[name]
    classes = np.unique(y)
    if name in ONE_SIDED and positive_class(classes):
        label += f" (positive class {positive_class(classes)})"
    if len(classes) < 2:
        raise ValueError(f"scoring={name!r} needs at least two classes")
    if name == "f1_macro" or (name == "balanced_accuracy" and len(classes) > 2):
        looks_at = "labels"
        score = (macro_f1 if name == "f1_macro" else macro_recall)(len(classes))
    elif len(classes) > 2:
        raise ValueError(f"scoring={name!r} is for two classes, and y has {len(classes)}; use "
                         "'balanced_accuracy', 'f1_macro' or 'log_loss'")
    else:
        score = get_metric(name)
    low = -1.0 if name == "matthews_corrcoef" else 0.0
    return FoldScoring(name, label, "fold", None, limits=(low, 1.0), looks_at=looks_at, score=score,
                      classes=classes)


def make_engine(candidates, y, split, level, seed, n_jobs=None) -> Engine:
    """The engine that fits the metric."""
    kind = FoldScoreEngine if isinstance(candidates[0].metric, FoldScoring) else Engine
    return kind(candidates, y, split, level, seed, n_jobs)


# -------------------------------------------------------------------------------- output of a model
def _outputs(candidate: Candidate, train, test):
    """Score and predicted class of every row of ``test``, as two columns of numbers.

    Scores above one half mean the second class. A ranking takes the scores as they are.
    """
    metric, X_test, fitted = candidate.metric, take(candidate.X, test), candidate.train(train)
    if candidate.kind == "function":
        needs = "predict" if metric.looks_at == "labels" else "proba"
        return from_output(metric, prediction(fitted, needs)(X_test))
    if metric.looks_at == "ranking":
        code = np.zeros(len(test))
    else:
        code = _codes(metric.classes, one_column(fitted.predict(X_test)))
    if metric.looks_at == "labels":
        score = code
    elif hasattr(fitted, "decision_function"):
        score = np.asarray(fitted.decision_function(X_test), dtype=float)
        score = score if metric.looks_at == "ranking" else score + 0.5
    elif hasattr(fitted, "predict_proba"):
        score = np.asarray(fitted.predict_proba(X_test), dtype=float)
        score = score[:, 1] if score.shape[1] > 1 else score  # one column: a class is missing
    elif metric.looks_at == "ranking":
        raise ValueError(f"{metric.label} needs decision_function or predict_proba, which "
                         f"{type(fitted).__name__} does not have")
    else:
        score = code
    if score.shape != code.shape:
        raise ValueError(f"every training set needs all classes for {metric.label}; use stratified "
                         "folds")
    return np.stack([score, code], axis=1)


def from_output(metric, out):
    """The two columns from labels, or from probabilities of the second class."""
    out = one_column(out)
    if out.ndim == 2 and out.shape[1] == 2:
        out = out[:, 1]
    if out.ndim != 1:
        raise ValueError(f"{metric.label} needs one number or label per row")
    if metric.looks_at == "ranking":
        if out.dtype.kind not in "biuf":
            raise ValueError(f"{metric.label} needs probabilities, which rank the rows, and the "
                             "predictions are labels")
        return np.stack([out.astype(float), np.zeros(len(out))], axis=1)
    if np.isin(out, metric.classes).all():
        code = _codes(metric.classes, out)
        return np.stack([code, code], axis=1)
    if metric.looks_at == "labels" or out.dtype.kind != "f":
        raise ValueError(f"{metric.label} needs predicted labels that occur in the truth")
    return np.stack([out, out > 0.5], axis=1)


def shares(metric, code, score, rows):
    """Score of every fold, and the share of every row: fold score plus pseudo-loss."""
    value, share = [], np.zeros(len(code))
    for r in rows:
        value.append(metric.score.value(code[r], score[r]))
        share[r] = value[-1] + metric.score.pseudo_losses(code[r], score[r])
    return np.array(value), share


def _codes(classes, labels):
    code = np.searchsorted(classes, labels)
    if not np.array_equal(classes[np.minimum(code, len(classes) - 1)], labels):
        raise ValueError("a predicted label does not occur in y")
    return code.astype(float)


# ------------------------------------------------------------------------------------------- engine
class FoldScoreEngine(Engine):
    """Cross-validation for :class:`FoldScoring`. ``values`` holds the share of every row."""

    def __init__(self, candidates, y, split, level, seed, n_jobs=None):
        super().__init__(candidates, y, split, level, seed, n_jobs)
        self.metric = candidates[0].metric
        if split.unit is not None:
            raise ValueError(f"groups= is not available for scoring={self.metric.name!r}; scores "
                             "with one value per row, such as 'brier_score' or 'accuracy', take "
                             "groups")
        if any(c.kind == "package" for c in candidates):
            raise ValueError(f"scoring={self.metric.name!r} needs an estimator or a training "
                             "function")
        self.code = _codes(self.metric.classes, y).astype(int)
        self.rows = [np.flatnonzero(self.row_fold == k) for k in range(split.K)]

    @staticmethod
    def _evaluate(candidate, train, test):
        """Two columns, score and predicted class, for every row of ``test``."""
        if candidate.kind == "recorded":
            return candidate.outputs(train, test)
        out = _outputs(candidate, train, test)
        if not np.isfinite(out).all():
            raise ValueError("a model gave a score that is infinite or not a number")
        return out

    def _store_folds(self, found):
        raw, self.hard = np.zeros((len(self.candidates), len(self.y))), []
        cut = self.metric.looks_at == "threshold"
        for i, by_fold in enumerate(found):
            score, code = np.concatenate(by_fold).T
            # some classifiers have a threshold of their own; for them the labels are the score
            self.hard.append(cut and not np.array_equal(score > 0.5, code > 0.5))
            raw[i, np.concatenate(self.rows)] = code if self.hard[i] else score
        self._store(raw)

    def _store(self, raw):
        """Fold scores, shares of the rows and their variance within folds."""
        found = [shares(self.metric, self.code, score, self.rows) for score in raw]
        self.raw, self.by_fold = raw, np.array([value for value, _ in found])
        total = sum(sign * share for sign, (_, share) in zip(self.signs, found, strict=True))
        self.values = total[self.scored]
        self.within = float(np.mean([
            self.metric.score.variance(self.code[r], total[r] - total[r].mean())
            for r in self.rows]))

    def scores(self):
        return [float(value.mean()) for value in self.by_fold]

    def fold_scores(self, i=0):
        return self.by_fold[i].copy()

    def by_formula(self) -> Bar:
        raise NoFormula("the formulas are for scores with one value per row")

    def by_plan(self) -> Bar:
        raise ValueError(f"extra_fits=1 is not available for scoring={self.metric.name!r}, which "
                         "needs extra fits in pairs: extra_fits=2, 4 or 0")

    def by_seed(self) -> Bar:
        raise ValueError(f"extra_fits='seed' is not available for scoring={self.metric.name!r}, "
                         "which needs extra fits in pairs: extra_fits=2, 4 or 0")

    def by_repeats(self, others) -> Bar:
        raise ValueError(f"repeated cross-validation is not available for scoring="
                         f"{self.metric.name!r}; use one round, cv=5, or a score with one value "
                         "per row such as 'brier_score'")

    def worst_case(self) -> Bar:
        n, estimate = len(self.scored), float(self.values.mean())
        usual = self._usual_half(self.within)
        half = sqrt(self.limit) * usual if usual > 0 else float("inf")
        return Bar(estimate, estimate - half, estimate + half, usual, "worst_case", 0,
                   se_cap=sqrt(self.limit * self.within / n), within=self.within,
                   values=self.values)

    def by_refits(self, extra_fits: int) -> Bar:
        if self.within == 0:
            return self.worst_case()  # nothing to learn from a refit
        estimate, self.trained = float(self.values.mean()), 0
        # one orientation for A - B and B - A gives the same interval
        order = list(range(len(self.candidates)))
        if len(order) == 2 and estimate < 0:
            order.reverse()
        first, *second = [self._fit_function(i) for i in order]
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", RuntimeWarning)  # few_rows below says it in words
            bar = metric_bar(
                first, self.code[self.scored], self.row_fold[self.scored], self.metric.score,
                fit_b=second[0] if second else None, rounds=extra_fits // 2, level=self.level,
                seed=self.seed, limit=self.limit, force=True)
        n = len(self.scored)
        variance = self.within * float(np.clip(1 + bar["ratio"], 1, self.limit))
        return Bar(estimate, estimate - bar["half"], estimate + bar["half"],
                   self._usual_half(self.within), "two_fits", self.trained, bar["ratio"],
                   bar["noise_sd"], bar["df"], sqrt(variance / n),
                   sqrt(self.limit * self.within / n), self.within, self.values)

    def _fit_function(self, i=0):
        """``fit(w)`` of candidate ``i`` for :func:`cvtrace.metric_bar`: scores of the rows without
        weight, zero elsewhere."""
        def fit(w):
            train, left_out, known = self._task(w)
            out = np.zeros(len(self.y))
            if known:
                out[left_out] = self.raw[i, left_out]
            else:
                self.trained += 1
                score, code = self._evaluate(self.candidates[i], train, left_out).T
                out[left_out] = code if self.hard[i] else score
            return out[self.scored]

        return fit

    def few_rows(self) -> list[str]:
        """Warnings about scores that rest on few rows."""
        fold = self.row_fold[self.scored]
        centred = np.concatenate([self.values[fold == k] - self.values[fold == k].mean()
                                  for k in range(self.split.K)])
        rows, classes = effective_rows(centred), min(
            self.metric.score.class_rows(self.code[self.scored], score[self.scored])
            for score in self.raw) / self.split.K
        if self.within == 0:
            return ["the score is at the end of its range in every fold: no interval can be given"]
        if rows < MIN_EFFECTIVE_ROWS:
            return [f"no more than about {np.ceil(rows):.0f} rows decide this score; below "
                    f"{MIN_EFFECTIVE_ROWS:.0f} the interval is too short too often"]
        if classes < MIN_CLASS_ROWS:
            return [f"only about {classes:.0f} rows of the smallest class per fold; below "
                    f"{MIN_CLASS_ROWS:.0f} the interval is too short too often"]
        return []

    def odd_ranking(self) -> list[str]:
        """A ranking by labels instead of probabilities, or one that is upside down."""
        if self.metric.looks_at != "ranking":
            return []
        scores, out = self.raw[:, self.scored], []
        if any(len(np.unique(row)) == 2 and np.isin(row, (0, 1)).all() for row in scores):
            out.append("the predictions are labels; this score is made for probabilities, which "
                       "rank the rows")
        error = sqrt(self.limit * self.within / len(self.scored))
        if self.metric.name == "roc_auc" and any(
                value.mean() < 0.5 - 3 * error for value in self.by_fold):
            out.append("far below 0.5: are these the probabilities of the other class? "
                       f"{positive_class(self.metric.classes) or 1} is taken as the positive one")
        return out
