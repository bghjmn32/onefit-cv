"""``compare``: is A better than B? ``test_against_chance``: is A better than a guess?"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, fields, replace
from math import pi, sqrt
from typing import Any

import numpy as np
from scipy.stats import binom, norm

from ._checks import check_count, check_level
from ._ci import (
    BY_CLASS,
    FoldResult,
    check_extra_fits,
    common,
    copied,
    doubts,
    measure,
    percent,
    plain,
    remarks,
    rows_of,
    scoring_of,
    spell,
    targets,
)
from ._engine import Bar, Candidate, Engine
from ._fold_scores import FoldScoreEngine, make_engine
from ._scoring import FOLD_SCORES, ROW_SCORES, Scoring, resolve_scoring
from ._splits import make_split, may_be_by_class
from .models.base import Model
from .paired_score import paired_score_interval

__all__ = ["ChanceTest", "Comparison", "compare", "test_against_chance"]


# --------------------------------------------------------------------------------------- two models
@dataclass(frozen=True, kw_only=True, repr=False)
class Comparison(FoldResult):
    """Result of :func:`compare`. Print it for a summary in words.

    Attributes
    ----------
    difference
        Score of A minus score of B on the same folds.
    low, high
        Ends of the interval for the difference, averaged over the K pairs of fold models.
    p_value
        Two-sided, for the hypothesis of no difference. It is above ``1 - level`` if and only if
        the interval contains zero.
    usual_p_value
        The p-value that ignores the covariance between folds.
    better
        ``"A"`` or ``"B"`` if the interval excludes zero, otherwise ``None``. For a scoring function
        of your own the higher value counts as better, as in scikit-learn.
    score_a, score_b
        The two cross-validated scores.
    fold_differences
        Difference in every fold.
    interval, usual_interval, half, widening, extra_fits, method, ratio, noise_sd, df
    warnings, notes
        As in :class:`cvtrace.CrossValCI`, for the difference. So are ``values`` and ``folds``.
    """

    difference: float
    p_value: float
    usual_p_value: float
    better: str | None
    score_a: float
    score_b: float
    fold_differences: np.ndarray

    def __repr__(self) -> str:
        gap, low, high = spell(self.low, self.high, self.difference, sign=True)
        return (f"Comparison({self.metric}: A - B = {gap}, interval=({low}, {high}), "
                f"{p_text(self.p_value)}, better={self.better!r})")

    def __str__(self) -> str:
        gap, low, high = spell(self.low, self.high, self.difference, sign=True)
        a, b = spell(self.low, self.high, self.score_a, self.score_b)[:2]
        winner = "no clear winner, the interval contains zero"
        if self.better:  # nothing says whether a function of the user is a score or a cost
            own = self.greater_is_better and self.metric not in (*ROW_SCORES, *FOLD_SCORES)
            winner = f"{self.better} is {'higher' if own else 'better'}"
        lines = [f"{self.label}: A {a}, B {b}  {self._size()}",
                 f"  A - B            {gap}, {percent(self.level)} interval [{low}, {high}], "
                 f"{p_text(self.p_value)}: {winner}"]
        about = f"the average difference of the {self.cv} pairs of fold models on new data"
        usual = f"; it gives {p_text(self.usual_p_value)}"
        return "\n".join(lines + self._tail(about, sign=True, usual=usual))


def p_text(p: float) -> str:
    """``p = 0.012`` or ``p < 0.0001``."""
    if p < 1e-4:
        return "p < 0.0001"
    return f"p = {p:.4f}" if p < 0.001 else f"p = {p:.3f}" if p < 0.1 else f"p = {p:.2f}"


def compare(
    model_a: Any,
    model_b: Any,
    X: Any,
    y: Any,
    cv: Any = 5,
    scoring: str | Callable | None = None,
    groups: Any = None,
    extra_fits: int | str = "auto",
    level: float = 0.95,
    random_state: int = 0,
    n_jobs: int | None = None,
    params: dict | None = None,
) -> Comparison:
    """Which of two models is better, with an interval and a p-value for the difference.

    Both models are trained and scored on the same folds, and the interval is computed from the
    differences of the scores of every row. This is much shorter than what two separate intervals
    suggest, and it still includes the covariance between folds.

    Parameters
    ----------
    model_a, model_b : estimator, or function ``fit(X, y)``
        Estimators or functions as in :func:`cvtrace.cross_val_ci`. To ask whether a model is better
        than a constant, use ``DummyClassifier()`` or ``DummyRegressor()`` of scikit-learn.
    X : {array-like, sparse matrix, dataframe} of shape (n_samples, n_features)
        Data, as in :func:`cvtrace.cross_val_ci`.
    y : array-like of shape (n_samples,)
        One target per row.
    cv : int, splitter, iterable or fold labels, default=5
        Folds, as in :func:`cvtrace.cross_val_ci`, but of one round only.
    scoring : str or callable, default=None
        Score, as in :func:`cvtrace.cross_val_ci`.
    groups : array-like of shape (n_samples,), default=None
        Group of every row, as in :func:`cvtrace.cross_val_ci`.
    extra_fits : int, "auto" or "seed", default="auto"
        Extra fits for each model, as in :func:`cvtrace.cross_val_ci`. The formula path needs a
        formula for both models.
    level : float, default=0.95
        Confidence level.
    random_state : int, default=0
        Seed, as in :func:`cvtrace.cross_val_ci`.
    n_jobs : int, default=None
        Processes, as in :func:`cvtrace.cross_val_ci`.
    params : dict, default=None
        Arguments for the training, as in :func:`cvtrace.cross_val_ci`. Both models get the same.

    Returns
    -------
    Comparison
        With ``difference`` (A minus B), ``low``, ``high``, ``p_value``, ``better``, ``score_a``,
        ``score_b`` and the fields of :class:`cvtrace.CrossValCI`.

    See Also
    --------
    cvtrace.onefit_bar : The interval from one more fit of each learner, with its theorem.
    cvtrace.test_against_chance : A classifier against guessing.

    Notes
    -----
    For accuracy and other scores of 0 and 1, the interval also contains zero whenever the exact
    sign test on the rows where the models disagree does not reject. This matters if they disagree
    on a few rows only.

    ``extra_fits=1`` is not the interval of the theorem for one more fit of each learner: the
    variance is capped, and the critical value is the normal one, which is too small near a tie. For
    the interval of the theorem use :func:`cvtrace.onefit.onefit_bar`. The folds and the new fold
    are drawn without a look at the classes. If you pass folds that were drawn class by class, the
    variance need not be large enough on average, see :func:`cvtrace.planned_fold`; there is a
    warning if they look like it, and always for classes in groups.

    The p-value is for one comparison. If you compare many models, correct for it, for example by
    ``level=1 - 0.05 / number_of_comparisons``. For the winner of a grid see
    :func:`cvtrace.select_winner`.

    Examples
    --------
    >>> from sklearn.datasets import load_breast_cancer
    >>> from sklearn.neighbors import KNeighborsClassifier
    >>> from cvtrace import compare
    >>> X, y = load_breast_cancer(return_X_y=True)
    >>> result = compare(KNeighborsClassifier(10), KNeighborsClassifier(1), X, y)
    >>> result.extra_fits, result.low < result.difference < result.high
    (0, True)
    """
    level, extra_fits = check_level(level), check_extra_fits(extra_fits)
    seed = check_count("random_state", random_state, 0)
    y, classifier = targets(model_a, y)
    if targets(model_b, y)[1] != classifier:
        if scoring is None:
            raise ValueError("one model is a classifier and the other is not; name the score with "
                             "scoring=...")
        classifier = True
    if isinstance(model_a, Model) != isinstance(model_b, Model):
        raise ValueError("compare a model of this package with another one of this package")
    metrics = [scoring_of(model, scoring, classifier, y) for model in (model_a, model_b)]
    if metrics[0].label != metrics[1].label:
        raise ValueError(f"A is scored by {metrics[0].label} and B by {metrics[1].label}")
    metrics = [_without_root(metric) for metric in metrics]
    n = rows_of(X, y)
    by_class = classifier and extra_fits != 1
    split = make_split(cv, n, y, groups, by_class, np.random.default_rng(seed), X)
    candidates = [Candidate(model, X, y, metric, seed, params)
                  for model, metric in zip((model_a, model_b), metrics, strict=True)]
    engine = make_engine(candidates, y, split, level, seed, n_jobs)
    bar = measure(engine, extra_fits, classifier)
    metric = engine.candidates[0].metric
    p, warnings, notes = bar.p_value, doubts(engine, bar), remarks(engine, bar)
    if classifier and bar.method == "new_fold" and may_be_by_class(cv, split, y):
        warnings.append(BY_CLASS)
    usual_p = 1.0 if bar.within == 0 else float(
        2 * norm.sf(abs(bar.estimate) / sqrt(bar.within / split.n_units)))
    if metric.bounds == (0.0, 1.0) and np.isin(engine.raw[:, engine.scored], (0, 1)).all():
        p, usual_p, more = _zero_one_scores(engine, bar, p, usual_p)
        notes += more
        if engine.split.unit is None:  # the exact limits hold without any spread as well
            warnings = [text for text in warnings if "no interval" not in text]
    elif bar.within == 0 and not bar.values.any():
        bar.low = bar.high = 0.0
        warnings = [text for text in warnings if "no interval" not in text]
        notes.append("both models give every row the same score")
    score_a, score_b = engine.scores()
    better = None
    if p < 1 - level:
        better = "A" if (bar.estimate > 0) == metric.greater_is_better else "B"
    span = metric.limits[1] - metric.limits[0]
    ends = bar.low, bar.high, bar.estimate - bar.usual_half, bar.estimate + bar.usual_half
    return Comparison(
        difference=bar.estimate, p_value=p, usual_p_value=usual_p, better=better, score_a=score_a,
        score_b=score_b, fold_differences=engine.fold_scores(0) - engine.fold_scores(1),
        warnings=tuple(warnings), notes=tuple(notes),
        **common(engine, bar, metric, n, [float(np.clip(v, -span, span)) for v in ends]))


def _without_root(metric: Scoring) -> Scoring:
    """A root mean squared error as a mean over rows, by linearisation at the K-fold value."""
    if not metric.root:
        return metric

    def pool(y, values):
        mean = np.mean(values)
        root = np.copysign(sqrt(abs(mean)), mean)

        def finish(y, values):
            return root + (values - mean) / (2 * abs(root)) if root else values

        return finish

    def fold_score(y, values):
        return metric.report(np.mean(values))

    return replace(metric, root=False, pool=pool, fold_score=fold_score)


def _zero_one_scores(engine: Engine, bar: Bar, p, usual_p):
    """Exact limits for scores of 0 and 1, which count if the models disagree on few rows."""
    a, b = engine.raw[:, engine.scored]
    only_a, only_b, n = int(np.sum(a > b)), int(np.sum(b > a)), len(a)
    apart = only_a + only_b
    if engine.split.unit is None:
        cross = bar.ratio * bar.within if np.isfinite(bar.ratio) else np.inf
        low, high, _ = paired_score_interval(1 - b, 1 - a, engine.row_fold[engine.scored],
                                             cross=cross, alpha=1 - engine.level)
        if bar.within == 0:
            bar.low, bar.high, p = low, high, 0.0 if abs(only_a - only_b) == n else 1.0
        bar.low, bar.high = min(low, bar.low), max(high, bar.high)
        sign_test = min(1.0, 2 * float(binom.cdf(min(only_a, only_b), apart, 0.5)))
        p = max(p, sign_test, min(1.0, 2 * (1 - abs(only_a - only_b) / n) ** n))
        if p >= 1 - engine.level:  # the interval agrees with the p-value
            bar.low, bar.high = min(bar.low, 0.0), max(bar.high, 0.0)
    notes = []
    if apart < 10:
        notes = ["the models are right and wrong on the same rows" if apart == 0 else
                 f"only {apart} rows tell the models apart"]
    return p, usual_p, notes


# ------------------------------------------------------------------------------------------- chance
#: variance of a score without signal relative to independent rows, for balanced labels
NO_SIGNAL = {"accuracy": 1 + 2 / pi, "roc_auc": 1 + 3 / pi}


@dataclass(frozen=True, kw_only=True, repr=False)
class ChanceTest:
    """Result of :func:`test_against_chance`. Print it for a summary in words.

    Attributes
    ----------
    score, chance
        The cross-validated score and what guessing achieves.
    p_value
        One-sided, for the hypothesis that the features say nothing about the labels.
    usual_p_value
        The same without the correction. It is too small.
    factor
        The standard error of independent rows is multiplied by this number.
    statistic
        ``(score - chance)`` divided by the corrected standard error, a standard normal variable
        without signal.
    fold_scores, warnings, notes, n_scored
        Score of every fold, reasons not to rely on the test, remarks, and the number of rows
        scored.
    """

    metric: str
    score: float
    chance: float
    statistic: float
    p_value: float
    usual_p_value: float
    factor: float
    fold_scores: np.ndarray
    n_scored: int
    warnings: tuple[str, ...] = ()
    notes: tuple[str, ...] = ()
    label: str = field(default="", compare=False)

    def to_dict(self) -> dict:
        """Plain numbers, strings and lists, ready for JSON."""
        out = {item.name: getattr(self, item.name) for item in fields(self) if item.name != "label"}
        return {name: [plain(v) for v in value] if isinstance(value, tuple | np.ndarray)
                else plain(value) for name, value in out.items()}

    def __repr__(self) -> str:
        return (f"ChanceTest({self.metric}={self.score:.3f}, chance={self.chance:.3f}, "
                f"{p_text(self.p_value)})")

    def __str__(self) -> str:
        lines = [f"{self.label} {self.score:.3f} against {self.chance:.3f} for guessing: "
                 f"{p_text(self.p_value)}, one-sided  "
                 f"({len(self.fold_scores)}-fold cross-validation, {self.n_scored} rows)",
                 *(f"  WARNING          {text}" for text in self.warnings),
                 f"  usual test       {p_text(self.usual_p_value)}: treats the folds as "
                 "independent",
                 f"  correction       standard error times {self.factor:.2f}, no extra fit"]
        return "\n".join(lines + [f"  note             {note}" for note in self.notes])


def test_against_chance(
    model: Any,
    X: Any,
    y: Any,
    cv: Any = 5,
    scoring: str | Callable | None = None,
    groups: Any = None,
    random_state: int = 0,
    n_jobs: int | None = None,
    params: dict | None = None,
) -> ChanceTest:
    """Is a classifier better than guessing? A one-sided test without extra fits.

    Without any signal, cross-validated accuracy still varies more than the accuracy of independent
    guesses, because the folds share training rows. For balanced labels the standard error is too
    small by a constant: 1.28 for accuracy and 1.40 for the area under the ROC curve.

    Parameters
    ----------
    model : estimator, or function ``fit(X, y)``
        A classifier, or a function ``fit(X_train, y_train)`` that returns ``predict(X)``.
    X : {array-like, sparse matrix, dataframe} of shape (n_samples, n_features)
        Data, as in :func:`cvtrace.cross_val_ci`.
    y : array-like of shape (n_samples,)
        Class of every row.
    cv : int, splitter, iterable or fold labels, default=5
        Folds, as in :func:`cvtrace.cross_val_ci`, but of one round only.
    scoring : str or callable, default=None
        ``"accuracy"``, the default, or ``"roc_auc"``, computed in every fold and averaged. For any
        other score compare the model with a constant: ``compare(model, DummyClassifier(), X, y)``.
    groups : array-like of shape (n_samples,), default=None
        Group of every row, as in :func:`cvtrace.cross_val_ci`.
    random_state : int, default=0
        Seed, as in :func:`cvtrace.cross_val_ci`.
    n_jobs : int, default=None
        Processes, as in :func:`cvtrace.cross_val_ci`.
    params : dict, default=None
        Arguments for the training, as in :func:`cvtrace.cross_val_ci`.

    Returns
    -------
    ChanceTest
        With ``score``, ``chance``, ``p_value``, ``usual_p_value``, ``factor`` and ``statistic``.

    Notes
    -----
    The two constants are derived for two classes of equal size, stratified folds, many effective
    features and learners that are nearly linear in the labels, such as ridge, linear discriminants
    and linear support vector machines. For any other share of the classes, or with ``groups``, the
    factor is the largest one that a learner can need (1.64 for five folds). The hypothesis is that
    of no signal at all. To test a small difference between two models use :func:`cvtrace.compare`.

    Examples
    --------
    >>> import numpy as np
    >>> from sklearn.linear_model import RidgeClassifier
    >>> from cvtrace import test_against_chance
    >>> rng = np.random.default_rng(0)
    >>> X, y = rng.normal(size=(200, 50)), np.arange(200) % 2
    >>> test_against_chance(RidgeClassifier(), X, y).p_value > 0.05
    True
    """
    name = "accuracy" if scoring is None else scoring
    if not isinstance(name, str) or name not in NO_SIGNAL:
        raise ValueError("scoring must be 'accuracy' or 'roc_auc'; for other scores use compare "
                         "with DummyClassifier() or DummyRegressor()")
    seed = check_count("random_state", random_state, 0)
    y, classifier = targets(model, y)
    if not classifier:
        raise ValueError("this test is for classifiers; for regression use compare with "
                         "DummyRegressor()")
    n, metric = rows_of(X, y), resolve_scoring(name, True, y)
    if len(np.unique(y)) < 2:
        raise ValueError("accuracy needs at least two classes")
    split = make_split(cv, n, y, groups, True, np.random.default_rng(seed), X)
    learner = Candidate(model, X, y, metric, seed, params)
    engine = make_engine([learner], y, split, 0.95, seed, n_jobs)
    engine.run_folds()
    score, (chance, variance) = engine.scores()[0], _guessing(engine)
    factor, notes = _chance_factor(engine)
    usual = (score - chance) / sqrt(variance)
    return ChanceTest(
        metric=name, label=metric.label, score=score, chance=chance, statistic=usual / factor,
        p_value=float(norm.sf(usual / factor)), usual_p_value=float(norm.sf(usual)), factor=factor,
        fold_scores=engine.fold_scores(), n_scored=len(engine.scored),
        warnings=tuple(copied(engine)), notes=tuple(notes))


def _guessing(engine: Engine) -> tuple[float, float]:
    """Score of a guess, and the variance of the score if labels are independent of features."""
    truth, K = engine.y[engine.scored], engine.split.K
    if isinstance(engine, FoldScoreEngine):  # variance of a Mann-Whitney statistic in every fold
        positive = [int(engine.code[rows].sum()) for rows in engine.rows]
        size = [len(rows) for rows in engine.rows]
        return 0.5, sum((r + 1) / (12 * m * (r - m)) for m, r in zip(positive, size, strict=True)
                        ) / K**2
    share = float(np.unique(truth, return_counts=True)[1].max() / len(truth))
    variance = share * (1 - share) / len(truth)
    if engine.split.unit is not None:
        variance = max(variance, engine.worst_case().within / engine.split.n_units)
    return share, variance


def _chance_factor(engine: Engine) -> tuple[float, list[str]]:
    """Factor of the standard error of independent rows, and remarks."""
    split, notes = engine.split, []
    count = np.unique(engine.y[engine.scored], return_counts=True)[1]
    if split.unit is not None:
        why = "groups"
    elif len(count) > 2:
        why = f"{len(count)} classes"
    else:
        why = "classes of unequal size" if count.max() > 0.55 * count.sum() else ""
    limit = engine.limit
    if why:
        notes.append(f"with {why} the factor is the largest one that can be needed")
    else:  # variance 1 + 2/pi or 1 + 3/pi for many independent features (no-signal theorem)
        limit = min(limit, NO_SIGNAL[engine.candidates[0].metric.name])
    if split.n_left_over:
        what = "rows" if split.unit is None else "groups"
        notes.append(f"{split.n_left_over} {what} beyond folds of equal size are not scored")
    return sqrt(limit), notes


test_against_chance.__test__ = False  # the name must not make pytest collect it
