"""``cross_val_ci``: cross-validation with an error bar that accounts for how folds depend."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, fields
from math import floor, isfinite, isnan, log10, sqrt
from typing import Any

import numpy as np

from ._checks import check_count, check_level
from ._copies import copies_between_folds
from ._engine import NO_CLONE, Bar, Candidate, Engine
from ._fold_scores import FoldScoreEngine, make_engine
from ._formulas import NoFormula
from ._scoring import Scoring, resolve_scoring
from ._splits import empty_entries, make_splits, may_be_by_class
from .models.base import Model

__all__ = ["CrossValCI", "cross_val_ci"]

BY_CLASS = ("the folds in cv were drawn class by class, or may have been; the variance from "
            "extra_fits=1 then need not be large enough on average, see planned_fold. A number, "
            "for example cv=5, draws them without a look at the classes")


# ------------------------------------------------------------------------------------------- result
@dataclass(frozen=True, kw_only=True, repr=False)
class FoldResult:
    """What all results share: :func:`cross_val_ci`, :func:`cvtrace.compare`, ``cvtrace.torch``."""

    metric: str
    low: float
    high: float
    level: float
    usual_low: float
    usual_high: float
    widening: float
    extra_fits: int
    fold_fits: int
    method: str
    n_rows: int
    n_scored: int
    n_groups: int | None
    greater_is_better: bool
    ratio: float
    noise_sd: float
    df: float
    longest: bool = False
    warnings: tuple[str, ...] = ()
    notes: tuple[str, ...] = ()
    more_rounds: str = ""
    values: np.ndarray = field(default=None, compare=False)
    folds: np.ndarray = field(default=None, compare=False)
    label: str = ""

    @property
    def interval(self) -> tuple[float, float]:
        """The interval that accounts for the covariance between folds."""
        return self.low, self.high

    @property
    def usual_interval(self) -> tuple[float, float]:
        """The interval that ignores it."""
        return self.usual_low, self.usual_high

    @property
    def half(self) -> float:
        """Half the length of the interval."""
        return (self.high - self.low) / 2

    @property
    def cv(self) -> int:
        """Number of folds."""
        return int(self.folds.max()) + 1

    @property
    def rounds(self) -> int:
        """How often the cross-validation was run."""
        return 1 if self.folds.ndim == 1 else len(self.folds)

    def splits(self) -> list[tuple[np.ndarray, np.ndarray]]:
        """The folds as ``(train, test)`` pairs, for the ``cv=`` argument of scikit-learn."""
        return [(np.flatnonzero(fold != k), np.flatnonzero(fold == k))
                for fold in np.atleast_2d(self.folds) for k in range(self.cv)]

    def to_dict(self) -> dict:
        """Plain numbers, strings and lists, ready for JSON; ``None`` for infinite values.

        The values of the rows and their folds are left out.
        """
        out = {}
        for item in fields(self):
            if item.name not in ("values", "folds", "label"):
                value = getattr(self, item.name)
                many = isinstance(value, tuple | np.ndarray)
                out[item.name] = [plain(v) for v in value] if many else plain(value)
        return out

    def _size(self) -> str:
        """Folds and rows, for print."""
        rows = f"{self.n_scored} rows"
        if self.n_groups is not None:
            rows += f" in {self.n_groups} groups"
        often = f" repeated {self.rounds} times" if self.rounds > 1 else ""
        return f"({self.cv}-fold cross-validation{often}, {rows})"

    def _tail(self, about: str, sign: bool = False, usual: str = "") -> list[str]:
        """Lines of the printout after the score and its interval, what spoils them first."""
        lines = [f"  usual error bar  {usual_line(self, sign)}{usual}",
                 f"  models trained   {cost_line(self)}",
                 f"  about            {about}"]
        if self.more_rounds:
            lines.append(f"  more rounds      {self.more_rounds}")
        return ([f"  WARNING          {text}" for text in self.warnings] + lines
                + [f"  note             {note}" for note in self.notes])


@dataclass(frozen=True, kw_only=True, repr=False)
class CrossValCI(FoldResult):
    """Result of :func:`cvtrace.cross_val_ci` and of the functions in :mod:`cvtrace.torch`.

    Print it for a summary in words.

    Attributes
    ----------
    score
        The cross-validated score, over all rows that were scored.
    low, high
        Ends of the interval. It is about the average score of the K fold models on new data.
    interval, usual_interval, half
        The pairs ``(low, high)`` and ``(usual_low, usual_high)``, and half of ``high - low``.
    usual_low, usual_high
        The interval without the covariance between folds: the standard deviation of the scores of
        the rows within a fold, divided by the square root of the number of rows.
    widening
        Length of the interval divided by the length of the usual one.
    extra_fits
        Models trained in addition to the K fold models.
    fold_scores
        Score of every fold, as returned by scikit-learn's ``cross_val_score`` for the same folds.
    method
        ``"formula"`` (all deletions computed from the K fits), ``"two_fits"`` (pairs of extra fits,
        the second chosen after the first), ``"new_fold"`` (one extra fit, a new fold),
        ``"new_seed"`` (the same folds with other seeds, in one extra fit or in several runs),
        ``"repeats"`` (repeated cross-validation), ``"streaming"`` (read while networks train),
        ``"worst_case"`` (the usual interval times the largest factor that can be needed) or
        ``"certificate"`` (a finite-sample bound, used when almost no row is an error).
    warnings
        Reasons not to rely on the interval, printed right below it: too few rows or errors, one row
        that dominates, copies of rows in several folds. Empty if none was found.
    notes
        Other remarks, also printed.
    more_rounds
        How much shorter the interval would be after more rounds of cross-validation, in a sentence.
        Empty after a single round.
    ratio, noise_sd, df
        Covariance between folds relative to the variance within folds, its standard error, and the
        degrees of freedom of the interval. With ``noise_sd`` below 0.6 the interval is close to its
        ideal length; above 2 the reading is mostly noise and the interval is long. With
        ``"new_fold"`` and ``"new_seed"``, and with ``"repeats"`` of fewer rounds than folds, the
        ratio is an upper bound and ``noise_sd`` not a number.
    longest
        Whether this is the longest interval that can be needed, because nothing was measured or the
        extra fits were too noisy to shorten it.
    values, folds
        Contribution of every row to the score, and its fold. Rows that were not scored have the
        value not a number and the fold -1. With repeated cross-validation ``values`` holds averages
        over the rounds, and ``folds`` has one line per round.
    """

    score: float
    fold_scores: np.ndarray

    def __repr__(self) -> str:
        score, low, high = spell(self.low, self.high, self.score)
        return (f"CrossValCI({self.metric}={score}, interval=({low}, {high}), "
                f"widening={self.widening:.2f}, extra_fits={self.extra_fits})")

    def __str__(self) -> str:
        score, low, high = spell(self.low, self.high, self.score)
        first = (f"{self.label} {score}, {percent(self.level)} interval [{low}, {high}]  "
                 f"{self._size()}")
        return "\n".join([first, *self._tail(ABOUT.format(self.fold_fits))])


ABOUT = "the average of the {} fold models on new data, not the model refitted on all rows"


def percent(level: float) -> str:
    """``95%`` or ``97.5%``."""
    return f"{100 * level:g}%"


def usual_line(result, sign: bool = False) -> str:
    """The usual interval and how it compares, for print."""
    low, high = spell(result.usual_low, result.usual_high, sign=sign)
    if result.usual_high == result.usual_low:
        return f"[{low}, {high}]: a single point, which says nothing"
    factor = result.widening
    if not isfinite(factor):
        return f"[{low}, {high}]"
    if result.longest:
        return f"[{low}, {high}]: up to {factor:.2f} times too short"
    if result.method in ("new_fold", "new_seed", "repeats") and isnan(result.noise_sd) and (
            factor > 1.05):
        return f"[{low}, {high}]: up to about {factor:.2f} times too short"
    if factor > 1.05:
        return f"[{low}, {high}]: too short, by a factor of {factor:.2f}"
    if factor < 0.95:
        return f"[{low}, {high}]: too long, the right length is {factor:.2f} of it"
    if result.warnings:
        return f"[{low}, {high}]: the same length (factor {factor:.2f}), with the same problem"
    return f"[{low}, {high}]: about right here (factor {factor:.2f}), the folds hardly interact"


def cost_line(result) -> str:
    """How many models were trained and what for, for print."""
    fits, extra = result.fold_fits, result.extra_fits
    if result.method == "new_fold":
        return f"{fits} for the folds and {extra} for a new fold, which can run together"
    if result.method == "new_seed" and extra:
        return (f"{fits} for the folds and {extra} for a fold once more with a new seed, which can "
                "run together")
    if extra:
        return f"{fits} for the folds and {extra} extra to measure what the usual bar leaves out"
    why = {"formula": " (this learner has a formula)", "streaming": " (read while they trained)",
           "repeats": " (the rounds show how far the models differ)",
           "new_seed": " (the runs show what the seeds change)"}
    return f"{fits} for the folds, none extra{why.get(result.method, '')}"


def plain(value):
    """A JSON type: Python numbers, ``None`` for infinite or missing ones."""
    if isinstance(value, bool | str) or value is None:
        return value
    if isinstance(value, int | np.integer):
        return int(value)
    return float(value) if isfinite(value) else None


def spell(low, high, *values, sign=False) -> list[str]:
    """Print values with two significant digits of the half-width: values first, then the ends."""
    half = (high - low) / 2
    digits = 3
    if isfinite(half) and half > 0:
        digits = int(np.clip(1 - floor(log10(half)), 0, 12))
    form = f"{{:{'+' if sign else ''}.{digits}f}}"
    return [form.format(v + 0.0) if isfinite(v) else str(v) for v in (*values, low, high)]


# ----------------------------------------------------------------------------------------- function
def cross_val_ci(
    model: Any,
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
) -> CrossValCI:
    """Cross-validated score, with an interval that accounts for the covariance between folds.

    A replacement for scikit-learn's ``cross_val_score``. The usual error bar treats the losses of
    different folds as independent. They are not, because every row that is scored in one fold is a
    training row of all other models. This function measures the missing covariance: from the K fold
    models alone if the learner has a deletion formula, otherwise by training two more models.

    Parameters
    ----------
    model : estimator, or function ``fit(X, y)``
        Any estimator that scikit-learn can clone, pipelines and searches included, or a function
        ``fit(X_train, y_train)`` that returns a fitted model or a function ``predict(X)``. For
        classes such a function gives labels, the probability of the second class or one column of
        probabilities per class.
        Unset ``random_state`` parameters are set to ``random_state``, because the extra fits must
        repeat the training of a fold model without a few rows, and not with new random numbers.
        With repeated cross-validation, and with ``extra_fits="seed"``, every fit gets another seed.
    X : {array-like, sparse matrix, dataframe} of shape (n_samples, n_features)
        Data: an array, a data frame, a sparse matrix or a list.
    y : array-like of shape (n_samples,)
        One target per row.
    cv : int, splitter, iterable or fold labels, default=5
        Number of folds, a scikit-learn splitter, a list of ``(train, test)`` pairs, or one fold
        label per row; ``None`` means five folds. With a number, rows are assigned at random and,
        for classifiers, in equal shares of every class, except with ``extra_fits=1``. Folds have
        one size: up to ``cv - 1`` rows that are left over train every model and are not scored.
        With repeated cross-validation, for
        example ``RepeatedKFold``, the score is the average over all rounds, and the interval comes
        from the differences between the rounds, without an extra fit, see :func:`cvtrace.swap_bar`.
        It is shortest with as many rounds as folds or more. Rounds with the same folds are runs
        with other seeds.
    scoring : str or callable, default=None
        ``None`` means accuracy for classifiers and R squared for regressors, as in scikit-learn. A
        name of a scikit-learn score, see :func:`cvtrace.supported_scores`. The same name without
        ``neg_`` gives the loss itself, for example ``"mean_squared_error"``. Or a function
        ``scorer(model, X, y)`` that returns one value per row; :func:`cvtrace.compare` takes the
        higher value as the better one, so return the negative of a cost there. Scores of a whole
        fold, such as ``"roc_auc"`` and ``"f1"``, are averaged over the folds. They always use
        extra fits. F1, precision and recall are those of the second class in sorted order; for
        another one pass ``y == "its name"``.
    groups : array-like of shape (n_samples,), default=None
        Group of every row, for example the patient. Groups stay in one fold and count as the
        independent observations.
    extra_fits : int, "auto" or "seed", default="auto"
        ``"auto"``
            No extra fit for ridge, least squares, kernel ridge, nearest neighbours and bootstrap
            forests, two for all others.
        ``2`` or ``4``
            One or two readings of two fits each. Four fits give a shorter and steadier interval.
        ``1``
            One extra fit that holds out a new fold. It is planned in advance, so that it can run at
            the same time as the K others, see ``n_jobs``. The interval errs on the long side, and
            is still often shorter than with ``2`` if a few rows change the learner erratically, as
            for boosted trees and networks. See :func:`cvtrace.swap_bar`. The folds and the new one
            are drawn without a look at the classes. If you pass folds that were drawn class by
            class, the variance need not be large enough on average, see
            :func:`cvtrace.planned_fold`; there is a warning if they look like it, and always for
            classes in groups. If a training set has no row of some class, there is an error.
        ``"seed"``
            One extra fit that trains the first fold once more with a new seed. For learners whose
            training is random, such as networks. What the seed changes stays within one model and
            is left out of the longest interval. Every fit gets a seed of its own; a training
            function has to draw new random numbers in every call. It can run at the same time as
            the K others.
        ``0``
            No extra fit for any learner. Without a formula the interval is the usual one times the
            largest factor that any learner treating its training rows alike can need, 1.64 for five
            folds.
    level : float, default=0.95
        Confidence level.
    random_state : int, default=0
        Seed for the folds, for the choice of the rows that extra fits leave out, and for unset
        seeds of the estimator.
    n_jobs : int, default=None
        Processes for the K fold fits. The extra fits run one after the other, except for
        ``extra_fits=1`` and ``"seed"``, where all ``cv + 1`` fits run at once.
    params : dict, default=None
        Arguments for the training, as in ``cross_val_score``, for example
        ``{"sample_weight": weights}``. Those with one entry per row are cut to the training rows.
        The score gives every row the same weight.

    Returns
    -------
    CrossValCI
        With ``score``, ``low``, ``high``, ``interval``, ``usual_interval``, ``widening``,
        ``extra_fits``, ``fold_scores``, ``warnings``, ``notes`` and ``to_dict()``.

    Notes
    -----
    The interval is about the average score of the K fold models on new rows from the same source,
    not about the score of the model that is finally trained on all rows. The two differ when the
    model still improves quickly with more data; ten folds halve the gap. Coverage is a large-sample
    statement for learners that no single row changes much. In small samples it can stay below the
    level, see the guide for measured values.

    One statement holds for every number of rows. It is about the variance and not about coverage:
    for a score that is a mean over rows, with ``extra_fits=1`` or with fewer rounds of repeated
    cross-validation than folds, the variance behind the interval is on average not below that of
    the error of the score, before it is cut at the largest value that any learner treating its
    training rows alike can need. The conditions are in the notes of :func:`cvtrace.swap_bar`.

    Examples
    --------
    >>> from sklearn.datasets import load_breast_cancer
    >>> from sklearn.tree import DecisionTreeClassifier
    >>> from cvtrace import cross_val_ci
    >>> X, y = load_breast_cancer(return_X_y=True)
    >>> result = cross_val_ci(DecisionTreeClassifier(max_depth=3), X, y)
    >>> result.low < result.score < result.high
    True
    >>> result.fold_fits, result.extra_fits
    (5, 2)
    """
    level, extra_fits = check_level(level), check_extra_fits(extra_fits)
    y, classifier = targets(model, y)
    seed = check_count("random_state", random_state, 0)
    metric = scoring_of(model, scoring, classifier, y)
    n = rows_of(X, y)
    learner = [Candidate(model, X, y, metric, seed, params)]
    by_class = classifier and extra_fits != 1
    splits = make_splits(cv, n, y, groups, by_class, np.random.default_rng(seed), X)
    engine, *repeats = [make_engine(learner, y, split, level, seed, n_jobs) for split in splits]
    if not repeats:
        bar = measure(engine, extra_fits, classifier)
        doubt = classifier and bar.method == "new_fold" and may_be_by_class(cv, splits[0], y)
        return _result(engine, bar, n, more=[BY_CLASS] if doubt else [])
    if extra_fits not in ("auto", 0):
        raise ValueError("repeated cross-validation needs no extra fits; leave extra_fits out")
    return _result(engine, engine.by_repeats(repeats), n, repeats)


def check_extra_fits(value):
    """``"auto"``, ``"seed"``, 0, 1 or an even number."""
    if isinstance(value, str) and value in ("auto", "seed"):
        return value
    if isinstance(value, str) or (isinstance(value, int | np.integer) and value > 1 and value % 2):
        raise ValueError(f"extra_fits must be 'auto', 'seed', 0, 1 or an even number, as fits come "
                         f"in pairs; got {value!r}")
    return check_count("extra_fits", value, 0)


def rows_of(X, y) -> int:
    """Number of rows of the data, which ``y`` must match."""
    from sklearn.utils.validation import _num_samples

    n = _num_samples(X)
    if len(y) != n:
        raise ValueError(f"X has {n} rows and y has {len(y)}")
    return n


def targets(model, y):
    """The target as a vector, and whether it holds class labels."""
    y = np.asarray(y)
    if y.ndim == 2 and y.shape[1] == 1:
        y = y[:, 0]
    if y.ndim != 1:
        raise ValueError("y must hold one target per row")
    if empty_entries(y).any():
        raise ValueError(f"y is missing in {empty_entries(y).sum()} of {len(y)} rows; leave these "
                         "rows out of X and y")
    if hasattr(model, "fit") and not hasattr(model, "get_params") and not isinstance(model, Model):
        raise TypeError(NO_CLONE.format(type(model).__name__))
    if isinstance(model, Model):
        return y, False
    if hasattr(model, "fit"):
        return y, _kind(model) == "classifier"
    from sklearn.utils.multiclass import type_of_target

    return y, type_of_target(y) in ("binary", "multiclass") and len(np.unique(y)) <= max(
        20, sqrt(len(y)))


def _kind(model) -> str | None:
    """Kind of an estimator, from the tags of scikit-learn or, where it has none, its attribute."""
    from sklearn.base import is_classifier, is_regressor

    if not hasattr(model, "__sklearn_tags__"):
        return getattr(model, "_estimator_type", None)
    return "classifier" if is_classifier(model) else "regressor" if is_regressor(model) else None


def scoring_of(model, scoring, classifier, y) -> Scoring:
    """What ``scoring`` means for this model; models of this package carry their own loss."""
    if not isinstance(model, Model):
        if scoring is None and hasattr(model, "fit") and _kind(model) not in (
                "classifier", "regressor"):
            raise ValueError(f"{type(model).__name__} is neither a classifier nor a regressor; "
                             "name the score with scoring=...")
        return resolve_scoring(scoring, classifier, y)
    if scoring is not None:
        raise ValueError("models of this package carry their own loss; leave scoring out")
    names = {"squared": "squared error", "zero_one": "error rate", "absolute": "absolute error",
             "log_loss": "log loss", "brier": "Brier score"}
    loss = getattr(getattr(model, "model", model), "loss", None)
    label = names.get(loss, "loss") if isinstance(loss, str) else "loss"
    bounds = model.loss_bounds
    return Scoring(label, label, "model", None, False, bounds, bounds or (-np.inf, np.inf))


def measure(engine: Engine, extra_fits, classifier: bool = False) -> Bar:
    """Choose the way of measuring the covariance between folds and run it."""
    if extra_fits in ("auto", 0):
        try:
            return engine.by_formula()
        except NoFormula:
            pass
    if extra_fits == "seed":
        return engine.by_seed()
    if extra_fits == 1:
        if classifier and not isinstance(engine, FoldScoreEngine):  # those have no such reading
            engine.need_all_classes()
        return engine.by_plan()
    engine.run_folds()
    if extra_fits == 0:
        return engine.worst_case()
    return engine.by_refits(2 if extra_fits == "auto" else extra_fits)


def _result(engine: Engine, bar: Bar, n: int, repeats=(), more=()) -> CrossValCI:
    metric = engine.candidates[0].metric
    ends = bar.low, bar.high, bar.estimate - bar.usual_half, bar.estimate + bar.usual_half
    found = common(engine, bar, metric, n, [to_user(metric, v) for v in ends])
    if repeats:
        rounds = [engine, *repeats]
        total, times = np.zeros(n), np.zeros(n)
        for one in rounds:
            total[one.scored] += one.values
            times[one.scored] += 1
        found |= dict(more_rounds=bar.more_rounds,
                      values=np.where(times > 0, total / np.maximum(times, 1), np.nan),
                      folds=np.stack([one.row_fold for one in rounds]),
                      fold_fits=len(rounds) * engine.split.K)
    return CrossValCI(
        score=metric.report(bar.estimate), warnings=(*doubts(engine, bar), *more),
        notes=tuple(remarks(engine, bar)),
        fold_scores=np.concatenate([one.fold_scores() for one in (engine, *repeats)]), **found)


def common(engine: Engine, bar: Bar, metric: Scoring, n: int, ends) -> dict:
    """Fields shared by both kinds of results; ``ends`` holds the two intervals."""
    split = engine.split
    values = np.full(n, np.nan)
    values[engine.scored] = bar.values
    return dict(
        metric=metric.name, label=metric.label, low=ends[0], high=ends[1], usual_low=ends[2],
        usual_high=ends[3], level=engine.level,
        widening=bar.half / bar.usual_half if bar.usual_half > 0 else float("inf"),
        extra_fits=bar.extra_fits, fold_fits=split.K * len(engine.candidates), method=bar.method,
        n_rows=n, n_scored=len(engine.scored),
        n_groups=None if split.unit is None else split.n_units,
        greater_is_better=metric.greater_is_better, ratio=bar.ratio, noise_sd=bar.noise_sd,
        df=bar.df,
        longest=is_longest(engine, bar),
        values=values, folds=engine.row_fold.copy(),
    )


def is_longest(engine: Engine, bar: Bar) -> bool:
    """Whether the interval was not shortened by any information about the learner."""
    if bar.method in ("new_fold", "new_seed", "repeats"):
        return bar.se > 0.999 * bar.se_cap
    return bar.method == "worst_case" or (
        bar.method == "two_fits" and bar.half > 0.999 * sqrt(engine.limit) * bar.usual_half)


def to_user(metric: Scoring, value: float) -> float:
    """An end of the interval on the scale of the user, cut at the values the score can take."""
    return metric.report(float(np.clip(value, *metric.limits)))


# ------------------------------------------------------------------------------ warnings and notes
def doubts(engine: Engine, bar: Bar) -> list[str]:
    """Reasons not to rely on the interval."""
    split, out = engine.split, copied(engine)
    what = "rows" if split.unit is None else "groups"
    whole_fold = isinstance(engine, FoldScoreEngine)
    if bar.within == 0 and bar.method != "certificate" and not whole_fold:
        out.append("all rows of a fold have the same score and its range is not known: no interval "
                   "can be given")
    out += (engine.odd_ranking() + engine.few_rows()) if whole_fold else few_events(engine, bar)
    if not whole_fold and bar.method != "certificate":
        out += outlier(engine, what[:-1])
    if split.n_units < 50:
        out.append(f"only {split.n_units} {what} are scored; take the interval as a rough guide")
    return out


def copied(engine: Engine) -> list[str]:
    """Rows with a copy in another fold."""
    learner = engine.candidates[0]
    count = copies_between_folds(learner.X, learner.y, engine.row_fold)
    return [f"{count} of {len(engine.scored)} rows have an exact copy in another fold. If these "
            "are the same case, the score is too good: use groups="] if count else []


def remarks(engine: Engine, bar: Bar) -> list[str]:
    """What a reader should know about the score and the length of the interval."""
    split, out = engine.split, []
    what = "rows" if split.unit is None else "groups"
    metric = engine.candidates[0].metric
    if "positive class" in metric.label:
        other = metric.classes[0].item() if isinstance(metric.classes[0], np.generic) else (
            metric.classes[0])
        out.append(f"the second class in sorted order is the positive one; for {other!r} pass "
                   f"y == {other!r} as the target")
    if bar.method == "worst_case" and bar.within > 0:
        out.append(f"the usual bar times {sqrt(engine.limit):.2f}, the largest factor that can be "
                   "needed; extra_fits=2 would measure it")
    if bar.method == "certificate":
        out.append("almost every row has the same score, so this is a bound for small samples "
                   "instead of an estimate")
    if bar.method == "two_fits" and is_longest(engine, bar) and bar.noise_sd > 1:
        more = ("extra_fits=4 may help" if bar.noise_sd < 1.7 else
                "extra_fits=0 is as good" if isinstance(engine, FoldScoreEngine) else
                "a new fold, extra_fits=1, often does")
        out.append("a few rows change this learner too erratically to shorten the longest "
                   f"interval; {more}")
    if bar.method in ("repeats", "new_seed") and bar.within > 0:
        out.append(bar.why)
    if bar.method in ("new_fold", "repeats") and is_longest(engine, bar):
        what_read = "one new fold" if bar.method == "new_fold" else "repeating"
        out.append(f"this learner reacts so strongly to its training rows that {what_read} cannot "
                   "shorten the longest interval; extra_fits=2 with one round may")
    if bar.method == "new_seed" and is_longest(engine, bar) and "too few" not in bar.why:
        out.append("a new seed did not change the losses, so there was nothing to subtract; "
                   "extra_fits=1 or 2 may shorten the interval")
    if split.n_left_over:
        one = split.n_left_over == 1
        out.append(f"{split.n_left_over} {what[:-1] if one else what} beyond folds of equal size "
                   f"train{'s' if one else ''} every model and {'is' if one else 'are'} not scored"
                   + (", others in every round" if bar.method == "repeats" else ""))
    return out


def outlier(engine: Engine, what: str) -> list[str]:
    """One row or group that makes up much of the variance."""
    values, fold = engine.unit_values()
    square = np.concatenate([(values[fold == k] - values[fold == k].mean()) ** 2
                             for k in range(engine.split.K)])
    if len(np.unique(values)) <= 3 or square.max() <= 0.25 * square.sum():
        return []
    proba = engine.candidates[0].metric.needs == "proba"
    return [f"one {what} makes up {square.max() / square.sum():.0%} of the variance, which makes "
            f"the interval unreliable; {'the Brier score' if proba else 'the absolute error'} is "
            "safer"]


def few_events(engine: Engine, bar: Bar) -> list[str]:
    """Scores of 0 and 1 of which one kind is rare."""
    if len(engine.candidates) > 1:
        return []  # differences of two scores have exact limits of their own
    levels, count = np.unique(engine.values, return_counts=True)
    metric = engine.candidates[0].metric
    if bar.method == "certificate" or len(levels) != 2 or count.min() >= 10:
        return []
    good = (levels[np.argmin(count)] == levels[1]) == metric.greater_is_better
    kind = ("right" if good else "wrong") if metric.name == "accuracy" else "different"
    return [f"only {count.min()} rows are {kind}, too few for a reliable interval of this kind"]
