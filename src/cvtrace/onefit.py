"""Two learners compared by one round of cross-validation and one more model for each of them.

With ``d_i`` the loss of row ``i`` under learner A minus that under B, both trained without its
fold, the interval is

    mean(d) +- critical * sqrt((D + K G) / N).

``D`` is the mean of the ``K`` sample variances of ``d`` within the folds.  For ``G`` each learner
is trained once more, without a new fold that was fixed in advance and takes equally many rows from
every old one.  On the rows that an old and the new fold share, neither model was trained on the
row; ``G`` is the mean over the ``K`` old folds of half the sample variance of the change of ``d``.
If ``K**2`` does not divide ``N``, these cells differ in size and are weighted by it, see the notes
of :func:`onefit_bar`.

This is the upper bound of :func:`cvtrace.swap_bar` with another critical value and with nothing cut
off: ``compare(..., extra_fits=1)`` does not let the variance exceed ``1 + mu_bound(K, b)`` times
``D``, which this interval does not do.

:func:`onefit_bar` trains the learners.  :func:`onefit_from_losses` takes the losses of models that
were trained elsewhere.  Both return a :class:`OneFitResult`, a dictionary that says which learner
the interval favours.
"""

from __future__ import annotations

import warnings
from math import sqrt
from typing import Any

import numpy as np

from ._checks import check_bool, check_count, check_finite, check_folds, check_scalar
from ._ci import rows_of, scoring_of, spell, targets
from ._engine import Candidate, Engine
from ._fold_scores import FoldScoring
from ._scoring import ROW_SCORES
from ._splits import make_split
from .models.base import Model
from .swap import _Pairs, _read, planned_fold

__all__ = ["ONEFIT_CRITICAL", "OneFitResult", "onefit_bar", "onefit_from_losses"]

#: Critical value, meant for 95% whatever the distance between the two learners, a tie included.
#: If they differ in one direction only, both are trained on the loss that scores them, and the
#: drift points the same way, it is certified with the help of a computer for every number of folds:
#: it misses at most 4.961% in the limit of many rows.  For first-order learners in general 2.05 is
#: a conjecture with numerical support.  The value proved for all first-order learners is 3.39.
ONEFIT_CRITICAL = 2.05


class OneFitResult(dict):
    """Result of :func:`onefit_bar` and :func:`onefit_from_losses`. Print it for one line in words.

    It is a dictionary, and its entries can be read as attributes too: ``bar.low`` is
    ``bar["low"]``.  The attributes below are derived from the entries.

    Attributes
    ----------
    better
        ``"A"`` or ``"B"`` if the whole interval lies on the side of this learner, otherwise
        ``None``: the interval contains zero, an end at zero included, or has width zero.  For a
        scoring function of your own the higher value counts as better, as in scikit-learn.
    decision
        The same, with ``"undecided"`` in place of ``None``.
    greater_is_better
        Whether ``estimate`` is a difference of scores, so that it is above zero if A is ahead.  It
        is false for losses.

    Examples
    --------
    >>> from cvtrace.onefit import OneFitResult
    >>> bar = OneFitResult(estimate=0.058, low=0.020, high=0.096, half=0.038, critical=2.05)
    >>> print(bar)
    +0.058, 95% interval [+0.020, +0.096]: A is ahead
    >>> bar.decision, bar.low == bar["low"]
    ('A', True)
    """

    # Not a __dict__: an entry that is assigned as an attribute would differ from the entry.
    __slots__ = ("greater_is_better", "_word")

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.greater_is_better, self._word = True, "ahead"

    def __getattr__(self, name):  # only called for names that are no attributes
        if name in self:
            return self[name]
        raise AttributeError(f"{type(self).__name__!r} object has no attribute {name!r}")

    def __dir__(self):
        return [*super().__dir__(), *self]

    @property
    def better(self) -> str | None:
        if self["low"] <= 0 <= self["high"] or not self["half"] > 0:
            return None
        return "A" if (self["low"] > 0) == self.greater_is_better else "B"

    @property
    def decision(self) -> str:
        return self.better or "undecided"

    def __str__(self) -> str:
        gap, low, high = spell(self["low"], self["high"], self["estimate"], sign=True)
        if not self["half"] > 0:
            return f"{gap}, interval of width zero, which means nothing: undecided"
        critical = self["critical"]
        name = ("95% interval" if critical == ONEFIT_CRITICAL else
                f"interval with critical value {critical:g}")
        verdict = f"{self.better} is {self._word}" if self.better else self.decision
        return f"{gap}, {name} [{low}, {high}]: {verdict}"


def onefit_bar(
    model_a: Any,
    model_b: Any,
    X: Any,
    y: Any,
    cv: int = 5,
    scoring: Any = None,
    critical: float = ONEFIT_CRITICAL,
    random_state: int = 0,
    n_jobs: int | None = None,
    shuffle_train_rows: bool = True,
    method: str = "bound",
) -> OneFitResult:
    """Difference of the scores of two learners, with the interval from one more fit of each.

    "One more fit" is one for each learner, so two for the comparison.

    Parameters
    ----------
    model_a, model_b : estimator, or function ``fit(X, y)``
        Learners as in :func:`cvtrace.compare`.  A ``random_state`` left open gets the same value in
        all ``K + 1`` fits.  A function must see to that itself, or draw every seed from the same
        distribution without a look at the data or the folds; the variance is then right on average
        over all seeds together, not for given ones.
    X : {array-like, sparse matrix, dataframe} of shape (n_samples, n_features)
        Data, one row per observation.
    y : array-like of shape (n_samples,)
        One target per row: labels of classes, or numbers.
    cv : int, default=5
        Number of folds ``K``.  They have one size: rows left over train all models and are not
        scored.  The folds and the new fold are not drawn class by class.  That would give every
        model the same share of every class, which hides from the reading how the score moves with
        these shares, and near a tie the interval for the risk on new rows would be too short, see
        the notes.  For folds of your own train the models and use :func:`onefit_from_losses`.
    scoring : str or callable, default=None
        A score that is a mean over rows.  Default: the accuracy for classes, the negative squared
        error for numbers.  For numbers :func:`cvtrace.compare` and scikit-learn's
        ``cross_val_score`` take R squared instead, which is not a mean over rows.
    critical : float, default=2.05
        Critical value.  The default 2.05 is meant for 95%, whatever the distance between the two
        learners.  If they differ in one direction only, both are trained on the loss that scores
        them, and the drift points the same way, it is certified with the help of a computer for
        every number of folds: it misses at most 4.961% in the limit of many rows.  For first-order
        learners in general 2.05 is a conjecture with numerical support.  The value that is proved
        for all first-order learners is 3.39.  With 1.96 there is no guarantee near a tie: in the
        one-direction case it misses 5.6% for five folds in the limit.  There is no ``level``: the
        value was found for 95% only.
    random_state : int, default=0
        Seed for the folds, the new fold, the order of the training rows and the learners.
    n_jobs : int, default=None
        Number of fits that run at the same time, of the ``2 (K + 1)`` in all.  ``None`` means one
        after the other, ``-1`` all processors.
    shuffle_train_rows : bool, default=True
        Hand the training rows to every fit in a new random order, drawn without a look at the data
        and the same for both learners.  Learners that go through the rows in turn, such as networks
        trained on batches, need this: the variance can be too small on average without it.  Turn it
        off only if the order of the rows does not matter to the learner, or if it shuffles them
        itself, anew in every fit.
    method : {"bound", "envelope"}, default="bound"
        ``"bound"``: the variance is ``(D + K G) / N``.  ``"envelope"``: it is ``D (1 +
        swap_envelope(1 - G / D, K, b)) / N`` with the ``b`` rows of a fold, see
        :func:`cvtrace.swap.swap_envelope`.  This takes a number of rows that is a multiple of
        ``K**2``, twice that or more.  It is the method ``"curve"`` of :func:`cvtrace.swap_bar`, see
        there for its limits.  What is said here about the critical value and in the notes is about
        ``"bound"``.

    Returns
    -------
    OneFitResult
        A dictionary.  Printed, it is the difference, the interval and the verdict in one line.
        ``bar.decision`` is ``"A"``, ``"B"`` or ``"undecided"``, and ``bar.better`` has ``None`` for
        the last.  The keys, which are attributes as well: ``estimate``, A minus B; ``low``,
        ``high`` and ``half``, half the length; ``within``, which is ``D``; ``reading``, which is
        ``K G``; ``critical``; ``extra_fits``, over both learners; and ``balanced``, whether the new
        fold shares equally many rows with every old one and no row was left out, which takes a
        number of rows that is a multiple of ``K**2``, twice that or more.  Otherwise the reading
        weights the cells by their sizes, which is not too small on average either.

    See Also
    --------
    onefit_from_losses : The same interval from losses, if your own code trains the models.
    cvtrace.compare : The same difference, without an extra fit for learners with a formula.  With
        ``extra_fits=1`` it also trains one more model of each, but its interval is another one: the
        variance is capped, and the critical value is that of ``level``, 1.96 for 95%.
    cvtrace.swap_bar : Repeated cross-validation, for one learner or the difference of two.

    Notes
    -----
    The interval is about the risks of the ``K`` pairs of fold models on new rows, averaged.

    What is proved for any number of rows is that ``D`` plus the reading is on average not below
    ``N`` times the variance of the error of ``estimate``.  It takes the following.

    - *Fixed in advance.*  The old folds, the new fold and the weight of every cell, the rows that
      an old and the new fold share, do not depend on the data.  Here they follow from
      ``random_state`` and the number of rows.
    - *Folds of one size, cells of any size.*  ``K**2`` need not divide the number of rows.  A cell
      of ``a`` rows, two or more, in folds of ``b`` rows has the weight ``(N - b) a / sum(a (b -
      a))``, with the sum over these cells.  This is 1 if all cells are equal, and the reading is
      then ``K G``.
    - *Seeds and shuffles.*  Given the folds, every fit draws them from the same distribution.  They
      may differ between the fits, but the average is over the data and all of them together.
      Nothing is promised for given seeds that differ, nor for a given shuffle of a learner that
      goes by the order of the rows.
    - *Not class by class.*  With folds by class the statement holds if every class is spread
      exactly evenly over all cells, all fits share the seed, and the risk is averaged with the
      shares of the classes in the sample.  Rounding to the next row has a counterexample.  For the
      shares in the population the critical value 2.05 is too small near a tie: it covered 94.1% for
      two ridge regressions with two classes, and in the limit it misses 12.2% with three classes
      and 37.9% with five in examples that are exactly tied.

    This holds for every learner that does not care about the order of its training rows.  It is
    about the variance, not about how often the interval contains the truth.

    That the interval misses at most 5% in the limit of many rows is proved under more conditions.

    - *A stable learner.*  One training row more or less changes the losses little, and the error of
      ``estimate`` is close to normal.
    - *A difference that keeps varying.*  The variance of ``d`` does not go to zero as the rows
      become more.  Two learners that become equal are not covered, and that is what the critical
      value 2.05 is for, as far as described there.
    - *One seed for all fits*, old and new.  A ``random_state`` left open gives that.  With other
      seeds in the new fits than in the old ones the interval can miss too often for given seeds:
      6.6% with 1.96 and 5.4% with 2.05 in an example with two folds.  For a learner that goes by
      the order of the rows the shuffles of ``shuffle_train_rows`` are such a difference between the
      fits, and only the statement on average is left.
    - *Equal cells*, that is ``balanced``.

    Two kinds of learners are known to be missed too often with 2.05.

    - *A hard choice between candidates that are tied*, such as the best of several settings on the
      training rows.  A learner built for this was missed in up to 6.4%, 9.3% and 14.1% of the cases
      with 3, 5 and 10 folds and 2,000 rows, and in 4.6% with two folds.  With candidates three
      standard errors apart it was not missed too often.
    - *The Lasso in a corner*: a very weak penalty and coefficients that are all zero.  With three
      features two such penalties are missed in more than 5.3% of the cases with five folds and 6.9%
      with ten, in the limit of many rows.

    Examples
    --------
    >>> from sklearn.datasets import load_diabetes
    >>> from sklearn.linear_model import Ridge
    >>> from cvtrace.onefit import onefit_bar
    >>> X, y = load_diabetes(return_X_y=True)
    >>> bar = onefit_bar(Ridge(0.1), Ridge(0.2), X[:400], y[:400])
    >>> bar["low"] < bar["estimate"] < bar["high"], bar["extra_fits"], bar["balanced"]
    (True, 2, True)
    >>> bar.decision  # print(bar) shows the numbers as well
    'undecided'
    """
    critical = _check_critical(critical)
    if hasattr(cv, "split") or hasattr(cv, "__iter__"):  # a splitter, or folds
        raise ValueError(f"cv must be an integer, got {type(cv).__name__}: onefit_bar draws its "
                         "folds itself, of one size and without a look at the classes. For folds "
                         "of your own train the models and use onefit_from_losses")
    K, seed = check_count("cv", cv, 2), check_count("random_state", random_state, 0)
    y, classifier = targets(model_a, y)
    if scoring is None and not classifier and not isinstance(model_a, Model):
        scoring = "neg_mean_squared_error"
    metrics = [scoring_of(model, scoring, classifier, y) for model in (model_a, model_b)]
    if metrics[0].label != metrics[1].label:
        raise ValueError(f"A is scored by {metrics[0].label} and B by {metrics[1].label}")
    if any(isinstance(m, FoldScoring) or m.root or m.pool for m in metrics):
        raise ValueError(f"{metrics[0].label} is not a mean over rows, so onefit_bar cannot take "
                         "it. Name another score with scoring=, such as 'accuracy', 'neg_log_loss' "
                         "or 'neg_mean_squared_error', or use compare")
    _check_method(method)
    split = make_split(K, rows_of(X, y), y, None, False, np.random.default_rng(seed), X)
    # with fewer than 2 K rows in a fold the new one takes rows from some of the old ones only
    balanced = split.n_left_over == 0 and split.b % K == 0 and split.b >= 2 * K
    if method == "envelope" and not balanced:
        raise ValueError(f"method='envelope' needs a number of rows that is a multiple of cv**2 = "
                         f"{K * K}, twice that or more, but there are {len(y)}: leave rows out, "
                         "change cv or use method='bound'")
    candidates = [Candidate(model, X, y, metric, seed)
                  for model, metric in zip((model_a, model_b), metrics, strict=True)]
    shuffle = check_bool("shuffle_train_rows", shuffle_train_rows)
    engine = (_ShuffledEngine if shuffle else Engine)(candidates, y, split, 0.95, seed, n_jobs)
    held_out = np.zeros(len(y), dtype=bool)
    held_out[engine.scored[planned_fold(engine.row_fold[engine.scored], seed=seed)]] = True
    train = np.flatnonzero(~held_out)
    extra = engine.run_folds((_order(seed, K, train) if shuffle else train,
                              np.flatnonzero(held_out)))
    again = np.zeros(len(y))
    again[held_out] = extra
    new = np.where(held_out, 0, -1)[engine.scored]
    bar = OneFitResult(
        _interval(engine.values, engine.row_fold[engine.scored], again[engine.scored], new,
                  critical, method),
        extra_fits=len(candidates), balanced=balanced)
    bar.greater_is_better = metrics[0].greater_is_better
    if bar.greater_is_better and metrics[0].name not in ROW_SCORES:
        bar._word = "higher"  # nothing says whether a function of the user is a score or a cost
    return bar


def onefit_from_losses(
    losses_a: Any,
    losses_b: Any,
    fold: Any,
    new_losses_a: Any,
    new_losses_b: Any,
    new_rows: Any,
    critical: float = ONEFIT_CRITICAL,
    method: str = "bound",
) -> OneFitResult:
    """The interval of :func:`onefit_bar` from losses you have, and which learner it favours.

    Nothing is trained.  Both learners need the same folds and the same new fold.

    Parameters
    ----------
    losses_a, losses_b : array-like of shape (n_samples,)
        Loss of every row under learner A and under learner B, each time from the model that was
        trained without the fold of the row.  Lower is better; for a score, such as the accuracy,
        pass its negative.
    fold : array-like of shape (n_samples,), dtype=integral
        Fold of every row: ``0 .. K-1``, folds of one size, and ``-1`` for rows that train every
        model.  The losses of these rows are not used.
    new_losses_a, new_losses_b : array-like of shape (n_new_rows,)
        Loss of the rows ``new_rows``, in the same order, under the one more model of each learner,
        which was trained on all other rows.
    new_rows : array-like of shape (n_new_rows,), dtype=integral
        Numbers of the rows of the new fold, as many as a fold has, from two old folds or more.  Fix
        them before any loss is seen: ``planned_fold(fold)``, or, with rows that train every model,
        ``scored[planned_fold(fold[scored])]`` for ``scored = np.flatnonzero(fold >= 0)``.
    critical : float, default=2.05
        Critical value, as in :func:`onefit_bar`.
    method : {"bound", "envelope"}, default="bound"
        Formula of the variance, as in :func:`onefit_bar`.

    Returns
    -------
    OneFitResult
        As :func:`onefit_bar`, and ``better`` is also a key: ``"A"`` if the interval lies below
        zero, ``"B"`` if it lies above, and ``None`` if it contains zero or has width zero.  Here
        ``estimate`` is the mean loss of A minus that of B, so its sign is the opposite of that of
        :func:`onefit_bar`, which takes the difference of two scores.  ``better`` and ``decision``
        name the same learner in both.  ``balanced`` says whether the new fold has equally many
        rows, two or more, from every old one and no row trains every model.

    See Also
    --------
    onefit_bar : Trains the models as well.
    cvtrace.planned_fold : The rows of the new fold.

    Notes
    -----
    The conditions are those in the notes of :func:`onefit_bar`.  The function sees the losses only.
    It cannot tell whether the folds were fixed in advance, whether all fits followed one rule, or
    whether the training rows came in a random order to a learner that goes by it.

    A cell of a single row counts with half the square of the change of its loss.  The new folds of
    :func:`cvtrace.planned_fold` have no such cell.

    Examples
    --------
    >>> import numpy as np
    >>> from sklearn.datasets import load_diabetes
    >>> from sklearn.linear_model import Ridge
    >>> from cvtrace import onefit_from_losses, planned_fold
    >>> X, y = load_diabetes(return_X_y=True)
    >>> X, y = X[:400], y[:400]
    >>> fold = np.random.default_rng(0).permutation(400) % 5
    >>> rows = planned_fold(fold)  # before any model is trained
    >>> def losses(model, test):
    ...     fitted = model.fit(np.delete(X, test, axis=0), np.delete(y, test))
    ...     return (y[test] - fitted.predict(X[test])) ** 2
    >>> old, new = np.zeros((2, 400)), []
    >>> for i, model in enumerate((Ridge(0.1), Ridge(10.0))):
    ...     for k in range(5):
    ...         old[i, fold == k] = losses(model, np.flatnonzero(fold == k))
    ...     new.append(losses(model, rows))
    >>> bar = onefit_from_losses(*old, fold, *new, rows)
    >>> bar["high"] < 0, bar["better"], bar["balanced"]
    (True, 'A', True)
    >>> print(bar)
    -1961, 95% interval [-2438, -1485]: A is ahead
    """
    critical = _check_critical(critical)
    _check_method(method)
    fold = np.asarray(fold)
    if fold.ndim != 1 or not np.issubdtype(fold.dtype, np.integer) or (fold < -1).any():
        raise ValueError("fold must hold one integer label per row, 0 .. K-1, or -1 for a row that "
                         "trains every model")
    n, scored = len(fold), fold >= 0
    label, K, b = check_folds(fold[scored])
    rows = np.asarray(new_rows)
    if rows.ndim != 1 or not np.issubdtype(rows.dtype, np.integer):
        raise ValueError("new_rows must hold the numbers of the rows of the new fold")
    if len(rows) != b or len(np.unique(rows)) != b or rows.min() < 0 or rows.max() >= n:
        raise ValueError(f"new_rows must hold {b} different rows between 0 and {n - 1}, as many as "
                         "a fold has")
    if not scored[rows].all():
        raise ValueError("new_rows has a row that trains every model (fold -1)")
    cells = np.bincount(fold[rows].astype(np.int64), minlength=K)
    if cells.max() == b:
        raise ValueError(f"new_rows is fold {cells.argmax()} once more; take rows from two old "
                         "folds or more, see planned_fold")
    balanced = bool(scored.all() and cells.min() == cells.max() >= 2)
    if method == "envelope" and not balanced:
        raise ValueError("method='envelope' needs a new fold with equally many rows, two or more, "
                         "from every old one, and no row that trains every model; otherwise use "
                         "method='bound'")
    old = _losses("losses_a", losses_a, n, scored) - _losses("losses_b", losses_b, n, scored)
    again, new = np.zeros(n), np.full(n, -1)
    again[rows] = (_losses("new_losses_a", new_losses_a, b)
                   - _losses("new_losses_b", new_losses_b, b))
    new[rows] = 0
    bar = OneFitResult(_interval(old[scored], label, again[scored], new[scored], critical, method),
                       extra_fits=2, balanced=balanced)
    bar.greater_is_better = False
    bar["better"] = bar.better
    return bar


def _check_critical(critical) -> float:
    critical = check_scalar("critical", critical)
    if critical <= 0:
        raise ValueError("critical must be positive")
    return critical


def _check_method(method) -> None:
    if method not in ("bound", "envelope"):
        raise ValueError(f"method must be 'bound' or 'envelope', not {method!r}")


def _losses(name, values, size, used=slice(None)) -> np.ndarray:
    """One loss per row; those that are not used may be anything and count as zero."""
    values = np.asarray(values, dtype=float)
    if values.shape != (size,):
        raise ValueError(f"{name} must hold one loss per row, shape ({size},), not {values.shape}")
    out = np.zeros(size)
    out[used] = check_finite(name, values[used])
    return out


def _order(seed, fit, rows) -> np.ndarray:
    """The rows in the order in which fit number ``fit`` gets them.

    Every fit has a stream of random numbers of its own, apart from the one of the folds.
    """
    stream = np.random.SeedSequence(seed, spawn_key=(1, fit))
    return np.random.default_rng(stream).permutation(rows)


class _ShuffledEngine(Engine):
    """An engine whose fold models get their training rows in a random order."""

    def _parts(self, k):
        train, test = super()._parts(k)
        return _order(self.seed, k, train), test


def _interval(losses, fold, new_losses, new_fold, critical, method="bound") -> dict[str, float]:
    """The interval from the losses; ``new_fold`` is ``0`` for the rows of the new fold, else -1."""
    pairs = _Pairs(_read(np.stack([losses, new_losses]), np.stack([fold, new_fold])))
    n, estimate = pairs.runs.usual_rows, pairs.runs.estimate
    reading = float(pairs.weight @ pairs.change) * n
    variance = pairs.within + reading
    if method == "envelope":
        variance = min(pairs.within * (1 + pairs.envelope()), variance)
    half = critical * sqrt(variance / n)
    if not half > 0:
        still = "" if method == "envelope" and reading > 0 else " and did not change"
        warnings.warn(f"the losses are equal within every fold{still}, so the interval "
                      "has width zero and means nothing", RuntimeWarning, stacklevel=3)
    return {"estimate": estimate, "low": estimate - half, "high": estimate + half, "half": half,
            "within": pairs.within, "reading": reading, "critical": critical}
