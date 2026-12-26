"""Error bar for repeated cross-validation, or for any set of models that share training rows.

Two models that were trained on different rows and tested on the same ones show how strongly the
learner reacts to its training rows.  Nothing has to be trained for it if the cross-validation was
repeated.  For the losses ``e`` of one row under all models, write

    D   variance of the losses within the test rows of one model,
    G   half the variance of ``e - e'`` over the rows that two models were both tested on.

The variance of the score is a sum over pairs of models.  A row that both test counts with
``D - G``.  What remains is the covariance of two rows that train each other's models.  No single
run of cross-validation shows it.  There are two ways to it, and the splits decide which one is
used, never the losses.

Read it.  Two rows that are held out together no longer train each other's models.  If the splits
bring many pairs of rows together and apart again, the difference is the covariance: see
:func:`_mutual_rounds` for repeated folds and :func:`_mutual_splits` for random splits.

Bound it.  The correlation of the losses of two models on a new row is a convex function of the
number of training rows that they share.  So two models that differ in ``g`` rows have, for every
row of each that trains the other, a covariance of at most ``G / g`` on average.  With one round of
``K`` folds of ``b`` rows and a new fold this gives ``(D + S) / n`` for the variance, where ``S`` is
``L / (b - |P|)`` times half the variance over the rows ``P`` that two folds share and ``L`` is the
number of training rows.

If the cross-validation was run once, one more model is enough for the bound: hold out a new fold,
drawn at random across the old ones, see :func:`planned_fold`.  It can be trained at any time, also
together with the others.

Seeds.  Runs with the same folds differ by their seeds only.  Their losses are averaged first.  If
every fit had a seed of its own, what the seed does to a loss stays within one model and cannot link
two folds.  Two fits of one fold with different seeds show its variance, and :func:`swap_bar` takes
it out of every term that bounds a covariance.
"""

from __future__ import annotations

import warnings
from dataclasses import dataclass
from functools import cached_property
from itertools import combinations
from math import ceil, inf, nan, sqrt

import numpy as np
from scipy.linalg import orth
from scipy.sparse import csr_array
from scipy.stats import norm
from scipy.stats import t as student

from ._checks import check_count, check_folds, check_level, check_squares, is_boolean
from ._splits import empty_entries
from .bridge import ZeroBridge
from .size import size_envelope

__all__ = ["planned_fold", "swap_bar", "swap_envelope"]

#: rows that must be trained again before the noise of the seeds is taken out, see ``_Seeds.known``
SEED_ROWS = 8


def planned_fold(fold, labels=None, seed: int = 0) -> np.ndarray:
    """Rows that one more model holds out, so that :func:`swap_bar` can compare it with the others.

    Parameters
    ----------
    fold : array-like of shape (n_samples,), dtype=integral
        Fold of every row: labels ``0 .. K-1``, folds of equal size, four rows or more.  Folds of
        different sizes are an error, because the guarantee is for folds of one size: leave the
        spare rows out of this vector and let them train every model.
    labels : array-like of shape (n_samples,), default=None
        Class of every row, if the new fold should have the same share of every class as the others.
        Leave it out for the guarantee on new rows, see the notes.
    seed : int, default=0
        Seed for the choice.  Fix it, like the folds, before any loss is seen.

    Returns
    -------
    rows : ndarray of int
        As many rows as a fold has, about equally many from every fold.  Train the model on all
        others.

    Notes
    -----
    The old folds, the new one and the weights of the cells, the rows that an old and the new fold
    share, must be fixed without a look at the data.  Here the new fold follows from ``fold`` and
    ``seed`` and is spread evenly over the old folds, not class by class unless you pass ``labels``.
    The weights follow from the sizes of the cells alone.  The square of the number of folds ``K``
    need not divide the number of rows: the folds keep one size, the cells differ by a row, and
    :func:`swap_bar` weights them by their sizes.
    With fewer than ``2 K`` rows in a fold some old folds give no row, and the weights of the others
    make up for it.

    Train the new model by the same rule as the others and, best, with the same seed.  That the
    interval covers often enough with many rows is proved for one seed in all fits.  If the new
    model has another seed than the old ones, the variance is still large enough on average over the
    seeds, but for given seeds the interval can cover too rarely.

    With ``labels`` the choice looks at the classes.  The variance is then right on average only if
    every cell has exactly its share of every class, all fits have one seed, and the risk is
    averaged with the shares of the classes in the sample.  Classes that are exactly even
    in all cells are the only case with this guarantee.  In general the numbers are rounded to whole
    rows, and the variance then tends to be too small: with six rows of each of two classes in two
    folds it can be 2.5 or 2.83 on average instead of 3.  For the risk on new rows the interval can
    be too short near a tie, see :func:`cvtrace.onefit.onefit_bar`.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import planned_fold
    >>> fold = np.arange(100) % 5
    >>> rows = planned_fold(fold)
    >>> len(rows), np.bincount(fold[rows]).tolist()
    (20, [4, 4, 4, 4, 4])
    """
    fold, K, b = check_folds(fold)
    if b < 4:
        raise ValueError(f"a new fold across the others needs folds of four rows or more, not {b}")
    if labels is not None:
        labels = np.asarray(labels)
        labels = labels[:, 0] if labels.ndim == 2 and labels.shape[1] == 1 else labels
        if labels.shape != fold.shape or empty_entries(labels).any():
            raise ValueError(f"labels must hold one class for every entry of fold, {len(fold)} of "
                             "them, without a gap")
    rng = np.random.default_rng(seed)
    source = rng.permutation(K)[: b // 2]  # two rows or more from each, to have a variance
    size = b // len(source) + (np.arange(len(source)) < b % len(source))
    rows = []
    for k, many in zip(source, size, strict=True):
        own = rng.permutation(np.flatnonzero(fold == k))
        if labels is not None:  # evenly spaced in the order of the classes
            own = own[np.argsort(labels[own], kind="stable")]
        rows.append(own[((np.arange(many) + rng.random()) * b / many).astype(int)])
    return np.sort(np.concatenate(rows))


def swap_envelope(alike, K: int, b: int):
    r"""Upper concave envelope of the points ``(u_r, a_r)``, level on the left of its top.

    The points belong to ``K`` folds of ``b`` rows and a new fold that takes ``b / K`` rows from
    every one of them.  With ``L = (K - 1) b``, ``m = (K - 2) b`` and falling factorials
    :math:`(y)_r` they are :math:`u_0 = 1`, :math:`a_0 = 0` and

    .. math:: u_r = \frac{(m + b/K)_r}{(L)_r}, \qquad a_r = r\,\frac{(m)_{r-1}}{(L-1)_{r-1}}
              \qquad (r = 1, \dots, L) .

    The value at ``alike`` is the largest :math:`\sum_r p_r a_r` over all weights
    :math:`p_r \ge 0` with the sum 1 and :math:`\sum_r p_r u_r \ge` ``alike``.

    Parameters
    ----------
    alike
        A number or an array.  Values below 0 count as 0 and values above 1 as 1.
        ``swap_bar(..., method="envelope")`` passes ``1 - G / D``.
    K, b
        Number of folds and number of rows in a fold.  ``b`` must be a multiple of ``K``.

    Returns
    -------
    value
        In the shape of ``alike``.  It is ``K (1 - alike)`` from ``alike = 1 - 1 / K`` to 1, and
        ``mu_bound(K, b)`` at 0.

    Examples
    --------
    >>> from cvtrace.swap import swap_envelope
    >>> [round(float(swap_envelope(u, K=5, b=400)), 2) for u in (1, 0.9, 0.5, 0)]
    [0.0, 0.5, 1.69, 1.69]
    """
    K, b = check_count("K", K, 2), check_count("b", b, 2)
    if b % K:
        raise ValueError(f"b must be a multiple of K, since the new fold takes b / K rows from "
                         f"every fold; got b = {b} and K = {K}")
    # The new model and that of an old fold differ in h = b - b / K training rows, so that L / h is
    # K.  The points of size_envelope are then those above with K (1 - u_r) in place of u_r.
    return size_envelope(K * (1 - np.clip(alike, 0, 1)), K, b, b - b // K)


def swap_bar(
    losses,
    folds,
    level: float = 0.95,
    limit: float | None = None,
    loss_bounds: tuple[float, float] | None = None,
    method: str = "auto",
    own_seeds: bool = False,
) -> dict[str, float | int | str]:
    """Error bar from losses you already have: repeated cross-validation or random splits.

    Nothing is trained.  Pass the loss of every row in every round and the fold that held it out.

    Parameters
    ----------
    losses : array-like of shape (n_rounds, n_samples) or (n_models, n_samples)
        Loss of every row in every round of cross-validation, shape ``(rounds, n)``, or of every row
        under every model, shape ``(models, n)``.  For a comparison pass the differences of the
        losses of two learners on the same rows.
    folds : array-like of the same shape, dtype={integral, bool}
        The same shape.  Integers are folds, one row of the table per round: ``0 .. K-1`` or
        ``1 .. K``, and ``-1`` where a row was not held out and so was a training row.  All rounds
        with ``K`` folds count for the score.  A round with fewer folds, such as the single one of
        :func:`planned_fold`, helps with the length only.  With one round and a new fold the folds
        should all have one size: score no row (``-1``) that is left over.  The rows that an old and
        the new fold share may differ in number; they are weighted by it.  Folds of different sizes
        train the models on different numbers of rows.  The interval is still computed, but the
        theorem for one more fit does not cover it, and a ``RuntimeWarning`` says so.

        Rounds with the same folds are runs with other seeds, and their losses are averaged first.
        All rounds may have the same folds.  A single fold that was trained once more with a new
        seed is a round with this fold and ``-1`` elsewhere.

        Booleans are training sets, one row of the table per model: ``True`` where the model was
        trained on the row.  A row that it neither trained on nor scored has the loss ``nan``.  This
        covers every other way of splitting, for example ``ShuffleSplit``.  All models count for the
        score, by the number of rows they scored.
    level : float, default=0.95
        Confidence level.  The bound takes the normal critical value, 1.96 for 95%.  That is not
        enough for two learners that are almost tied, see the notes.
    limit : float, default=None
        Longest interval you would accept, as a variance in units of the usual one: the interval is
        at most ``sqrt(limit)`` times the usual one.  No limit by default.  The entry ``"limit"`` of
        the result is the largest value that any learner can need with these splits.
    loss_bounds : tuple of two floats, default=None
        Known range ``(lo, hi)`` of the loss, as for :func:`cvtrace.echo_bar`; booleans need none.
        It serves losses that are almost all equal, and only with folds.  With training sets do not
        rely on the interval if fewer than ten rows have a loss that differs from the others.
    method : {"auto", "bound", "read", "curve", "envelope"}, default="auto"
        ``"auto"``
            Read the covariance if there are as many rounds as folds or more, or many random splits,
            and bound it otherwise.  This looks at the splits only, never at the losses.
        ``"bound"``
            Always the upper bound: longer, and safe with two rounds or one new fold already.
        ``"read"``
            Always read it, also from fewer rounds, where the reading is noisy.
        ``"curve"``
            A shorter bound that assumes the learner with the largest covariance among all that fit
            the measured correlation.  Do not use it to compare two models that differ in one or two
            parameters: there it is too short.
        ``"envelope"``
            For one round of ``K`` folds of ``b`` rows and one new fold that takes ``b / K`` rows,
            two or more, from every one of them.  All other splits are an error.  The variance is
            ``D (1 + swap_envelope(1 - G / D, K, b)) / n``, see :func:`cvtrace.swap.swap_envelope`,
            and zero if ``D`` is zero.  ``"curve"`` gives the same number for these splits.
    own_seeds : bool, default=False
        Say ``True`` if no two fits had the same seed, neither two folds of one run nor the same
        fold in two runs.  What the seeds change is then left out of the upper bound, if some fits
        differ by the seed only.  With one seed for all folds of a run, as in ``for seed in ...: for
        fold in ...``, leave it: the interval would be too short, and the losses do not show it.
        Something that all fits share, such as one common start of a network, is no seed.  Keep it
        in the runs that you repeat.

    Returns
    -------
    dict
        ``estimate``, the mean loss; ``low``, ``high``, ``half`` (half the length) and
        ``conventional_half`` (without the covariance); ``method`` and ``why``, which of the
        methods was used and the reason in a sentence; ``safe_half``, half the length with the upper
        bound; ``ratio``, what the interval adds to ``D``, in units of ``D``, with its standard
        error ``noise_sd`` if it was read, not a number if it is a bound; ``df``, degrees of freedom
        of the interval; ``size_ratio``, the reading of ``S / D``; ``limit``, the largest variance
        that any learner can need with these splits, in units of ``D``; ``rounds``, how often a row
        was tested, for folds the number of complete rounds; ``seed_noise``, the variance of a loss
        over seeds that was left out of the bound, zero if none was; ``more_rounds``, a sentence
        that says how much shorter the interval would be after more rounds, empty if two rounds with
        different folds are missing; and ``branch`` as in :func:`cvtrace.echo_bar`.

    Notes
    -----
    The splits, and with them all weights, must be chosen without looking at the data, and all
    models trained in the same way, with one seed for all or a new one for each.  New seeds must
    have the same distribution in every fit once the splits are given.  The learner must not care
    about the order of its training rows, or shuffle them anew in every fit.  Then, for folds of one
    size, the square of ``half`` is on average not below ``z**2`` times the variance of the score,
    for any such learner and any number of rows.  The average is over the data and over all seeds
    and shuffles together: with a new seed for each fit nothing is promised for given seeds, and
    there are counterexamples.  One seed for all may be held fixed if the learner does not care
    about the order of the rows.

    All this is exact for the bound, and for the reading if all cells, the rows that two folds of
    different rounds share, have equal sizes; random folds miss it by a share of order ``1 / n``.
    For learners that no few rows change much, the coverage in large samples is at least nominal
    with the bound, and with the reading up to a term of order ``1 / rounds**2``.  With one round
    and a new fold this takes the same seed in all fits, and a loss, or a difference of losses,
    whose variance does not go to zero as the rows become more.  It does not cover two learners that
    become equal.  There the critical value 1.96 misses 5.6% for five folds in the limit; the value
    2.05 of :func:`cvtrace.onefit.onefit_bar`, here ``level=0.9596``, is certified for learners that
    differ in one direction.  Some learners are missed too often with 2.05 as well, see there.
    ``"curve"`` and ``"envelope"`` have no such guarantee on average, and neither has a ``limit``.

    Folds drawn class by class look at the classes.  With one more fit the average is then right
    only under the conditions in the notes of :func:`planned_fold`.

    If the losses are equal within every fold, ``D`` is zero, but the models of two rounds may still
    differ.  The bound without a ``limit`` then keeps what was measured, although ``ratio`` is not a
    number and ``conventional_half`` is zero.

    All of this holds with runs that repeat the folds with other seeds.  ``own_seeds=True`` must be
    true: if the folds of a run share a seed, or fold ``k`` has the same seed in every run, half of
    the variance and more can be missing.  Whatever all fits have in common, such as the starting
    weights, must be the same in the runs that repeat the folds.  ``more_rounds`` is a rough figure.

    Examples
    --------
    Ten rounds of five folds.  Fill the two tables as you go, or from files you kept.

    >>> import numpy as np
    >>> from sklearn.datasets import load_diabetes
    >>> from sklearn.linear_model import Ridge
    >>> from sklearn.model_selection import RepeatedKFold
    >>> from cvtrace import swap_bar
    >>> X, y = load_diabetes(return_X_y=True)
    >>> losses, folds = np.zeros((10, len(y))), np.zeros((10, len(y)), dtype=int)
    >>> splits = RepeatedKFold(n_splits=5, n_repeats=10, random_state=0).split(X)
    >>> for i, (train, test) in enumerate(splits):
    ...     error = y[test] - Ridge().fit(X[train], y[train]).predict(X[test])
    ...     losses[i // 5, test], folds[i // 5, test] = error**2, i % 5
    >>> bar = swap_bar(losses, folds)
    >>> bar["low"] < bar["estimate"] < bar["high"]
    True
    >>> bar["method"], bar["why"]
    ('read', '10 rounds of 5 folds are enough to measure what the usual bar leaves out')
    """
    level, boolean = check_level(level), is_boolean(losses)
    if not isinstance(own_seeds, bool | np.bool_):
        raise ValueError("own_seeds must be True or False: did every fit have a seed of its own?")
    if limit is not None and not float(limit) >= 1:
        raise ValueError("limit must be at least 1")
    if method not in ("auto", "bound", "read", "curve", "envelope"):
        raise ValueError("method must be 'auto', 'bound', 'read', 'curve' or 'envelope', not "
                         f"{method!r}")
    runs = _read(losses, folds, bool(own_seeds))
    pairs = _Pairs(runs)
    enveloped = pairs.envelope() if method == "envelope" else nan
    automatic, (method, why) = method == "auto", _choose(pairs, method)
    D, noise, df = pairs.within, nan, inf
    ratio, bound, size_ratio, top, more = 0.0, 0.0, nan, nan, ""
    if D > 0:
        ratio, size_ratio = pairs.straight()
        bound, curve = ratio, pairs.most()
        top = curve.top
        if method == "read":
            ratio, noise = (v * runs.usual_rows / D for v in pairs.with_reading())
            ratio -= 1
            # Repeated folds take the normal quantile.  Two folds of one round still enter with an
            # upper bound, which makes up for the noise but for half a point of coverage.
            if runs.rounds_of is None and noise > 0:
                df = max(2 * ((1 + ratio) / noise) ** 2, 1.0)
        elif method == "curve":
            ratio = min(curve(pairs.alike()), bound)
        elif method == "envelope":
            ratio = enveloped
        ratio = min(ratio, inf if limit is None else limit - 1)
        if automatic:
            more = _more_rounds(pairs, 1 + ratio, inf if limit is None else limit)
    usual = sqrt(D / runs.usual_rows)
    z = norm.isf((1 - level) / 2)
    half = usual * sqrt(1 + ratio) * (z if df == inf else student.isf((1 - level) / 2, df))
    safe = usual * sqrt(1 + bound) * z
    if D == 0 and method == "bound" and limit is None:
        half = safe = z * sqrt(pairs.measured())
    low, high, branch = runs.estimate - half, runs.estimate + half, "studentized"
    if pairs.uneven_new_fold():
        warnings.warn(
            "the folds, the new one included, differ in size: the models are trained on different "
            "numbers of rows, and the theorem for one more fit does not cover that, so nothing "
            "is promised about the interval; leave the spare rows out of the score (-1), so that "
            "they only train", RuntimeWarning,
            stacklevel=2)
    if runs.rounds_of is not None and (loss_bounds is not None or boolean):
        ends = _certificates(*runs.rounds_of, (0.0, 1.0) if loss_bounds is None else loss_bounds,
                             level)
        if ends is not None:
            low, high = np.mean(ends, axis=0) if np.ptp(runs.times) == 0 else np.average(
                ends, axis=0, weights=runs.seeds.times)
            half = safe = (high - low) / 2
            branch, why = "zero_bridge", "almost every loss is the same: a small-sample bound"
            more = ""
    elif not half > 0:
        branch = "undetermined"
        remedy = "pass loss_bounds, (0, 1) for a 0-1 loss"
        warnings.warn(
            "the held-out losses are equal within every fold and their range is not known, so the "
            "interval has width zero and means nothing; "
            + (remedy if runs.rounds_of else "a table of folds would allow loss_bounds"),
            RuntimeWarning, stacklevel=2,
        )
    return {
        "estimate": runs.estimate, "low": float(low), "high": float(high), "half": float(half),
        "conventional_half": float(z * usual), "method": method, "why": why,
        "safe_half": float(safe), "ratio": float(ratio) if D > 0 else nan, "noise_sd": noise,
        "df": df, "size_ratio": size_ratio, "limit": 1 + top, "rounds": runs.often,
        "seed_noise": pairs.seed_noise(method), "more_rounds": more, "branch": branch,
    }


# ------------------------------------------------------------------------------- reading the tables
@dataclass
class _Runs:
    """Models with their training sets and the losses of the rows that they were tested on."""

    model: np.ndarray  # of every loss
    row: np.ndarray
    loss: np.ndarray
    unseen: csr_array  # (models, rows): 1 where the model was not trained on the row
    weight: np.ndarray  # of one loss of every model in the score; zero if it only helps to measure
    usual_rows: float  # the usual variance of the score is D / usual_rows
    rounds: float
    rounds_of: tuple | None = None  # losses and folds of the complete rounds
    round: np.ndarray | None = None  # of every model, if the models are folds
    times: np.ndarray | int = 1  # runs with other seeds that every model is the average of
    seeds: _Seeds | None = None  # if there are such runs

    @property
    def estimate(self) -> float:
        """Mean loss over the models that count for the score."""
        counts = self.weight[self.model] > 0
        if np.ptp(self.times) > 0:
            return float(np.average(self.loss[counts], weights=self.weight[self.model][counts]))
        return float(self.loss[counts].mean())

    @property
    def often(self) -> float:
        """How often a row was tested, every run with another seed counted."""
        if self.seeds is None:
            return self.rounds
        return int(self.seeds.times.sum()) if self.rounds_of else self.seeds.often


@dataclass
class _Seeds:
    """What the fits show that differ by their seeds only."""

    own: bool  # the user says that no two fits had the same seed
    times: np.ndarray  # runs of every set of folds, or of every split
    noise: float = 0.0  # variance of a loss over seeds
    rows: int = 0  # losses with another one that differs by the seed only
    often: float = nan

    def known(self, factor: float) -> bool:
        """Whether the noise is known well enough for a bound that multiplies it by ``factor``.

        Read from ``rows`` losses its relative error is about ``sqrt(2 / rows)``.  It may move the
        bound by half its own size, which takes ``SEED_ROWS * factor**2`` rows.  The ``factor`` is
        ``mu`` with one set of folds, ``K / R`` for a reading and ``(K - 1) R + 1`` for a bound from
        ``R`` sets of folds.  This looks at the splits only, never at the losses.
        """
        return self.own and self.rows >= self.needed(factor)

    @staticmethod
    def needed(factor: float) -> int:
        """Rows that this takes."""
        return ceil(SEED_ROWS * factor**2)


def _read(losses, folds, own_seeds=False) -> _Runs:
    """Check the two tables and read them as folds by round or as training sets by model."""
    losses, folds = _floats(losses), np.asarray(folds)
    if losses.ndim != 2 or losses.shape != folds.shape or len(losses) < 2:
        raise ValueError("losses and folds must have the shape (rounds, rows), two rounds or more, "
                         "or (models, rows) if folds holds booleans, True for training rows")
    if folds.dtype == bool:
        rounds = _as_rounds(losses, folds)
        runs = (_read_models(losses, folds) if rounds is None
                else _read_rounds(*rounds, own_seeds))
    else:
        runs = _read_rounds(losses, folds, own_seeds)
    if not np.isfinite(runs.loss).all():
        raise ValueError("a held-out row has a loss that is infinite or not a number; a table of "
                         "training rows instead of folds must hold booleans")
    trained = losses.shape[1] - runs.unseen.sum(axis=1)
    if trained.min() < 1 or trained.max() - trained.min() > max(1, 0.1 * trained.min()):
        raise ValueError("all models need training sets of about one size, and so folds of about "
                         f"one size; the training sets have {int(trained.min())} to "
                         f"{int(trained.max())} rows")
    return runs


def _floats(table):
    """A table of numbers.  The gaps of a pandas table with nullable columns become nan."""
    try:
        return np.asarray(table, dtype=float)
    except TypeError:
        if not hasattr(table, "to_numpy"):
            raise
        return table.to_numpy(dtype=float, na_value=nan)


def _choose(pairs, method) -> tuple[str, str]:
    """Whether to read the covariance or to bound it, and the reason in words.

    The losses play no part in this.  Taking the shorter of two intervals after a look at both would
    not be safe.
    """
    runs = pairs.runs
    size = np.bincount(runs.model, minlength=len(runs.weight))[runs.weight > 0]
    n = runs.usual_rows if runs.rounds_of else runs.unseen.shape[1]
    parts = n / size.mean()  # K for K folds
    if runs.rounds_of:
        new = " different" if runs.often > runs.rounds else ""
        what, enough = f"{runs.rounds}{new} rounds of {parts:.0f} folds", f"{ceil(parts)} rounds"
    else:
        what, enough = f"{len(size)} random splits", f"{ceil(parts**2)} splits"
    obstacle = None
    if pairs.alone:
        obstacle = (f"all {runs.often} runs have the same folds, which does" if runs.often > 1 else
                    "one run does") + " not show what the usual bar leaves out"
    elif runs.rounds_of and runs.rounds == 1:
        obstacle = "one round and a new fold do not show what the usual bar leaves out"
    elif not runs.rounds_of and np.ptp(runs.times) > 0:
        obstacle = "some splits were run with more seeds than others"
    elif not runs.rounds_of and (np.ptp(size) > 0 or runs.unseen.sum() > len(runs.row)):
        obstacle = "the test sets differ in size or leave out rows that were not trained on either"
    elif size.mean() < parts or (method in ("auto", "read") and pairs.mutual is None):
        obstacle = "the test sets of different models have too few rows in common"
    if method == "read" and obstacle:
        raise ValueError(f"method='read' is not possible: {obstacle}")
    if method != "auto":
        why = "as asked for"
    elif obstacle:
        method, why = "bound", f"{obstacle}, so this is an upper bound"
    elif runs.rounds < parts * (1 - 1e-9):
        method, why = "bound", (
            f"{what} are too few to measure what the usual bar leaves out, so this is an upper "
            f"bound; {enough} or more give a shorter interval")
    else:
        method, why = "read", f"{what} are enough to measure what the usual bar leaves out"
    return method, why + _about_seeds(runs.seeds, pairs.seed_factor(method))


def _about_seeds(seeds, factor) -> str:
    """The end of the reason, if some fits differ by their seeds only."""
    if not factor or not seeds.rows:
        return ""
    if seeds.known(factor):
        return f"; what the seeds change, measured on {seeds.rows} rows, is subtracted"
    if seeds.own:
        return (f"; {seeds.rows} rows with a second seed are too few to subtract what the seeds "
                f"change, that takes {seeds.needed(factor)}")
    if seeds.rows >= seeds.needed(factor):
        return "; if every fit had a seed of its own, own_seeds=True gives a shorter interval"
    return ""


def _whole(folds):
    """Whole numbers as integers, also if a pandas table holds them as floats or as objects."""
    try:
        numbers = folds.astype(float)
    except (TypeError, ValueError):  # text, or gaps
        return folds
    return numbers.astype(int) if (np.floor(numbers) == numbers).all() else folds


def _spread(folds) -> int:
    """Largest difference between the sizes of the folds in a line of the table."""
    sizes = [(folds == k).sum(axis=1) for k in np.unique(folds)]
    return int((np.max(sizes, axis=0) - np.min(sizes, axis=0)).max())


def _read_rounds(losses, folds, own_seeds=False) -> _Runs:
    """Models from a table of folds: one model per fold and round, ``-1`` for training rows."""
    rounds, n = folds.shape
    folds = folds if np.issubdtype(folds.dtype, np.integer) else _whole(folds)
    if np.issubdtype(folds.dtype, np.integer) and not (folds == 0).any():
        folds = np.where(folds > 0, folds - 1, folds)  # labelled 1, ..., K
    if not np.issubdtype(folds.dtype, np.integer) or folds.min() < -1 or folds.max() < 1:
        raise ValueError("folds must be integers labelled 0, ..., K-1, or -1 where not held out")
    if rounds > n and _spread(folds) > _spread(folds.T):  # else many rounds of a small data set
        raise ValueError(f"the tables have {rounds} lines of {n} entries; a line is a round and an "
                         "entry a row of the data, so they seem to be transposed")
    K = int(folds.max()) + 1
    if K > n:  # counts for so many folds could fill the memory
        raise ValueError(f"folds must be integers labelled 0, ..., K-1, and {n} rows cannot have "
                         f"{K} folds")
    folds = folds.astype(np.int64, copy=False)  # small integers cannot hold K * K
    size = np.stack([np.bincount(row[row >= 0], minlength=K) for row in folds])
    whole = np.flatnonzero((size > 0).all(axis=1))  # rounds in which every fold was held out
    if len(whole) == 0:
        raise ValueError(f"one round must hold out every fold; the sizes are {size.tolist()}")
    if len(set(size[whole].sum(axis=1))) > 1:
        raise ValueError("every complete round must score the same number of rows")
    seeds, times = None, np.ones(rounds, dtype=int)
    merged = _average_seeds(losses, folds, whole, own_seeds)
    if merged:
        losses, folds, seeds = merged
        whole, rounds = np.arange(len(seeds.times)), len(folds)
        times = np.append(seeds.times, np.ones(rounds - len(whole), dtype=int))
        size = np.stack([np.bincount(row[row >= 0], minlength=K) for row in folds])
    held, row = np.nonzero(folds >= 0)
    number = np.cumsum(size.ravel() > 0) - 1  # models are the folds that exist
    model, count = number[held * K + folds[held, row]], int(size[whole[0]].sum())
    of_model = np.repeat(np.arange(rounds), K)[size.ravel() > 0]
    counts = np.isin(of_model, whole) * times[of_model]
    unseen = csr_array((np.ones(len(row)), (model, row)), shape=(number[-1] + 1, n))
    return _Runs(model, row, losses[held, row], unseen, counts / (count * int(times[whole].sum())),
                 count, len(whole), (losses[whole], folds[whole]), of_model, times[of_model], seeds)


def by_first_row(fold) -> np.ndarray:
    """The folds numbered in the order of their first rows, equal for two runs of the same folds."""
    first = np.empty(fold.max() + 2, dtype=int)
    first[fold[::-1]] = np.arange(len(fold))[::-1]  # -1 is the last entry
    order = np.argsort(np.argsort(first[:-1]))
    return np.where(fold < 0, -1, order[fold])


def _average_seeds(losses, folds, whole, own):
    """Tables with one line for every set of folds, the average of the runs that used it.

    A fold of an incomplete round that a complete one has as well was trained once more with another
    seed.  It shows what the seed does and is then taken out of the tables.  Without any fit that
    differs from another one by the seed only there is nothing to do, and the result is None.
    """
    names = {}  # the runs with these folds
    for r in whole:
        names.setdefault(by_first_row(folds[r]).tobytes(), []).append(r)
    parts, runs = folds[[same[0] for same in names.values()]], list(names.values())
    rest = np.delete(folds, whole, axis=0)
    lines, again = np.delete(np.arange(len(folds)), whole), {}
    for line, fold in zip(lines, rest, strict=True):  # changes ``rest``
        for k in np.unique(fold[fold >= 0]):
            rows = np.flatnonzero(fold == k)
            for p, part in enumerate(parts):
                if np.array_equal(np.flatnonzero(part == part[rows[0]]), rows):
                    again.setdefault((p, part[rows[0]]), []).append(line)
                    fold[rows] = -1
                    break
    if len(runs) == len(whole) and not again:
        return None
    change = fits = 0.0
    seeds = _Seeds(own, np.array([len(same) for same in runs]))
    for p, part in enumerate(parts):
        for k in range(part.max() + 1):
            rows, same = np.flatnonzero(part == k), runs[p] + again.get((p, k), [])
            b, T = len(rows), len(same)
            if T > 1 and b > 1:  # interaction of rows and seeds, averaged over all pairs of seeds
                table = losses[np.ix_(same, rows)]
                table = table - table.mean(axis=1, keepdims=True)
                change += b * T * np.sum((table - table.mean(axis=0)) ** 2) / (b - 1)
                fits, seeds.rows = fits + b * T * (T - 1), seeds.rows + b * (T - 1)
    seeds.noise = float(change / fits) if fits else 0.0
    kept = (rest >= 0).any(axis=1)
    average = np.stack([losses[same].mean(axis=0) for same in runs])
    return (np.concatenate([average, losses[lines[kept]]]), np.concatenate([parts, rest[kept]]),
            seeds)


def _as_rounds(losses, trained):
    """Losses and folds by round, if every ``K`` models in turn hold out every row once."""
    held = ~trained & ~np.isnan(losses)
    done = np.flatnonzero((np.cumsum(held, axis=0) == 1).all(axis=1))  # the first round is complete
    K = done[0] + 1 if len(done) else 1
    if K < 2 or len(held) % K or len(held) == K or not np.array_equal(held, ~trained):
        return None
    held, losses = (table.reshape(-1, K, table.shape[1]) for table in (held, losses))
    if not (held.sum(axis=1) == 1).all():
        return None
    return np.where(held, losses, 0).sum(axis=1), held.argmax(axis=1)


def _read_models(losses, trained) -> _Runs:
    """Losses by model and row for splits that are not folds; runs of one split are averaged."""
    names = {}  # splits: models that were trained and tested on these rows
    for t, line in enumerate(np.where(trained, 2, np.isnan(losses)).astype(np.int8)):
        names.setdefault(line.tobytes(), []).append(t)
    times, seeds = np.array([len(same) for same in names.values()]), None
    if times.max() > 1:  # the same split with other seeds
        first = [same[0] for same in names.values()]
        losses, trained = np.stack([losses[same].mean(axis=0) for same in names.values()]), (
            trained[first])
        seeds = _Seeds(False, times)
    model, row = np.nonzero(~trained & ~np.isnan(losses))
    if len(row) == 0:
        raise ValueError("no model has a loss for a row that it was not trained on; the second "
                         "table must be True for the training rows")
    scored = len(row) if seeds is None else int(np.sum(times[model]))
    weight = times / scored
    usual = np.bincount(row, weight[model])
    tested = int((usual > 0).sum())
    if seeds is not None:
        seeds.often = scored / tested
    return _Runs(model, row, losses[model, row], csr_array((~trained).astype(float)), weight,
                 1 / float(np.sum(usual**2)), len(row) / tested, times=times, seeds=seeds)


# --------------------------------------------------------------------------------- pairs of models
class _Pairs:
    """What each pair of models has in common, and the variance of the score that follows."""

    def __init__(self, runs: _Runs):
        self.runs, weight = runs, runs.weight
        models, n = runs.unseen.shape
        size = np.bincount(runs.model, minlength=models)
        # variance within the test rows of every model, weighted as in the variance of the score
        mean = np.bincount(runs.model, runs.loss, models) / np.maximum(size, 1)
        square = np.bincount(runs.model, (runs.loss - mean[runs.model]) ** 2, models)
        times = np.bincount(runs.row, weight[runs.model], n)  # weight of every row in the score
        share = np.bincount(runs.model, times[runs.row], models) * weight * (size > 1)
        if not share.sum() > 0:
            raise ValueError("no model that counts for the score was tested on two rows or more")
        self.within = float(share @ (square / np.maximum(size - 1, 1)) / share.sum())

        # The changes do not depend on a constant per row. Without it no digits are lost.
        center = np.bincount(runs.row, runs.loss, n) / np.maximum(np.bincount(runs.row, None, n), 1)
        change = runs.loss - center[runs.row]
        tested, loss, square = (csr_array((v, (runs.model, runs.row)), shape=(models, n))
                                for v in (np.ones(len(change)), change, change**2))
        first, second = np.triu_indices(models, 1)

        def pairs(left, right):
            table = (left @ right.T).toarray()
            return table[first, second], table[second, first]

        common = np.rint(pairs(tested, tested)[0])
        one, two = pairs(loss, tested)
        energy = sum(pairs(square, tested))
        square = energy - 2 * pairs(loss, loss)[0]
        square = np.where(common > 1, square - (one - two) ** 2 / np.maximum(common, 1), square)
        small = (common > 1) & (energy > 0) & (square <= sqrt(np.finfo(float).eps) * energy)
        if small.any():
            raw = csr_array((runs.loss, (runs.model, runs.row)), shape=(models, n))
            for j in np.flatnonzero(small):
                left = slice(*raw.indptr[first[j]:first[j] + 2])
                right = slice(*raw.indptr[second[j]:second[j] + 2])
                _, i, k = np.intersect1d(raw.indices[left], raw.indices[right],
                                         assume_unique=True, return_indices=True)
                delta = raw.data[left][i] - raw.data[right][k]
                delta -= delta[0]
                delta -= delta.mean()
                square[j] = delta @ delta
        self.common = common
        #: half the variance of the change of the loss on the common test rows
        self.change = np.maximum(square, 0) / 2 / np.maximum(common - 1, 1)
        check_squares(self.within, self.change)

        trained = np.rint(n - runs.unseen.sum(axis=1))
        both = np.rint(pairs(runs.unseen, runs.unseen)[0])
        self.shared = trained[first] + trained[second] - n + both  # training rows of both models
        self.sizes = np.stack([np.minimum(trained[first], trained[second]),
                               np.maximum(trained[first], trained[second])])
        self.gap = self.sizes[0] - self.shared  # training rows that differ
        # weight in the variance of rows tested by both, and of rows that train the other model
        one, two = pairs(tested, runs.unseen)
        self.twice = 2 * weight[first] * weight[second] * common
        self.crossed = 2 * weight[first] * weight[second] * np.rint(size[first] - one) * np.rint(
            size[second] - two)
        self.once = float(np.sum(weight**2 * size))
        self.same_round = np.zeros(len(first), dtype=bool) if runs.round is None else (
            runs.round[first] == runs.round[second])
        self.read = (common > 0) & (self.gap > 0)
        self.times = np.broadcast_to(runs.times, models)
        self.alone = not self.read.any()  # one set of folds, run with several seeds
        if self.alone and (runs.seeds is None or runs.rounds_of is None):
            what = "models" if runs.rounds_of is None else "rounds"
            raise ValueError(f"no two {what} hold out the same row with different training sets")
        self.first, self.second, self.largest = first, second, (
            _ceiling(size, trained) if self.alone else nan)
        if not self.alone:
            self._weigh()

    def seed_factor(self, method) -> float:
        """What the method multiplies the variance over seeds by, for the rows that this needs.

        The bound can be short already if the score has little variance.  Its factor is therefore
        taken with the number of rounds.  Zero if the seeds stay in: with a new fold, with random
        splits and for ``"curve"``.
        """
        runs = self.runs
        if runs.seeds is None or not runs.rounds_of or method == "curve":
            return 0.0
        K, R = int(runs.rounds_of[1].max()) + 1, runs.rounds
        if len(self.times) > K * R:  # a new fold
            return 0.0
        if self.alone:
            return self.largest
        return K / R if method == "read" else (K - 1) * R + 1

    def seed_noise(self, method) -> float:
        """Variance of a loss over seeds that the method leaves out."""
        factor = self.seed_factor(method)
        return self.runs.seeds.noise if factor and self.runs.seeds.known(factor) else 0.0

    def _by_seed(self, method):
        """The same for the average of the runs, as the mean of the two models of a pair."""
        share = 1 / self.times
        return self.seed_noise(method) * (share[self.first] + share[self.second]) / 2

    def _weigh(self):
        """Weight of every measured change in the bound for the variance of the score."""
        gap = np.maximum(self.gap, 1)
        keep = (self.common > 1) | (self.crossed >= self.twice * gap)
        own = np.where(self.read, self.crossed / gap - self.twice * keep, 0.0)
        self._lent, self.unread = self._lend(~self.read)
        self.weight = own + self._lent

    def _lend(self, pairs) -> tuple[np.ndarray, float]:
        """Weight of every measured change that stands in for ``pairs`` without a common test row.

        Such as two folds of one round.  They use the slope that other pairs with as many shared
        training rows or more have shown.  The second value is the variance, in units of ``D``, of
        those for which no change says anything.
        """
        lent, unread = np.zeros(len(pairs)), 0.0
        tested = self.common * self.times[self.first] * self.times[self.second]
        open_ = np.flatnonzero(pairs & (self.crossed > 0))
        keys, which = np.unique(np.stack([self.shared[open_], *self.sizes[:, open_]]), axis=1,
                                return_inverse=True)
        for key, amount in zip(keys.T, np.bincount(which.ravel(), self.crossed[open_]),
                               strict=True):
            enough = self.read & (self.shared >= key[0])
            same = enough & (self.sizes == key[1:, None]).all(axis=0)
            pool = same if same.any() else enough
            if pool.any():
                lent[pool] += amount * tested[pool] / np.sum(tested[pool] * self.gap[pool])
            else:
                unread += amount * _steepest(int(key[0]), int(key[1]))
        return lent, unread

    def straight(self) -> tuple[float, float]:
        """What the measured changes add to ``D``, and ``S``, both in units of ``D``."""
        read, D = self.read, self.within
        if self.alone:
            # one set of folds run T times: V = D + mu * max(D - W / T, 0), with W the variance of a
            # loss over seeds.  Only the part of D that the seeds leave can link two folds.
            left = max(D - self.seed_noise("bound") / self.times[0], 0.0)
            return self.largest * left / D, nan
        rows = self.runs.usual_rows
        known = self.once + self.twice.sum()  # variance if all models had the same losses
        ratio = (known + self.unread + float(self.weight @ self.change) / D) * rows - 1
        if self.seed_noise("bound"):
            ratio = (known + self.unread + self._without_seeds() / D) * rows - 1
        size = self.sizes[0][read].mean() * np.sum((self.common * self.change)[read]) / np.sum(
            (self.common * self.gap)[read])
        return max(ratio, 0.0), float(size / D)

    def measured(self) -> float:
        """What the measured changes alone add to the variance of the score, not in units of ``D``.

        This is all that the bound has if ``D`` is zero.
        """
        if self.alone:
            return 0.0
        return max(self._without_seeds() if self.seed_noise("bound")
                   else float(self.weight @ self.change), 0.0)

    def uneven_new_fold(self) -> bool:
        """Whether there is one round and a new fold, and the folds are not all of one size."""
        runs = self.runs
        return bool(runs.rounds_of is not None and runs.rounds == 1 and not self.alone
                    and np.ptp(self.sizes) > 0)

    def _without_seeds(self) -> float:
        """``weight @ change`` if what the seeds change is left out of the bounds in it.

        Every measured half change of a pair of models is lowered by the variance over seeds of the
        two averages, ``W / T`` for a model averaged over ``T`` runs, see ``_by_seed``.  The terms
        that bound a covariance, of two folds of one round and of two rounds, are lowered in this
        way and each cut at zero.  A row that two models test still counts with the full ``D - G``:
        there the seeds are no bound.
        """
        change = self.change - self._by_seed("bound")
        slope = self.crossed / np.maximum(self.gap, 1) * self.read
        other = slope + self._lend(~self.read & ~self.same_round)[0]
        same = self._lend(~self.read & self.same_round)[0]
        return (max(float(same @ change), 0.0) + max(float(other @ change), 0.0)
                - float((slope + self._lent - self.weight) @ self.change))

    @cached_property
    def mutual(self) -> tuple[float, float] | None:
        """The covariance as it is read, and its standard error; None if the splits hide it."""
        if not (self.read & (self.common > 1)).any() or (
                not self.runs.rounds_of and np.ptp(self.times) > 0):
            return None
        return _mutual_rounds(self.runs) if self.runs.rounds_of else _mutual_splits(self.runs,
                                                                                   self.half_change)

    @property
    def half_change(self) -> float:
        """Half the variance of the change of the loss, over all pairs that share two rows."""
        seen = self.read & (self.common > 1)
        runs = self.times[self.first] * self.times[self.second]
        return float(np.average(self.change[seen], weights=(self.common * runs)[seen]))

    def with_reading(self) -> tuple[float, float]:
        """Variance of the score if the covariance is read, and the standard error of the reading.

        The bound is still used for two folds of one round.  The splits never bring them together.
        """
        D, (mutual, noise) = self.within, self.mutual
        lent, unread = self._lend(self.same_round)
        both_test = self.twice.sum() * (D - self.half_change)
        same_round = lent @ self.change + unread * D
        if self.seed_noise("read"):
            same_round = max(lent @ (self.change - self._by_seed("read")), 0.0) + unread * D
        # the read covariance M enters as max(M, 0): a negative reading is noise, not a gain
        variance = self.once * D + both_test + same_round + max(mutual, 0.0)
        return max(variance, self.once * D), noise  # not below that of independent losses

    def after(self, rounds) -> float:
        """Variance of the score that the reading will show after so many rounds, from this one.

        With ``M`` for the covariance that is read it is ``many + (one - many) / rounds``, where
        ``many = (D - G + M) / n`` and ``one = (D + S) / n`` has the bound ``S`` of one round.
        ``M`` is first clipped to ``[0, (K - 1) G]``.  If the rounds are hardly related, ``many``
        can come out negative; the result is therefore never below the variance of independent
        losses after so many rounds.
        """
        D, G, R, most = self.within, self.half_change, self.runs.rounds, self.twice.sum()
        lent, unread = self._lend(self.same_round)
        folds = int(self.runs.rounds_of[1].max()) + 1
        mutual = np.clip(self.mutual[0], 0.0, (folds - 1) * G * most)
        many = (most * (D - G) + mutual) / (1 - 1 / R)
        one = (self.once * D + lent @ self.change + unread * D) * R
        return max(many + (one - many) / rounds, self.once * R / rounds * D)

    def alike(self) -> float:
        """Measured correlation of the losses of two models, averaged as the variance needs it."""
        if self.alone:
            return 0.0
        weight = np.maximum(self.weight, 0)
        if not weight.sum() > 0:
            return 1.0
        return float(np.clip(1 - weight @ self.change / weight.sum() / self.within, 0, 1))

    def envelope(self) -> float:
        """What :func:`swap_envelope` adds to ``D``, in units of ``D``, for one even new fold.

        The points and the correlation are those of :meth:`most` and :meth:`alike`.  Rounding must
        not lift the result above the first value of :meth:`straight`.
        """
        runs, obstacle = self.runs, None
        K = 0 if runs.rounds_of is None else int(runs.rounds_of[1].max()) + 1
        b = int(runs.usual_rows) // max(K, 1)
        if runs.rounds != 1 or runs.seeds is not None or len(self.times) != K + 1:
            obstacle = "it takes one round of folds and one new fold, and one fit for each"
        elif (self.sizes != (K - 1) * b).any():
            obstacle = ("all folds, the new one included, need the same number of rows, and no row "
                        "may train every model")
        elif b % K or b < 2 * K:
            obstacle = (f"the new fold has to take b / K rows, two or more, from every fold, but "
                        f"the folds have b = {b} rows and K is {K}")
        elif self.read.sum() != K or (self.common[self.read] != b // K).any():
            obstacle = f"the new fold has to take {b // K} rows from every fold, see planned_fold"
        if obstacle:
            raise ValueError(f"method='envelope' is not possible: {obstacle}")
        if not self.within > 0:
            return 0.0
        return min(float(swap_envelope(self.alike(), K, b)), self.straight()[0])

    def most(self) -> _Curve:
        """Largest variance of the score for every correlation that could have been measured.

        A learner is a mixture of learners of order ``r = 0, 1, 2, ...``, for which ``rho(c)`` is
        ``c (c - 1) ... (c - r + 1)`` divided by the same product for ``L``.
        """
        if self.alone:
            return _Curve(np.zeros(1), np.array([self.largest]))
        weight = np.maximum(self.weight, 0)
        weight = weight / weight.sum() if weight.sum() > 0 else weight
        kinds, which = np.unique(np.stack([self.sizes[0], self.shared]), axis=1,
                                 return_inverse=True)
        (L, c), which = kinds, which.ravel()
        read, twice, crossed = (np.bincount(which, v, len(L)) for v in
                                (weight, self.twice, self.crossed))
        x, y, rho, slope = [], [], np.ones(len(L)), np.zeros(len(L))
        for r in range(int(L.min()) + 1):
            x.append(read @ rho)
            y.append((self.once + twice @ rho + crossed @ slope) * self.runs.usual_rows - 1)
            if r == L.min() or (r > 2 and r * rho[c < L].max(initial=0) < 1e-9):
                break
            slope = (r + 1) * rho / (L - r)
            rho = rho * np.maximum(c - r, 0) / (L - r)
        return _Curve(np.array(x), np.array(y))


class _Curve:
    """Least concave curve above the points, level on the left of its top.

    Models with different seeds agree less than their training rows alone would let them.  Going
    down with the correlation would then be wrong.
    """

    def __init__(self, x, y):
        self.top = float(y.max())
        best = int(np.argmax(y))
        keep = [best]
        for i in sorted(np.flatnonzero(x > x[best]), key=lambda i: (x[i], y[i])):
            while len(keep) > 1 and (y[keep[-1]] - y[keep[-2]]) * (x[i] - x[keep[-2]]) <= (
                    y[i] - y[keep[-2]]) * (x[keep[-1]] - x[keep[-2]]):
                keep.pop()
            keep.append(i)
        self.x, self.y = x[keep], y[keep]

    def __call__(self, alike: float) -> float:
        return float(np.interp(alike, self.x, self.y))


def _mutual_rounds(runs) -> tuple[float, float] | None:
    """Covariance of rows that train each other's models, read from repeated cross-validation.

    Two rounds at a time.  The changes ``d = e - e'`` of the losses fill a table with a line for
    every fold of the one round and a column for every fold of the other.  The two-way analysis of
    variance splits it into effects of lines and columns, their interaction, and the spread within
    the cells.  The rows of one cell are held out together in both rounds, those of different cells
    are not.  If no row moves the loss of another one, interaction and spread agree on average.  A
    covariance makes the interaction smaller, and the difference reads it.

    Returns its part in the variance of the score, and the standard error in large samples.
    """
    losses, folds = runs.rounds_of
    K, n = folds.max() + 1, runs.usual_rows
    times = np.ones(len(folds), dtype=int) if runs.seeds is None else runs.seeds.times
    line, column = np.divmod(np.arange(K * K), K)
    effects = np.concatenate([np.eye(K)[line], np.eye(K)[column]], axis=1)
    size = np.stack([np.bincount(fold[fold >= 0], minlength=K) for fold in folds])
    crossed, found, noise = [], [], []
    for r, s in combinations(range(len(folds)), 2):
        both = (folds[r] >= 0) & (folds[s] >= 0)
        cell, change = folds[r, both] * K + folds[s, both], (losses[r] - losses[s])[both]
        rows = np.bincount(cell, minlength=K * K)
        crossed.append(times[r] * times[s] * np.sum(
            (size[r, line] - rows) * (size[s, column] - rows)))
        # 1. spread within the cells
        mean = np.bincount(cell, change, K * K) / np.maximum(rows, 1)
        spread = np.bincount(cell, (change - mean[cell]) ** 2, K * K) / np.maximum(rows - 1, 1)
        # 2. interaction: what lines and columns do not explain of the means of the cells.
        #    Least squares weighted by the cell sizes: scaling by sqrt(rows) makes it an
        #    orthogonal projection onto the additive effects, and cells of one row take no part.
        root = np.sqrt(np.where(rows > 1, rows, 0))
        basis = orth(root[:, None] * effects)
        rest = root * mean - basis @ (basis.T @ (root * mean))
        # The leverage of a cell is the squared norm of its line of the basis, and 1 - leverage
        # the share of its spread that the interaction keeps: without a covariance between rows,
        # rest @ rest and free @ spread have the same expectation.
        free = (rows > 1) - np.sum(basis**2, axis=1)
        # 3. their difference, per pair of rows; the covariance enters the interaction, not the
        #    spread, since the rows of one cell are held out together in both rounds
        pairs = free @ rows
        found.append((free @ spread - rest @ rest) / 2 / pairs if pairs > 1e-6 else nan)
        noise.append(rest @ rest / sqrt(2 * free.sum()) / pairs if pairs > 1e-6 else nan)
    seen, weight = np.isfinite(found), 2 * np.array(crossed) / (n * int(times.sum())) ** 2
    if not seen.any():
        return None
    weight = np.where(seen, weight, 0) * weight.sum() / weight[seen].sum()
    return float(weight[seen] @ np.array(found)[seen]), float(
        np.linalg.norm(weight[seen] * np.array(noise)[seen]))


def _mutual_splits(runs, half_change) -> tuple[float, float] | None:
    """The same from random splits, with two rows at a time.

    Two rows ``i`` and ``j`` that were tested together in ``q`` of the splits.  From every loss the
    mean of its row over the splits is taken, which leaves what the models do to it.  The products
    of ``i`` and ``j`` over the splits that test both, against those of all other pairs of rows,
    show whether the two move each other's losses when they stop to train each other's models.
    """
    often = np.bincount(runs.row)
    rows, row = np.flatnonzero(often), np.cumsum(often > 0)[runs.row] - 1  # rows tested at all
    often, shape = often[rows], (len(runs.weight), len(rows))
    moved = runs.loss - (np.bincount(row, runs.loss) / often)[row]
    tested, moved = (csr_array((v, (runs.model, row)), shape=shape)
                     for v in (np.ones(len(row)), moved))
    # sums over pairs of rows, for the weights that cancel what one model does to two rows
    x1 = x2 = own = 0.0
    some = np.arange(min(len(rows), 1000))  # as good as all, the splits are random
    # smaller blocks from 50,000 rows on, or these sums would need 12 KB of memory per row
    blocks = len(some) // 500 + 1 if len(rows) < 50_000 else min(len(rows) // 1000, len(some))
    for block in np.array_split(some, blocks):
        q = (tested[:, block].T @ tested).toarray()
        q[np.arange(len(block)), block] = 0
        mi, mj = often[block][:, None], often
        x = q * (1 - q / mi) * (1 - q / mj)
        x1, x2 = x1 + x.sum(), x2 + np.sum(x * q)
        own += np.sum(q * (1 - 1 / mi - 1 / mj + q / (mi * mj)))
    share = x1 / own
    total = (x2 - share * x1) * len(rows) / len(some)
    if not total > 0:
        return None
    U, square = (moved @ tested.T).toarray(), np.sum(moved.data**2)
    covariance = (np.sum(U * U.T) - share * (np.sum(np.diag(U) ** 2) - square)) / total
    a, b = (tested @ tested.T).toarray(), len(row) / len(U)
    weight = (np.sum((b - a) ** 2) - np.sum((b - np.diag(a)) ** 2)) / len(row) ** 2
    return float(weight * covariance), float(weight * sqrt(2 / total) * half_change)


def _ceiling(size, trained) -> float:
    """Largest covariance between the folds of one round for any learner, in units of ``D``.

    The constant of the overlap theorem, :func:`cvtrace.mu_bound`, for folds of any sizes.
    """
    top = 0.0
    for k, L in enumerate(trained):
        rows = np.delete(size, k)
        shared, slope = L - rows, rows / L  # for a learner of order 1; then the next orders
        for order in range(1, 5 * len(size)):
            top = max(top, order * slope.sum())
            slope = slope * np.maximum(shared - order + 1, 0) / max(L - order, 1)
    return float(top)


def _more_rounds(pairs, now, limit) -> str:
    """How much shorter the interval would be after more rounds, in a sentence.

    ``now`` is the variance behind the interval in units of the usual one.  The forecast is
    :meth:`_Pairs.after` for ``max(10, K)`` rounds, or for twice as many as now once there are that
    many.  Two guards keep it from saying too much: nothing is said if two folds of different rounds
    share fewer than two rows on average, ``n < 2 K**2``, and the forecast variance is never below
    that of independent losses.  Nothing is said either from one round, with runs that repeat the
    folds, with a new fold, or if the covariance cannot be read.  Below 5% the sentence says that
    the interval would hardly get shorter.
    """
    runs = pairs.runs
    if runs.rounds_of is None or runs.seeds is not None or runs.rounds < 2:
        return ""
    K, R = int(runs.rounds_of[1].max()) + 1, runs.rounds
    if len(pairs.times) > K * R or runs.usual_rows < 2 * K * K or pairs.mutual is None:
        return ""
    more = max(10, K) if R < max(10, K) else 2 * R
    then = min(pairs.after(more) * runs.usual_rows / pairs.within, limit)
    shorter = round(100 * (1 - sqrt(then / now)))
    return f"{more} rounds instead of {R} would " + (
        "hardly make the interval shorter" if shorter < 5 else
        f"make the interval about {shorter}% shorter")


def _steepest(shared: int, trained: int) -> float:
    """Largest slope of ``rho`` for any learner, if nothing was measured."""
    slope = best = 1 / trained
    for r in range(2, trained + 1):
        slope *= (shared - r + 2) / (trained - r + 1) * r / (r - 1)
        if slope <= 0:
            break
        best = max(best, slope)
    return best


def _certificates(losses, folds, bounds, level):
    """Ends of the finite-sample interval if almost all losses are equal, else None.

    One certificate per round at the level ``1 - (1 - level) / R`` holds for all rounds at once, and
    so for their average.
    """
    bridge, ends = ZeroBridge(bounds, 1 - (1 - level) / len(losses)), []
    for loss, fold in zip(losses, folds, strict=True):
        rows = [np.flatnonzero(fold == k) for k in range(fold.max() + 1)]
        K, b = len(rows), min(map(len, rows))
        in_order = np.concatenate([loss[own][:b] for own in rows])
        D = float(np.mean([loss[own][:b].var(ddof=1) for own in rows]))
        if not bridge.applies(in_order, D, K * b, K=K):
            return None
        ends.append(bridge.interval(in_order, D, K, b))
    return ends
