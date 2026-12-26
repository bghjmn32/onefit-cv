"""Error bar for a metric of whole folds (AUC, F1, balanced accuracy, R2, ...) from two extra fits.

:func:`cvtrace.echo_bar` treats the average of a row-wise loss.  Here the score of a fold is any
metric of :mod:`cvtrace.metrics`, and the K scores are averaged, as in
``cross_val_score(...).mean()``.  The target is the average over the K fold models of the metric
that each of them has on the whole population.

Every metric is turned into one number per held-out row, its pseudo-loss.  The usual variance ``D``
is the variance of the pseudo-losses within folds.  The covariance between folds is read from two
refits, with the three steps of ``echo_bar``:

1. leave a few rows ``G`` of fold ``q`` out of the model of fold ``k``, and measure how the
   pseudo-losses of the rows of fold ``k`` change;
2. leave rows ``H`` of fold ``k`` out of the model of fold ``q``, chosen with a larger probability
   where step 1 found a larger change;
3. compare how the pseudo-losses of ``G`` and of the other rows of fold ``q`` change.

While the changes are measured, everything a pseudo-loss knows about the *other* rows of its fold
(class counts, gradients, their scores) is kept as it was before the refit.  A change of the metric
of the model itself moves all rows of a fold alike and cancels in step 3, so no separate control
rows are needed.  Metrics that jump when a score crosses the threshold or the score of another row
are smoothed in steps 1-3 only, over ``softness`` standard deviations of the scores, on the scale of
the log-odds if the scores are probabilities; the estimate and ``D`` are not smoothed.  Average
precision and the averages over more than two classes are used as they are.

For the difference of two learners on the same folds pass the second one as ``fit_b``.  Both are
refitted twice, without the same rows ``G`` and ``H``, which are chosen for the difference.
"""

from __future__ import annotations

import warnings
from collections.abc import Callable

import numpy as np
from scipy.stats import t as student

from ._checks import check_count, check_folds, check_level
from .echo import NORMAL_DF, _chase, _contrast, _drop, _half_width
from .metrics import Metric, _verdict, effective_rows, get_metric, log_odds

__all__ = ["metric_bar"]


class _Learner:
    """Held-out scores of one learner and the pseudo-losses that belong to them.

    ``fit`` is a training function, or the scores of a fixed model that needs no refit.
    """

    def __init__(self, fit, y, rows, metric, pooled, softness):
        self.fit, self.y, self.rows, self.pooled = fit, y, rows, pooled
        self.metric, self.models, n = metric, 0, len(y)
        self.held = self._cross_validate(rows) if callable(fit) else self._checked(fit)
        self.blocks = [np.arange(n)] * len(rows) if pooled else rows
        smooth, self.scale = metric, lambda score: score
        if softness > 0 and 0 <= self.held.min() and self.held.max() <= 1 and metric.on_log_odds(n):
            smooth, self.scale = metric.on_log_odds(n), lambda score: log_odds(score, n)
        held = self.scale(self.held)
        self.loss = [smooth.row_loss(y[r], held[r], softness * held[r].std()) for r in self.blocks]
        self.values = np.array([metric.value(y[r], self.held[r]) for r in rows])
        self.pseudo = np.empty(n)
        for r, block in zip(rows, self.blocks, strict=True):
            pseudo = metric.pseudo_losses(y[block], self.held[block])
            self.pseudo[r] = pseudo[r] if pooled else pseudo

    def _cross_validate(self, rows):
        parts = []
        for r in rows:
            weight = np.ones(len(self.y))
            weight[r] = 0
            parts.append(self._scores(weight)[r])
        held = np.empty((len(self.y), *parts[0].shape[1:]))
        for r, part in zip(rows, parts, strict=True):
            held[r] = part
        return held

    def _scores(self, weight):
        self.models += 1
        return self._checked(self.fit(weight))

    def _checked(self, value):
        value = np.asarray(value, dtype=float)
        if value.ndim not in (1, 2) or len(value) != len(self.y) or not np.isfinite(value).all():
            raise ValueError("fit(w) must return finite scores for every row, also for rows with "
                             "w = 0")
        return value

    def estimate(self):
        return self.metric.value(self.y, self.held) if self.pooled else float(self.values.mean())

    def change(self, k, weight):
        """Pseudo-losses of fold ``k`` before minus after the refit, the rest of the fold frozen."""
        if not callable(self.fit):
            return np.zeros(len(self.rows[k]))
        block, loss, new = self.blocks[k], self.loss[k], self.held.copy()
        new[self.rows[k]] = self._scores(weight)[self.rows[k]]
        moved = loss(self.scale(self.held[block])) - loss(self.scale(new[block]))
        return moved[self.rows[k]] if self.pooled else moved


def metric_bar(
    fit: Callable[[np.ndarray], np.ndarray],
    y,
    fold,
    metric: str | Metric = "roc_auc",
    *,
    fit_b: Callable[[np.ndarray], np.ndarray] | np.ndarray | None = None,
    average: str = "folds",
    rounds: int = 1,
    size: int | None = None,
    level: float = 0.95,
    small_sample: bool = True,
    softness: float | None = None,
    seed: int = 0,
    limit: float | None = None,
    force: bool = False,
) -> dict:
    """Interval for the average metric of the K fold models, from ``2 * rounds`` extra models.

    Parameters
    ----------
    fit
        ``fit(w)`` trains on the rows with ``w[i] == 1`` and returns the score of that model at
        every row: a probability or decision value, a predicted response, or an array ``(n,
        classes)``.  Keep seed, batches and starting value the same in every call, and refit
        everything that is learned from the data.
    y
        Labels 0/1 for the binary metrics, responses for regression, ``0 .. C-1`` for more classes.
    fold
        Fold of every row: labels ``0 .. K-1``, folds of equal size.  Stratify if a class is rare.
    metric
        A name in ``cvtrace.metrics.METRICS``, those of scikit-learn, or a ``Metric``.
    fit_b
        Second learner.  The result is then for the metric of ``fit`` minus that of ``fit_b``, and
        both are refitted.  An array of ``n`` scores stands for a fixed model that was not trained
        on these rows; it needs no refits.
    average
        ``"folds"``: mean of the K fold scores, the number that ``cross_val_score(...).mean()``
        gives.  ``"pooled"``: the metric of all held-out scores together.  For functions of
        averages, such as F1, this has the smaller bias when folds hold few positives, and the two
        targets differ by less than the standard error.  For the AUC the pooled number also compares
        scores of different models; its target is the average AUC over pairs of models.
    rounds, size, level, small_sample, seed, limit
        As in :func:`cvtrace.echo_bar`.
    softness
        Width of the smoothing of steps 1-3, in standard deviations of the scores of the fold.
        Scores between 0 and 1 are taken as probabilities and smoothed on the scale of their
        log-odds.  Default ``2 / log(n)``.  Metrics without steps, such as the log loss, ignore it.
    force
        Return an interval even if ``check`` says that too few rows carry the variance.

    Returns
    -------
    dict
        The entries of ``echo_bar``: ``estimate``, ``low``, ``high``, ``half``,
        ``conventional_half``, ``ratio``, ``noise_sd``, ``df``, ``models``, ``branch``.  In addition
        ``metric``; ``fold_values``, the K scores; and ``check``, with ``effective_rows``,
        ``class_rows``, ``counts``, ``ok`` and ``message``, see ``Metric.check``.  If
        ``check["ok"]`` is false, a warning is issued, ``branch`` is ``"too_few_rows"``, or
        ``"undetermined"`` if all pseudo-losses are zero, and ``low``, ``high`` and ``half`` are
        ``nan`` unless ``force`` is set.

    Notes
    -----
    The rows ``H`` are chosen for one metric, so every further metric needs a second refit of its
    own: ``1 + M`` extra models for ``M`` metrics and one round.  The theory covers smooth functions
    of averages, such as F1, and the AUC.  ``check`` is a filter found by simulation: below its
    limits the interval is too short too often, above them it can still be.

    Examples
    --------
    >>> import numpy as np
    >>> from sklearn.datasets import make_classification
    >>> from sklearn.linear_model import LogisticRegression
    >>> from cvtrace import metric_bar
    >>> X, y = make_classification(400, 8, flip_y=0.3, random_state=0)
    >>> def fit(w):
    ...     return LogisticRegression().fit(X[w > 0], y[w > 0]).predict_proba(X)[:, 1]
    >>> bar = metric_bar(fit, y, np.arange(400) % 5, "roc_auc")
    >>> bar["models"], bar["low"] < bar["estimate"] < bar["high"]
    (7, True)
    """
    y, metric, (fold, K, b) = np.asarray(y), get_metric(metric), check_folds(fold)
    n, rounds, level = K * b, check_count("rounds", rounds), check_level(level)
    if y.shape != (n,):
        raise ValueError("y and fold must have one entry per row")
    if average not in ("folds", "pooled"):
        raise ValueError("average must be 'folds' or 'pooled'")
    size = int(np.ceil(np.sqrt(n))) if size is None else check_count("size", size)
    size = min(size, b // 2)
    softness = 2.0 / np.log(n) if softness is None else float(softness)
    top = float(K if limit is None else limit)
    if not (np.isfinite(softness) and softness >= 0 and np.isfinite(top) and top >= 1):
        raise ValueError("softness must be at least 0 and limit at least 1")

    rng = np.random.default_rng(seed)
    rows = [np.flatnonzero(fold == k) for k in range(K)]
    learners = [_Learner(f, y, rows, metric, average == "pooled", softness)
                for f in ((fit,) if fit_b is None else (fit, fit_b))]
    pseudo = _gap([a.pseudo for a in learners])
    D = float(np.mean([metric.variance(y[r], pseudo[r]) for r in rows]))
    readings, noise = _read_covariance(learners, rows, size, D, rounds, rng)
    estimate = float(_gap([a.estimate() for a in learners]))
    half, df = _half_width(D, readings, noise, n, level, small_sample, top)
    usual = student.ppf(0.5 + level / 2, NORMAL_DF) * np.sqrt(D / n)

    check, branch = _enough_rows(learners, rows, pseudo, metric, y), "studentized"
    if not check["ok"]:
        branch = "undetermined" if check["effective_rows"] == 0 else "too_few_rows"
        if not force:
            half = float("nan")
        warnings.warn(f"{metric.name}: {check['message']}", RuntimeWarning, stacklevel=2)
    return {
        "metric": metric.name,
        "estimate": estimate,
        "low": float(estimate - half),
        "high": float(estimate + half),
        "half": float(half),
        "conventional_half": float(usual),
        "ratio": float(np.mean(readings) / D) if D > 0 else float("nan"),
        "noise_sd": float(np.sqrt(np.sum(noise)) / rounds / D) if D > 0 else float("nan"),
        "df": float(df),
        "models": sum(a.models for a in learners),
        "branch": branch,
        "fold_values": _gap([a.values for a in learners]),
        "check": check,
    }


def _gap(values):
    """The value of one learner, or the first minus the second."""
    return values[0] if len(values) == 1 else values[0] - values[1]


def _read_covariance(learners, rows, size, D, rounds, rng):
    """Readings of ``C`` and the variances of their noise, one per round, as in ``echo_bar``."""
    K, b = len(rows), len(rows[0])
    readings, noise = [], []
    sign = rng.choice([-1.0, 1.0])
    for k, q in np.resize(rng.permutation(K), 2 * rounds).reshape(-1, 2):
        chosen, weight = _drop(rows, K, k, q, size, rng)
        step, reading = None, (0.0, 0.0)  # of a skipped round: no covariance read, no noise added
        if 0 < chosen.sum() < b:
            change = _gap([a.change(k, weight) for a in learners])
            step = _chase(rows, K, k, q, size, change, sign, D, rng)
        if step is not None:
            change = _gap([a.change(q, step[1]) for a in learners])
            reading = _contrast(change, chosen, step[0], sign, K)
        readings.append(reading[0])
        noise.append(reading[1])
        sign = -sign
    return readings, noise


def _enough_rows(learners, rows, pseudo, metric, y) -> dict:
    """The verdict of :meth:`cvtrace.metrics.Metric.check` for the learner or the difference."""
    centred = np.concatenate([pseudo[r] - pseudo[r].mean() for r in rows])
    if np.abs(centred).max() <= 1e-12 * max(1.0, *(np.abs(a.pseudo).max() for a in learners)):
        centred[:] = 0.0  # equal up to rounding
    found = [metric.counts(y, a.held) for a in learners]
    return _verdict(effective_rows(centred),
                    min(metric.class_rows(y, a.held) for a in learners) / len(rows),
                    {name: min(counts[name] for counts in found) for name in found[0]})
