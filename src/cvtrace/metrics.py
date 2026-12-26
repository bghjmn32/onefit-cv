"""Metrics that are not averages of row-wise losses, in the form that a K-fold interval needs.

The interval for a K-fold average of a metric is built from one number per held-out row, the
*pseudo-loss*: how much the metric of the fold moves, to first order, when the weight of this row
grows.  For the mean of a loss the pseudo-loss is the loss itself.  For the area under the ROC curve
it is the placement value (doi:10.2307/2531595); for F1, R2 and other functions of a
few averages it is the gradient of that function times the row's contribution to the averages.

Every metric is an object with these methods.

``value(y, score)``
    The metric on one fold, equal to the scikit-learn value when all declared classes are present
    (an absent class counts as zero).
``pseudo_losses(y, score)``
    One number per row, with mean zero.  Their variance divided by the number of rows is the usual
    variance of the metric on this fold.
``row_loss(y, score, width=0.0)``
    A function ``r`` of a new score vector.  ``r(new)[i]`` is the pseudo-loss of row ``i`` when only
    its own score changes to ``new[i]`` and everything that describes the rest of the fold (class
    counts, gradients, the scores of the other class) stays as it was in ``score``.  ``r(score)``
    equals ``pseudo_losses(y, score)`` up to a constant.  With ``width > 0`` steps are replaced by a
    normal distribution function of that width, in units of the score.
``variance(y, pseudo)``
    Variance of the pseudo-losses of one fold.  For metrics that average within classes every class
    has its own degrees of freedom, so that for the AUC ``variance / rows`` is the estimate of
    doi:10.2307/2531595 to the last digit.
``check(y, score, folds=1)``
    Whether there are enough informative rows for a normal interval.

Labels are 0/1 (or booleans) for the binary metrics.  ``score`` is a probability or a decision
value; a row is predicted positive if its score is larger than the ``threshold`` of the metric.
Only numpy and scipy are used.
"""

from __future__ import annotations

import copy
from collections.abc import Callable

import numpy as np
from scipy.special import ndtr
from scipy.stats import rankdata

MIN_EFFECTIVE_ROWS = 15.0  # below this the normal approximation is not trusted, see ``check``
MIN_CLASS_ROWS = 10.0  # the same for the rows per fold of a class inside which a metric averages
_CHUNK = 4_000_000  # largest table of score differences formed at a time


def effective_rows(pseudo: np.ndarray) -> float:
    """Number of rows that carry the variance: ``(sum e^2)^2 / sum e^4``.

    It is ``n`` if all pseudo-losses have the same size, and about the number of errors if a few
    rows are errors and all others are right.  Its inverse square root bounds the Lyapunov ratio
    ``sum |e|^3 / (sum e^2)^{3/2}`` of the normal approximation, and its inverse is, up to ``1/n``,
    the squared relative error of the estimated variance.
    """
    square = np.asarray(pseudo, dtype=float) ** 2
    fourth = float(np.sum(square * square))
    return float(np.sum(square)) ** 2 / fourth if fourth > 0 else 0.0


def log_odds(p, n: int) -> np.ndarray:
    """``log(q / (1 - q))`` with ``q = (n p + 1/2) / (n + 1)``, finite also for ``p`` 0 and 1."""
    q = (n * np.clip(np.asarray(p, dtype=float), 0, 1) + 0.5) / (n + 1)
    return np.log(q) - np.log1p(-q)


def _vectors(y, score):
    y, score = np.asarray(y), np.asarray(score, dtype=float)
    if y.ndim != 1 or len(y) == 0 or score.shape[:1] != y.shape:
        raise ValueError("y and score must have one entry per row")
    if not np.isfinite(score).all():
        raise ValueError("scores must be finite")
    return y, score


def _binary(y, score):
    y, score = _vectors(y, score)
    if score.ndim != 1:
        raise ValueError("this metric needs one score per row")
    y = y.astype(float)
    if not np.isin(y, (0.0, 1.0)).all():
        raise ValueError("labels must be 0 and 1; pass y == positive_label")
    return y, score


class Metric:
    """Base class.  ``name`` is the scikit-learn name; larger values are better."""

    name = ""

    def value(self, y, score) -> float:
        """The metric on one fold, equal to scikit-learn over all declared classes (0 if absent)."""
        raise NotImplementedError

    def pseudo_losses(self, y, score) -> np.ndarray:
        """One first-order contribution per row, centred to mean zero."""
        raw = self.row_loss(y, score)(score)
        return raw - raw.mean()

    def row_loss(self, y, score, width: float = 0.0) -> Callable[[np.ndarray], np.ndarray]:
        """Pseudo-loss of every row as a function of its own new score, see the module notes."""
        raise NotImplementedError

    def on_log_odds(self, n: int) -> Metric | None:
        """The metric to use for scores ``log_odds(p, n)`` in place of probabilities ``p``.

        None if the metric is not a matter of ranks and thresholds, or has no steps to smooth.
        Steps are smoothed on this scale because one width in units of the probability is too wide
        for the rows near 0 and 1, where most scores are if a class is rare or the model is sure of
        itself.
        """
        return None

    def variance(self, y, pseudo) -> float:
        """Variance of the pseudo-losses of one fold, or of their differences for two learners."""
        return float(np.var(pseudo, ddof=1))

    def counts(self, y, score) -> dict[str, int]:
        """Counts whose size decides whether the metric is close to normal."""
        return {}

    def class_rows(self, y, score) -> float:
        """Rows in the smallest group inside which the metric averages, ``inf`` if there is none."""
        return float("inf")

    def check(self, y, score, folds: int = 1) -> dict:
        """Whether a normal interval can be trusted for these rows, which come from ``folds`` folds.

        Two things are asked: at least ``MIN_EFFECTIVE_ROWS`` rows that carry the variance, see
        :func:`effective_rows`, and, for metrics that average within classes, at least
        ``MIN_CLASS_ROWS`` rows of every class per fold.  With few rows in a class the variance
        estimate is noisy and correlated with the metric, and ``effective_rows`` is itself computed
        from these rows.  This is a screen for clear cases, not a test.

        Returns ``effective_rows``, ``class_rows`` (per fold), ``counts``, ``ok`` and ``message``.
        """
        return _verdict(effective_rows(self.pseudo_losses(y, score)),
                        self.class_rows(y, score) / folds, self.counts(y, score))

    def __repr__(self):
        return f"<metric {self.name}>"


def _verdict(rows: float, per_fold: float, counts: dict[str, int]) -> dict:
    message = ""
    found = f" ({', '.join(f'{k}: {v}' for k, v in counts.items())})" if counts else ""
    if rows == 0:
        message = "all pseudo-losses are zero: the metric sits at an end of its range"
    elif rows < MIN_EFFECTIVE_ROWS:
        message = (f"only about {rows:.0f} rows carry the variance{found}; below "
                   f"{MIN_EFFECTIVE_ROWS:.0f} a normal interval is too short too often")
    elif per_fold < MIN_CLASS_ROWS:
        message = (f"only {per_fold:.1f} rows per fold in the smallest class{found}; below "
                   f"{MIN_CLASS_ROWS:.0f} a normal interval is too short too often")
    return {"effective_rows": rows, "class_rows": per_fold, "counts": counts, "ok": not message,
            "message": message}


def _variance_within_classes(y, pseudo):
    total = 0.0
    for c in (0, 1):
        e = pseudo[np.asarray(y) == c]
        if len(e) > 1:
            total += len(e) / (len(e) - 1) * float(np.sum((e - e.mean()) ** 2))
    return total / len(pseudo)


# --------------------------------------------------------------------------------------------------
# Functions of averages: accuracy, F1, balanced accuracy, precision, recall, MCC, R2, RMSE, ...
# --------------------------------------------------------------------------------------------------


class MeansMetric(Metric):
    """``phi(average of components(y, score))`` for a smooth ``phi``."""

    def components(self, y, score, width: float = 0.0) -> np.ndarray:
        """Array of shape (rows, q)."""
        raise NotImplementedError

    def phi(self, m: np.ndarray) -> float:
        """The metric as a function of the column means ``m`` of the components."""
        raise NotImplementedError

    def gradient(self, m: np.ndarray) -> np.ndarray:
        """Gradient of ``phi`` at ``m``; the pseudo-loss of a row is its components times it."""
        raise NotImplementedError

    def _parse(self, y, score):
        return _vectors(y, score)

    def value(self, y, score) -> float:
        y, score = self._parse(y, score)
        return float(self.phi(self.components(y, score).mean(axis=0)))

    def row_loss(self, y, score, width: float = 0.0):
        y, score = self._parse(y, score)
        slope = self.gradient(self.components(y, score).mean(axis=0))
        return lambda new: self.components(y, np.asarray(new, dtype=float), width) @ slope


class _Confusion(MeansMetric):
    """Metrics of the shares ``(tp, fp, fn, tn)`` at a threshold; undefined ratios count as 0."""

    uses = ("tp", "fp", "fn", "tn")

    def __init__(self, threshold: float = 0.5):
        self.threshold = float(threshold)

    def on_log_odds(self, n):
        if not 0 <= self.threshold <= 1:
            return None
        moved = copy.copy(self)
        moved.threshold = float(log_odds(self.threshold, n))
        return moved

    def _parse(self, y, score):
        return _binary(y, score)

    def components(self, y, score, width: float = 0.0):
        s = score - self.threshold
        hit = (s > 0).astype(float) if width <= 0 else ndtr(s / width)
        return np.stack([y * hit, (1 - y) * hit, y * (1 - hit), (1 - y) * (1 - hit)], axis=1)

    def counts(self, y, score):
        y, score = _binary(y, score)
        total = self.components(y, score).sum(axis=0)
        found = dict(zip(("tp", "fp", "fn", "tn"), total.astype(int).tolist(), strict=True))
        return {k: found[k] for k in self.uses}


class Accuracy(_Confusion):
    """Share of rows on the right side of the threshold, ``tp + tn``."""

    name = "accuracy"

    def phi(self, m):
        return m[0] + m[3]

    def gradient(self, m):
        return np.array([1.0, 0.0, 0.0, 1.0])


class FBeta(_Confusion):
    """``(1 + beta^2) tp / ((1 + beta^2) tp + beta^2 fn + fp)``; ``beta = 1`` is F1."""

    uses = ("tp", "fp", "fn")

    def __init__(self, beta: float = 1.0, threshold: float = 0.5):
        super().__init__(threshold)
        self.beta = float(beta)
        self.name = "f1" if beta == 1 else f"f{beta:g}"

    def _denominator(self, m):
        b2 = self.beta**2
        return (1 + b2) * m[0] + b2 * m[2] + m[1]

    def phi(self, m):
        d = self._denominator(m)
        return (1 + self.beta**2) * m[0] / d if d > 0 else 0.0

    def gradient(self, m):
        b2, d = self.beta**2, self._denominator(m)
        if d == 0:
            return np.zeros(4)
        return (1 + b2) * np.array([b2 * m[2] + m[1], -m[0], -b2 * m[0], 0.0]) / d**2


class Precision(_Confusion):
    """``tp / (tp + fp)``, the share of predicted positives that are positive."""

    name = "precision"
    uses = ("tp", "fp")

    def class_rows(self, y, score):
        return float(np.sum(np.asarray(score) > self.threshold))

    def phi(self, m):
        return m[0] / (m[0] + m[1]) if m[0] + m[1] > 0 else 0.0

    def gradient(self, m):
        d = m[0] + m[1]
        return np.array([m[1], -m[0], 0.0, 0.0]) / d**2 if d > 0 else np.zeros(4)


class Recall(_Confusion):
    """``tp / (tp + fn)``, an average within class 1."""

    name = "recall"
    uses = ("tp", "fn")

    def class_rows(self, y, score):
        return float(np.sum(np.asarray(y) == 1))

    def variance(self, y, pseudo):
        return _variance_within_classes(y, pseudo)

    def phi(self, m):
        return m[0] / (m[0] + m[2]) if m[0] + m[2] > 0 else 0.0

    def gradient(self, m):
        d = m[0] + m[2]
        return np.array([m[2], 0.0, -m[0], 0.0]) / d**2 if d > 0 else np.zeros(4)


class Specificity(_Confusion):
    """``tn / (tn + fp)``, an average within class 0."""

    name = "specificity"
    uses = ("fp", "tn")

    def class_rows(self, y, score):
        return float(np.sum(np.asarray(y) == 0))

    def variance(self, y, pseudo):
        return _variance_within_classes(y, pseudo)

    def phi(self, m):
        return m[3] / (m[1] + m[3]) if m[1] + m[3] > 0 else 0.0

    def gradient(self, m):
        d = m[1] + m[3]
        return np.array([0.0, -m[3], 0.0, m[1]]) / d**2 if d > 0 else np.zeros(4)


class BalancedAccuracy(_Confusion):
    """Mean of recall and specificity; both classes must occur in every fold."""

    name = "balanced_accuracy"

    def _parse(self, y, score):
        y, score = _binary(y, score)
        if y.min() == y.max():
            raise ValueError("balanced accuracy needs both classes in every fold")
        return y, score

    def class_rows(self, y, score):
        return float(min(np.sum(np.asarray(y) == c) for c in (0, 1)))

    def variance(self, y, pseudo):
        return _variance_within_classes(y, pseudo)

    def phi(self, m):
        return (m[0] / (m[0] + m[2]) + m[3] / (m[1] + m[3])) / 2

    def gradient(self, m):
        s, v = m[0] + m[2], m[1] + m[3]
        return np.array([m[2] / s**2, -m[3] / v**2, -m[0] / s**2, m[1] / v**2]) / 2


class MatthewsCorrelation(_Confusion):
    """``(tp tn - fp fn) / sqrt((tp + fp)(tp + fn)(tn + fp)(tn + fn))``, 0 if a margin is empty."""

    name = "matthews_corrcoef"

    def _parts(self, m):
        a, b, c, e = m[0] + m[1], m[0] + m[2], m[3] + m[1], m[3] + m[2]
        return m[0] * m[3] - m[1] * m[2], a, b, c, e

    def phi(self, m):
        top, a, b, c, e = self._parts(m)
        return top / np.sqrt(a * b * c * e) if min(a, b, c, e) > 0 else 0.0

    def gradient(self, m):
        top, a, b, c, e = self._parts(m)
        if min(a, b, c, e) <= 0:
            return np.zeros(4)
        root = np.sqrt(a * b * c * e)
        half = top / root / 2
        return np.array([
            m[3] / root - half * (1 / a + 1 / b), -m[2] / root - half * (1 / a + 1 / c),
            -m[1] / root - half * (1 / b + 1 / e), m[0] / root - half * (1 / c + 1 / e)])


class _RowMean(MeansMetric):
    """Average of ``row(y, score)``; the plain case."""

    def row(self, y, score):
        """Score of every row."""
        raise NotImplementedError

    def components(self, y, score, width: float = 0.0):
        return self.row(y, score)[:, None]

    def phi(self, m):
        return m[0]

    def gradient(self, m):
        return np.ones(1)


class NegLogLoss(_RowMean):
    """Minus the log loss of the probability of class 1, clipped as in scikit-learn."""

    name = "neg_log_loss"

    def _parse(self, y, score):
        return _binary(y, score)

    def row(self, y, score):
        tiny = np.finfo(float).eps
        p = np.clip(score, tiny, 1 - tiny)
        return y * np.log(p) + (1 - y) * np.log1p(-p)


class NegBrier(_RowMean):
    """Minus the mean of ``(p - y)^2`` for the probability ``p`` of class 1."""

    name = "neg_brier_score"

    def _parse(self, y, score):
        return _binary(y, score)

    def row(self, y, score):
        return -((score - y) ** 2)


class NegMeanSquaredError(_RowMean):
    """Minus the mean of ``(y - f)^2``."""

    name = "neg_mean_squared_error"

    def row(self, y, score):
        return -((np.asarray(y, dtype=float) - score) ** 2)


class NegMeanAbsoluteError(_RowMean):
    """Minus the mean of ``|y - f|``."""

    name = "neg_mean_absolute_error"

    def row(self, y, score):
        return -np.abs(np.asarray(y, dtype=float) - score)


class NegRootMeanSquaredError(MeansMetric):
    """Minus the square root of the mean of ``(y - f)^2``."""

    name = "neg_root_mean_squared_error"

    def components(self, y, score, width: float = 0.0):
        return ((np.asarray(y, dtype=float) - score) ** 2)[:, None]

    def phi(self, m):
        return -np.sqrt(m[0])

    def gradient(self, m):
        return np.array([-0.5 / np.sqrt(m[0]) if m[0] > 0 else 0.0])


class R2(MeansMetric):
    """``1 - sum (y - f)^2 / sum (y - mean of y in the fold)^2``."""

    name = "r2"

    def _parse(self, y, score):
        y, score = _vectors(y, score)
        y = y.astype(float)
        if np.ptp(y) == 0:
            raise ValueError("R2 needs at least two different responses in every fold")
        return y, score

    def components(self, y, score, width: float = 0.0):
        return np.stack([(y - score) ** 2, y, y * y], axis=1)

    def value(self, y, score):
        y, score = self._parse(y, score)
        return float(1 - np.sum((y - score) ** 2) / np.sum((y - y.mean()) ** 2))

    def phi(self, m):
        return 1 - m[0] / (m[2] - m[1] ** 2)

    def gradient(self, m):
        spread = m[2] - m[1] ** 2
        ratio = m[0] / spread
        return np.array([-1.0, -2 * m[1] * ratio, ratio]) / spread

    def row_loss(self, y, score, width: float = 0.0):
        y, score = self._parse(y, score)
        spread = np.mean((y - y.mean()) ** 2)
        ratio = np.mean((y - score) ** 2) / spread
        fixed = ratio * (y - y.mean()) ** 2 / spread
        return lambda new: fixed - (y - np.asarray(new, dtype=float)) ** 2 / spread


class PearsonCorrelation(MeansMetric):
    """Correlation of responses and predictions in the fold.

    With standardised ``a`` and ``c`` the pseudo-loss of a row is ``a c - rho (a^2 + c^2) / 2``,
    the influence function of the sample correlation.
    """

    name = "pearson"

    def components(self, y, score, width: float = 0.0):
        y = np.asarray(y, dtype=float)
        return np.stack([y, score, y * y, score * score, y * score], axis=1)

    def _moments(self, y, score):
        y, score = _vectors(y, score)
        y = y.astype(float)
        a, c = y - y.mean(), score - score.mean()
        sa, sc = np.sqrt(np.mean(a * a)), np.sqrt(np.mean(c * c))
        if sa == 0 or sc == 0:
            raise ValueError("the correlation needs responses and predictions that vary")
        return a / sa, score.mean(), sc, float(np.mean(a * c) / (sa * sc))

    def value(self, y, score):
        return self._moments(y, score)[3]

    def row_loss(self, y, score, width: float = 0.0):
        a, centre, scale, rho = self._moments(y, score)

        def loss(new):
            c = (np.asarray(new, dtype=float) - centre) / scale
            return a * c - rho * (a * a + c * c) / 2

        return loss


class _ByClass(MeansMetric):
    """Average over classes of a confusion metric of ``class c against the rest``.

    ``y`` holds labels ``0 .. C-1``; ``score`` is ``(rows, C)`` with the largest entry as
    prediction, or a vector of predicted labels.
    """

    def __init__(self, classes: int, name: str, part: type[_Confusion]):
        self.classes, self.name, self.part = int(classes), name, part(threshold=0.5)

    def _tables(self, y, score):
        label = score.argmax(axis=1) if score.ndim == 2 else score
        for c in range(self.classes):
            yield (y == c).astype(float), (label == c).astype(float)

    def value(self, y, score):
        y, score = _vectors(y, score)
        return float(np.mean([self.part.value(a, s) for a, s in self._tables(y, score)]))

    def row_loss(self, y, score, width: float = 0.0):
        y, score = _vectors(y, score)
        parts = [self.part.row_loss(a, s) for a, s in self._tables(y, score)]

        def loss(new):
            tables = self._tables(y, np.asarray(new, dtype=float))
            return np.mean([r(s) for r, (_, s) in zip(parts, tables, strict=True)], axis=0)

        return loss

    def class_rows(self, y, score):
        return float(min(np.sum(np.asarray(y) == c) for c in range(self.classes)))


def macro_f1(classes: int) -> Metric:
    """Macro-averaged F1 over ``classes`` labels ``0 .. classes-1`` (0 for an absent class)."""
    return _ByClass(classes, "f1_macro", FBeta)


def macro_recall(classes: int) -> Metric:
    """Average recall over ``classes`` labels ``0 .. classes-1`` (0 for an absent class)."""
    return _ByClass(classes, "balanced_accuracy", Recall)


# --------------------------------------------------------------------------------------------------
# Rank metrics
# --------------------------------------------------------------------------------------------------


def _two_classes(y, score, what):
    y, score = _binary(y, score)
    if y.min() == y.max():
        raise ValueError(f"{what} needs both classes in every fold; use stratified folds")
    return y == 1, score


def _share_below(sample, width):
    """``v -> average over the sample of 1(s < v) + 1(s = v)/2``, smoothed if ``width > 0``."""
    ordered = np.sort(sample)
    size = len(ordered)

    def share(v):
        if width <= 0:
            return (np.searchsorted(ordered, v, "left") + np.searchsorted(ordered, v, "right")) / (
                2.0 * size)
        step = max(1, _CHUNK // size)
        return np.concatenate([ndtr((v[i:i + step, None] - ordered) / width).mean(axis=1)
                               for i in range(0, len(v), step)]) if len(v) else np.empty(0)

    return share


class ROCAUC(Metric):
    """Area under the ROC curve; ties count one half.

    Pseudo-loss of a positive row: ``(share of negatives below it - AUC) / share of positives``; of
    a negative row: ``(share of positives above it - AUC) / share of negatives``.  ``variance`` over
    the number of rows is the estimate of doi:10.2307/2531595.
    """

    name = "roc_auc"

    def on_log_odds(self, n):
        return self

    def value(self, y, score):
        positive, score = _two_classes(y, score, "the AUC")
        above = rankdata(score)[positive].sum() - positive.sum() * (positive.sum() + 1) / 2
        return float(above / (positive.sum() * (~positive).sum()))

    def row_loss(self, y, score, width: float = 0.0):
        positive, score = _two_classes(y, score, "the AUC")
        share = positive.mean()
        below = _share_below(score[~positive], width)  # negatives below a positive row
        above = _share_below(-score[positive], width)  # positives above a negative row
        auc = self.value(positive, score)

        def loss(new):
            new = np.asarray(new, dtype=float)
            out = np.empty(len(new))
            out[positive] = (below(new[positive]) - auc) / share
            out[~positive] = (above(-new[~positive]) - auc) / (1 - share)
            return out

        return loss

    def counts(self, y, score):
        positive, _ = _two_classes(y, score, "the AUC")
        return {"positives": int(positive.sum()), "negatives": int((~positive).sum())}

    def class_rows(self, y, score):
        return float(min(self.counts(y, score).values()))

    def variance(self, y, pseudo):
        return _variance_within_classes(y, pseudo)


class AveragePrecision(Metric):
    """Area under the precision-recall curve, summed as in scikit-learn.

    The pseudo-loss is the influence function of ``E[precision at the score of a positive row]``.
    """

    name = "average_precision"

    def value(self, y, score):
        positive, score = _two_classes(y, score, "average precision")
        return float(self._curve(positive, score)[1].mean())

    @staticmethod
    def _curve(positive, score):
        """At every positive row: score, precision, and shares of positives and negatives above."""
        at = score[positive]
        up, down = np.sort(-at), np.sort(-score[~positive])
        a = np.searchsorted(up, -at, "right") / len(score)
        b = np.searchsorted(down, -at, "right") / len(score)
        return at, a / (a + b), a, b

    def row_loss(self, y, score, width: float = 0.0):
        positive, score = _two_classes(y, score, "average precision")
        size, share = len(score), positive.mean()
        at, precision, a, b = self._curve(positive, score)
        order = np.argsort(at, kind="stable")
        ordered = at[order]
        # A row with a higher score than a positive row adds to a or b there, so it moves the
        # precision a / (a + b) by the derivative b / (a + b)^2 or -a / (a + b)^2.
        gain = np.r_[0.0, np.cumsum((b / (a + b) ** 2)[order])] / len(at)
        cost = np.r_[0.0, np.cumsum((a / (a + b) ** 2)[order])] / len(at)
        up, down = np.sort(-at), np.sort(-score[~positive])
        average = precision.mean()

        def loss(new):
            new = np.asarray(new, dtype=float)
            out = np.empty(len(new))
            own = new[positive]
            # the row itself counts once, at its new score
            a_new = (np.searchsorted(up, -own, "right") + (at < own)) / size
            b_new = np.searchsorted(down, -own, "right") / size
            out[positive] = ((a_new / (a_new + b_new) - average) / share
                             + gain[np.searchsorted(ordered, own, "right")])
            out[~positive] = -cost[np.searchsorted(ordered, new[~positive], "right")]
            return out

        return loss

    def counts(self, y, score):
        positive, _ = _two_classes(y, score, "average precision")
        return {"positives": int(positive.sum()), "negatives": int((~positive).sum())}

    def class_rows(self, y, score):
        return float(min(self.counts(y, score).values()))

    def variance(self, y, pseudo):
        return _variance_within_classes(y, pseudo)


METRICS: dict[str, Metric] = {
    m.name: m for m in (
        Accuracy(), BalancedAccuracy(), FBeta(), Precision(), Recall(), Specificity(),
        MatthewsCorrelation(), ROCAUC(), AveragePrecision(), NegLogLoss(), NegBrier(), R2(),
        NegMeanSquaredError(), NegRootMeanSquaredError(), NegMeanAbsoluteError(),
        PearsonCorrelation())
}


def get_metric(metric: str | Metric) -> Metric:
    """Metric object for a scikit-learn scorer name, or the object itself."""
    if isinstance(metric, Metric):
        return metric
    if metric not in METRICS:
        raise ValueError(f"unknown metric {metric!r}; known: {', '.join(sorted(METRICS))}")
    return METRICS[metric]
