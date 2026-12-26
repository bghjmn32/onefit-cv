"""Interval for one error rate, or for the difference of two, when few rows are informative.

The usual interval is ``diff +/- z * sqrt((within + cross) / n)``.  When two classifiers differ on a
handful of rows, ``within`` is close to zero and that interval collapses.
"""

from __future__ import annotations

import numpy as np
from scipy.stats import beta, norm

from ._checks import check_count
from .core import mu_bound


def paired_score_interval(
    loss_a,
    loss_b=None,
    folds=None,
    cross: float = 0.0,
    alpha: float = 0.05,
    comparisons: int = 1,
) -> tuple[float, float, dict[str, float | int]]:
    """Interval for ``risk(a) - risk(b)`` under 0-1 loss, or for ``risk(a)`` without ``loss_b``.

    Both risks are averages over the K fold models.  Two exact binomial limits bound the interval
    from below.  Its half-width is at least ``1 - tail**(1/n)``, the exact bound when no row
    disagrees.  The end that points away from zero is at least as far out as the Clopper-Pearson
    bound for ``|net|`` successes in ``n`` trials, where ``net`` is the number of rows that only
    ``a`` gets wrong minus the number that only ``b`` gets wrong.  There is nothing to tune, and
    with many disagreements the result is the usual interval.

    The two limits are exact for independent losses with a common error rate.  Across the folds of
    a cross-validation run they are a safeguard, not a finite-sample theorem; :class:`ZeroBridge`
    has the unconditional certificate.

    Parameters
    ----------
    loss_a, loss_b
        0-1 losses of length ``n``; every row is scored by the model that did not train on it.
    folds
        Fold label of every row; folds of equal size.
    cross
        Estimate of the covariance between folds for ``loss_a - loss_b``, on the scale of the
        variance of one row, such as ``C`` of a paired result.  It is clipped to
        ``[0, mu_bound(K, b) * within]``, and set to the upper limit if it is not finite.
    alpha
        One minus the confidence level.
    comparisons
        Bonferroni count, for example 28 for all pairs of eight models.

    Returns
    -------
    low, high, info
        ``info`` has ``diff``, ``disagreements`` (rows on which the losses differ), ``within``,
        ``cross`` after clipping, and ``plain_half_width``, the usual half-width.

    Examples
    --------
    Model a is wrong in ten rows and model b in four others of 200:

    >>> import numpy as np
    >>> from cvtrace import paired_score_interval
    >>> row = np.arange(200)
    >>> low, high, _ = paired_score_interval(row % 20 == 0, row % 50 == 1, np.arange(200) % 5)
    >>> low < 10 / 200 - 4 / 200 < high
    True
    """
    first = np.asarray(loss_a, dtype=float)
    second = np.zeros_like(first) if loss_b is None else np.asarray(loss_b, dtype=float)
    if folds is None:
        raise ValueError("folds is required: one fold label per row")
    folds = np.asarray(folds)
    if first.ndim != 1 or second.shape != first.shape or folds.shape != first.shape:
        raise ValueError("losses and folds must be vectors of one length")
    if not (np.isin(first, (0.0, 1.0)).all() and np.isin(second, (0.0, 1.0)).all()):
        raise ValueError("losses must be 0 or 1")
    labels, count = np.unique(folds, return_counts=True)
    if len(labels) < 2 or count.min() != count.max() or count[0] < 2:
        raise ValueError("need at least two folds of equal size, with at least two rows each")
    if not 0 < alpha < 1:
        raise ValueError("alpha must lie strictly between 0 and 1")
    comparisons = check_count("comparisons", comparisons)

    d = first - second
    n, net, tail = len(d), int(round(d.sum())), alpha / comparisons / 2
    within = float(np.mean([d[folds == k].var(ddof=1) for k in labels]))
    cap = mu_bound(len(labels), int(count[0])) * within
    cross = min(max(float(cross), 0.0), cap) if np.isfinite(cross) else cap
    plain = float(norm.isf(tail) * np.sqrt((within + cross) / n))
    half = max(plain, 1 - tail ** (1 / n))  # exact bound without any disagreement
    k = abs(net)
    exact = 1.0 if k == n else float(beta.ppf(1 - tail, k + 1, n - k))  # Clopper-Pearson, k of n
    low, high = net / n - half, net / n + half
    if net >= 0:
        high = max(high, exact)
    if net <= 0:
        low = min(low, -exact)
    low, high = max(low, 0.0 if loss_b is None else -1.0), min(high, 1.0)
    return float(low), float(high), {
        "diff": net / n,
        "disagreements": int(np.abs(d).sum()),
        "within": within,
        "cross": cross,
        "plain_half_width": plain,
    }
