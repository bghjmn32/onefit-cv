"""Every interval of the comparison, from the few numbers that are stored for a run.

``N`` rows are split into ``K`` folds.  ``d`` is the loss of the first learner minus that of the
second one on a row, from the two models that were trained without its fold.  An interval is a
centre plus and minus a half length.
"""

from __future__ import annotations

from math import sqrt

import numpy as np
from scipy.stats import norm
from scipy.stats import t as student

from cvtrace import mu_limit
from cvtrace.onefit import ONEFIT_CRITICAL
from cvtrace.swap import swap_envelope

Z = norm.ppf(0.975)

#: name -> fits of each learner beyond the ``K`` of the cross-validation
AROUND_THE_MEAN = {"conventional": 0, "one more fit": 1, "envelope read-out": 1,
                   "fixed inflation": 0, "guaranteed inflation": 0}


def around_the_mean(within, reading, rows: int, folds: int) -> dict[str, np.ndarray]:
    """Half lengths of the five intervals that are centred at the mean of ``d``.

    Parameters
    ----------
    within
        ``D``, the variance of ``d`` within a fold, averaged over the folds.
    reading
        ``K G``.  ``G`` is half the variance of the change of ``d`` over the rows that an old fold
        and the new one share, averaged over the old folds.  It takes one more fit of each learner.

    Returns
    -------
    dict
        - ``conventional``: ``1.96 sqrt(D / N)``.
        - ``one more fit``: ``2.05 sqrt((D + K G) / N)``, as :func:`cvtrace.onefit_bar`.
        - ``envelope read-out``: ``2.05 sqrt(D (1 + E) / N)`` from the same fits, where ``E`` is
          ``swap_envelope(1 - G / D, K, N / K)``, as ``onefit_bar(..., method="envelope")``.
        - ``fixed inflation``: the conventional one times ``sqrt(1 + K / (K - 1))``, the correction
          (doi:10.1023/A:1024068626366) for the ``K`` folds of one cross-validation.
        - ``guaranteed inflation``: the conventional one times ``sqrt(1 + mu_K)``, to three decimals
          1.639 for five folds and 2.123 for ten.  This is proved to be enough on average for every
          learner that does not care about the order of its training rows.
    """
    D, K = np.maximum(within, 0), folds
    alike = 1 - np.asarray(reading) / K / np.where(D > 0, D, 1)
    usual = np.sqrt(D / rows)
    return {
        "conventional": Z * usual,
        "one more fit": ONEFIT_CRITICAL * np.sqrt(np.maximum(D + reading, 0) / rows),
        "envelope read-out":
            ONEFIT_CRITICAL * np.sqrt(D * (1 + swap_envelope(alike, K, rows // K)) / rows),
        "fixed inflation": 1.96 * sqrt(1 + K / (K - 1)) * usual,
        "guaranteed inflation": 1.96 * round(sqrt(1 + mu_limit(K)), 3) * usual,
    }


def two_intervals(within_a, within_b, rows: int) -> np.ndarray:
    """Half length from an interval at level 97.5% for each learner, the ends subtracted."""
    return norm.ppf(1 - 0.05 / 4) * (np.sqrt(within_a) + np.sqrt(within_b)) / sqrt(rows)


def repeated(mean, variance, folds: int, rounds: int = 10):
    """Centre and half length of repeated cross-validation with the corrected t interval.

    ``mean`` and ``variance`` are those of the ``rounds * folds`` means of ``d`` over a fold.  See
    doi:10.1007/978-3-540-24775-3_3, with the correction of doi:10.1023/A:1024068626366.
    """
    m = rounds * folds
    return mean, student.ppf(0.975, m - 1) * np.sqrt((1 / m + 1 / (folds - 1)) * variance)


def nested(mean, spread, mse, cv, rows: int, folds: int):
    """Centre and half length of nested cross-validation, arXiv:2104.00673.

    ``mean`` and ``spread`` are the mean and the standard deviation of ``d`` over the rows held out
    by the inner folds, ``mse`` is the estimated mean squared error, which can be negative, and
    ``cv`` the mean of ``d`` in ordinary cross-validation, which corrects the bias.
    """
    ratio = np.sqrt(np.maximum(mse, 0)) / (spread / sqrt(rows - rows // folds))
    centre = mean - (1 + ((folds - 2) / folds) ** 1.5) * (mean - cv)
    return centre, Z * spread / sqrt(rows) * np.clip(ratio, 1, sqrt(folds))
