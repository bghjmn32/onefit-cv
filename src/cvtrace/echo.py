"""Error bar for K-fold cross-validation from two extra fold models per round, for any learner.

No gradients, no checkpoints and no deletion formula are needed.  One round has three steps:

1. leave a few rows ``G`` of fold ``q`` out of the model of fold ``k`` and measure how the losses of
   the rows of fold ``k`` change;
2. leave rows ``H`` of fold ``k`` out of the model of fold ``q``, chosen with a larger probability
   where step 1 found a larger change;
3. compare how the losses of ``G`` and of the other rows of fold ``q`` change.

The comparison is a noisy reading of the covariance between folds, ``C``.  It is unbiased when
deletions act additively on the losses.

A round is skipped if ``G`` is empty or the whole fold, or if all probabilities of step 2 are zero.
The second case needs ``D = 0`` and losses that all moved alike in step 1.  A skipped round counts
as the reading 0 with noise variance 0.  If every round is skipped, the variance is ``D / n``, that
of the usual interval.
"""

from __future__ import annotations

import warnings
from collections.abc import Callable

import numpy as np
from scipy.stats import t as student

from ._checks import check_bool, check_count, check_folds, check_level, check_squares, is_boolean
from .bridge import ZeroBridge

NORMAL_DF = 1e9  # degrees of freedom at which Student's t is used as the normal distribution


def _drop(rows, K, k, q, size, rng):
    """Step 1: training weights of fold ``k`` without a random subset ``G`` of fold ``q``."""
    b = len(rows[q])
    chosen = rng.random(b) < size / b
    weight = np.ones(K * b)
    weight[rows[k]] = 0
    weight[rows[q][chosen]] = 0
    return chosen, weight


def _chase(rows, K, k, q, size, change, sign, D, rng, smooth=0.1, cap=0.9):
    """Step 2: training weights of fold ``q`` without a subset ``H`` of fold ``k``.

    Rows whose loss changed most in the direction ``sign`` are the most likely members of ``H``, and
    no probability exceeds ``cap``.  Returns the scale of the probabilities and the weights, or None
    if there is nothing to draw from, which is decided before anything is divided.
    """
    b = len(rows[k])
    change = change - change.mean()
    floor = smooth * np.sqrt(size * D / b)
    p = np.maximum(np.sqrt(change * change + floor * floor) + sign * change, 0) / 2
    if not np.any(p):  # all zero: the scale min(size / sum(p), cap / max(p)) does not exist
        return None
    with np.errstate(over="ignore"):
        scale = min(size / p.sum(), cap / p.max())
    if not np.isfinite(scale):  # so close to zero that the scale overflows
        return None
    weight = np.ones(K * b)
    weight[rows[q]] = 0
    weight[rows[k][rng.random(b) < scale * p]] = 0
    return scale, weight


def _contrast(change, chosen, scale, sign, K):
    """Step 3: one reading of ``C`` and the variance of its noise, from the losses of fold ``q``."""
    b = len(change)
    factor = 2 * (K - 1) / scale * b / (b - 1)
    inside, outside = change[chosen], change[~chosen]

    def squared_error(x):
        return (x if len(x) > 1 else change).var(ddof=1) / len(x)

    reading = sign * factor * (inside.mean() - outside.mean())
    return reading, factor * factor * (squared_error(inside) + squared_error(outside))


def _half_width(D, readings, noise, n, level, small_sample, top):
    """Half-width, and the degrees of freedom that the noise of the readings leaves."""
    normal = student.ppf(0.5 + level / 2, NORMAL_DF)
    with np.errstate(over="ignore"):  # D may be zero, and the ratio is clipped
        variance = D * np.clip(1 + np.mean(readings) / max(D, 1e-300), 1, top)
    mean_noise = np.sum(noise) / len(noise) ** 2
    df = max(2 * variance * variance / mean_noise, 2.0) if mean_noise > 0 else NORMAL_DF
    df = min(df, NORMAL_DF)
    critical = student.ppf(0.5 + level / 2, df) if small_sample else normal
    return min(critical * np.sqrt(variance / n), normal * np.sqrt(top * D / n)), df


def echo_bar(
    fit: Callable[[np.ndarray], np.ndarray],
    fold,
    rounds: int = 1,
    size: int | None = None,
    level: float = 0.95,
    small_sample: bool = True,
    seed: int = 0,
    limit: float | None = None,
    loss_bounds: tuple[float, float] | None = None,
) -> dict[str, float | int | str]:
    """Interval for the average risk of the K fold models, from ``2 * rounds`` extra models.

    Parameters
    ----------
    fit
        ``fit(w)`` trains on the rows with ``w[i] == 1`` and returns the evaluation loss of that
        model at every row, shape ``(n,)``.  ``w`` holds zeros and ones.  Keep the seed, the batches
        and the starting value the same in every call, and refit everything that is learned from the
        data, such as scaling or a tuning parameter.
    fold
        Fold of every row: labels ``0 .. K-1``, folds of equal size.
    rounds
        Number of readings; each trains two extra models, on two folds of its own while they last.
    size
        Expected number of rows removed at a time.  Default ``ceil(sqrt(n))``, at most half a fold.
    level
        Confidence level.
    small_sample
        Use Student's t with the degrees of freedom that the noise of the readings leaves.  With
        ``False`` the critical value is the normal one.
    seed
        Seed for the choice of the folds and of the removed rows.
    limit
        Largest total variance ``D + C`` allowed, in units of ``D``.  The default ``K`` holds for
        every learner and every split.  ``1 + mu_bound(K, n // K)`` gives shorter intervals; it
        holds for every learner if the rows were assigned to the folds at random, and for a learner
        that treats all training rows alike with any split.
    loss_bounds
        Known range ``(lo, hi)`` of the loss, ``(0, 1)`` for a 0-1 loss; a ``fit`` that returns
        booleans needs no declaration.  If all held-out losses equal ``lo``, or all equal ``hi``, or
        so few differ that ``n D <= a_n (hi - lo)**2``, the interval is the certificate of
        :class:`cvtrace.ZeroBridge`, as in :func:`cvtrace.cv_trace`.  Losses outside are an error.

    Returns
    -------
    dict
        ``estimate``, ``low``, ``high``, ``half`` (half the length) and ``conventional_half``
        (half-width without the covariance); ``ratio``, the reading of ``C / D``, before truncation;
        ``noise_sd``, the standard error of that ratio; ``df``; ``models``, the number of calls of
        ``fit``; and ``branch``, which is ``"studentized"``, ``"zero_bridge"`` for the certificate,
        or ``"undetermined"``.  The last one comes with a warning.  It means that ``D = 0`` and the
        range of the loss is not known, so that the width zero says nothing.
        With ``noise_sd`` below 0.6 the interval is close to its ideal length.  Above 2 the learner
        reacts too erratically to a few rows, the reading is mostly noise and the interval is long.

    Examples
    --------
    >>> import numpy as np
    >>> from sklearn.datasets import load_diabetes
    >>> from sklearn.linear_model import Lasso
    >>> from cvtrace import echo_bar, mu_bound
    >>> X, y = load_diabetes(return_X_y=True)
    >>> X, y, fold = X[:440], y[:440], np.arange(440) % 5
    >>> def fit(w):
    ...     return (y - Lasso(0.1).fit(X[w > 0], y[w > 0]).predict(X)) ** 2
    >>> bar = echo_bar(fit, fold, limit=1 + mu_bound(5, 88))
    >>> bar["models"], bar["low"] < bar["estimate"] < bar["high"]
    (7, True)
    """
    fold, K, b = check_folds(fold)
    n = K * b
    rounds = check_count("rounds", rounds)
    size = int(np.ceil(np.sqrt(n))) if size is None else check_count("size", size)
    size = min(size, b // 2)
    small_sample = check_bool("small_sample", small_sample)
    level = check_level(level)
    top = float(K if limit is None else limit)
    if not (np.isfinite(top) and top >= 1):
        raise ValueError("limit must be a finite number, at least 1")
    bridge = None if loss_bounds is None else ZeroBridge(loss_bounds, level)
    boolean = []

    def losses(weight):
        value = np.asarray(fit(weight))
        boolean.append(is_boolean(value))
        value = np.asarray(value, dtype=float)
        if value.shape != (n,) or not np.isfinite(value).all():
            raise ValueError("fit(w) must return one finite loss per row, also for rows with w = 0")
        return value

    rng = np.random.default_rng(seed)
    rows = [np.flatnonzero(fold == k) for k in range(K)]
    held_out = np.empty(n)
    for k in range(K):  # ordinary cross-validation
        held_out[rows[k]] = losses((fold != k).astype(float))[rows[k]]
    D = float(np.mean([held_out[r].var(ddof=1) for r in rows]))
    check_squares(D)
    if bridge is None and all(boolean):
        bridge = ZeroBridge((0.0, 1.0), level)
    # The noise is a fourth power of the losses and could leave the range of the numbers.  Losses in
    # units of a power of two near their standard deviation prevent it and change no digit.
    unit = 2.0 ** (np.frexp(D)[1] // 2)
    spread = D / unit**2

    readings, noise, models = [], [], K
    sign = rng.choice([-1.0, 1.0])
    for k, q in np.resize(rng.permutation(K), 2 * rounds).reshape(-1, 2):
        chosen, weight = _drop(rows, K, k, q, size, rng)
        step = None
        if 0 < chosen.sum() < b:
            change = (held_out[rows[k]] - losses(weight)[rows[k]]) / unit
            models += 1
            step = _chase(rows, K, k, q, size, change, sign, spread, rng)
        reading = (0.0, 0.0)  # of a skipped round: no covariance read, no noise added
        if step is not None:
            change = (held_out[rows[q]] - losses(step[1])[rows[q]]) / unit
            models += 1
            reading = _contrast(change, chosen, step[0], sign, K)
        readings.append(reading[0])
        noise.append(reading[1])
        sign = -sign

    estimate = float(held_out.mean())
    half, df = _half_width(spread, readings, noise, n, level, small_sample, top)
    half *= unit
    usual = student.ppf(0.5 + level / 2, NORMAL_DF) * np.sqrt(D / n)
    low, high, branch = estimate - half, estimate + half, "studentized"
    in_order = held_out[np.concatenate(rows)]
    if bridge is not None and bridge.applies(in_order, D, n, K=K):
        low, high = bridge.interval(in_order, D, K, b)
        half, branch = (high - low) / 2, "zero_bridge"
    elif bridge is None and D == 0:
        branch = "undetermined"
        warnings.warn(
            "the held-out losses are equal within every fold and their range is not known, so the "
            "interval has width zero and means nothing; pass loss_bounds, (0, 1) for a 0-1 loss",
            RuntimeWarning, stacklevel=2,
        )
    return {
        "estimate": estimate,
        "low": float(low),
        "high": float(high),
        "half": float(half),
        "conventional_half": float(usual),
        "ratio": float(np.mean(readings) / spread) if D > 0 else float("nan"),
        "noise_sd": float(np.sqrt(np.sum(noise)) / rounds / spread) if D > 0 else float("nan"),
        "df": float(df),
        "models": models,
        "branch": branch,
    }
