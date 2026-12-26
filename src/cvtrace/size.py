"""Error bar for K-fold cross-validation from one extra model that is planned in advance.

:func:`cvtrace.echo_bar` chooses its second model after it has seen the first.  Here one extra model
is fixed before anything is trained, so all ``K + 1`` models can be trained at the same time:

1. leave ``h`` rows, drawn at random from the training set of fold ``k``, out of a second model of
   that fold;
2. measure how the losses of the rows of fold ``k`` differ between the two models.  The variance of
   the differences, times ``L / h`` for ``L`` training rows, is the *size* ``S`` of the reactions of
   the learner to single training rows.

The covariance between folds ``C`` is a sum of products of such reactions, so ``S`` limits it.  With
``D`` the variance within folds, ``C <= kappa(S / D) D``, where ``kappa`` is a concave function with
``kappa(s) <= s`` and the largest value ``mu_bound(K, b)``, see :func:`size_envelope`.

The interval errs on the long side.  It is close to the ideal length if the reactions are mutual, as
for ridge regression with few parameters per row, and as long as the longest one for learners that
react erratically.  :func:`cvtrace.echo_bar` reads ``C`` itself and can be shorter.
"""

from __future__ import annotations

import warnings
from collections.abc import Callable, Sequence
from math import nan, sqrt

import numpy as np
from scipy.stats import norm

from ._checks import check_bool, check_count, check_folds, check_level, is_boolean
from ._parallel import run_all
from .bridge import ZeroBridge

__all__ = ["planned_fit", "size_bar", "size_envelope"]


def planned_fit(fold, size: int | None = None, seed: int = 0) -> tuple[int, np.ndarray, np.ndarray]:
    """The extra model of :func:`size_bar`: known before any model is trained.

    Parameters
    ----------
    fold
        Fold of every row: labels ``0 .. K-1``, folds of equal size.
    size
        Number of rows left out.  Default ``n**(2/3)``, rounded, and at most half a fold.
    seed
        Seed for the choice of the fold and of the rows.

    Returns
    -------
    k, left_out, weight
        The fold ``k``, the rows of other folds to leave out, and the weights ``w`` for ``fit(w)``:
        zero for fold ``k`` and for the rows left out, one for all others.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace.size import planned_fit
    >>> k, left_out, weight = planned_fit(np.arange(100) % 5)
    >>> len(left_out), int(weight.sum())
    (10, 70)
    """
    fold, K, b = check_folds(fold)
    size = round(len(fold) ** (2 / 3)) if size is None else check_count("size", size)
    size = max(1, min(size, b // 2))
    rng = np.random.default_rng(seed)
    k = int(rng.integers(K))
    left_out = np.sort(rng.choice(np.flatnonzero(fold != k), size, replace=False))
    weight = (fold != k).astype(float)
    weight[left_out] = 0
    return k, left_out, weight


def size_envelope(ratio, K: int, b: int, size: int = 1):
    r"""Largest ``C / D`` of a learner whose reactions have the size ``ratio = S / D``.

    A continuous function, linear between the points ``(x_r, a_r)`` for ``r = 0, ..., K - 1`` and
    constant after the last one, where it equals ``mu_bound(K, b)``.  With ``L = (K - 1) b``,
    ``m = (K - 2) b`` and falling factorials :math:`(y)_r`,

    .. math:: x_r = \frac{L}{h}\Bigl(1 - \frac{(L-h)_r}{(L)_r}\Bigr), \qquad
              a_r = r\,\frac{(m)_{r-1}}{(L-1)_{r-1}} .

    ``size`` is the number ``h`` of rows left out at once.  For five large folds and few rows left
    out the points are (0, 0), (1, 1), (2, 1.5) and (3, 1.6875).

    Examples
    --------
    >>> from cvtrace.size import size_envelope
    >>> [round(float(size_envelope(s, K=5, b=10_000)), 2) for s in (0.5, 1, 2, 10)]
    [0.5, 1.0, 1.5, 1.69]
    """
    K, b, h = check_count("K", K, 2), check_count("b", b, 2), check_count("size", size)
    if h > b:
        raise ValueError("size must not exceed the size of a fold")
    # An effect that takes r training rows together enters S with the factor x_r, which is L / h
    # times the chance that h deletions hit one of its rows, and C with at most a_r (overlap
    # theorem). A learner mixes such effects, so it lies below the concave curve through the points.
    L, m = (K - 1) * b, (K - 2) * b
    x, a, kept, shared = [0.0], [0.0], 1.0, 1.0
    for r in range(1, K):
        x.append(x[-1] + kept)
        a.append(r * shared)
        kept *= (L - h - r + 1) / (L - r)
        shared *= (m - r + 1) / (L - r)
    return np.interp(ratio, x, a)


def size_bar(
    fit: Callable[[np.ndarray], np.ndarray] | Sequence[np.ndarray],
    fold,
    size: int | None = None,
    level: float = 0.95,
    envelope: bool = True,
    seed: int = 0,
    loss_bounds: tuple[float, float] | None = None,
    n_jobs: int | None = None,
) -> dict[str, float | int | str]:
    """Interval for the average risk of the K fold models, from one extra model planned in advance.

    Parameters
    ----------
    fit
        ``fit(w)`` trains on the rows with ``w[i] == 1`` and returns the evaluation loss of that
        model at every row, shape ``(n,)``, as for :func:`cvtrace.echo_bar`.  Losses are needed for
        the rows with ``w[i] == 0`` only.  The seed must be the same in every call.  If the models
        were trained elsewhere, pass their ``K + 1`` loss vectors instead: the folds in order, and
        last the model of :func:`planned_fit` with the same ``size`` and ``seed``.
    fold
        Fold of every row: labels ``0 .. K-1``, folds of equal size.
    size
        Number of rows left out of the extra model.  Default ``n**(2/3)``, rounded, and at most half
        a fold.
    level
        Confidence level.
    envelope
        ``True``: the variance is ``D (1 + size_envelope(S / D))``.  ``False``: it is ``D + S``.
        That is never smaller, and on average it is not below the variance of the estimate, for any
        learner that ignores the order of its training rows and for any number of rows.
    seed
        Seed for the choice of the fold and of the rows left out, see :func:`planned_fit`.
    loss_bounds
        Known range ``(lo, hi)`` of the loss, as for :func:`cvtrace.echo_bar`.
    n_jobs
        Processes for the ``K + 1`` calls of ``fit``, which do not depend on each other.

    Returns
    -------
    dict
        ``estimate``, ``low``, ``high``, ``half`` (half the length) and ``conventional_half``
        (half-width without the covariance); ``size_ratio``, the reading of ``S / D``; ``ratio``,
        the limit for ``C / D`` that the interval uses; ``models``, the number of calls of ``fit``;
        ``fold``, the fold of the extra model; ``left_out``, the number of rows left out of it; and
        ``branch`` as in :func:`cvtrace.echo_bar`.

    Notes
    -----
    All folds must be trained in the same way with the same seed, because one of them stands for
    all.  The interval uses the normal quantile.  Its coverage is a large-sample statement for
    learners that no few rows change much.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace.size import size_bar
    >>> y, fold = np.random.default_rng(0).normal(size=100), np.arange(100) % 5
    >>> bar = size_bar(lambda w: (y - y[w > 0].mean()) ** 2, fold)
    >>> bar["models"], bar["half"] >= bar["conventional_half"]
    (6, True)
    """
    fold, K, b = check_folds(fold)
    level, envelope = check_level(level), check_bool("envelope", envelope)
    n, L = K * b, (K - 1) * b
    k, left_out, weight = planned_fit(fold, size, seed)
    found = _loss_vectors(fit, [(fold != q).astype(float) for q in range(K)] + [weight], n, n_jobs)
    if loss_bounds is None and all(is_boolean(losses) for losses in found[:K]):
        loss_bounds = 0.0, 1.0
    rows = [np.flatnonzero(fold == q) for q in range(K)]
    held_out = np.empty(n)
    for own, losses in zip(rows, found[:K], strict=True):
        held_out[own] = losses[own]
    D = float(np.mean([held_out[own].var(ddof=1) for own in rows]))
    # The deletions of h rows add up, and their variance is h times that of one. Over all L
    # training rows this gives S, the most that the products in C can reach (size theorem).
    change = held_out[rows[k]] - found[K][rows[k]]
    S = L / len(left_out) * float(change.var(ddof=1))
    relative = S / D if D > 0 else nan
    ratio = float(size_envelope(relative, K, b, len(left_out))) if envelope else relative

    estimate, usual = float(held_out.mean()), norm.isf((1 - level) / 2) * sqrt(D / n)
    half = usual * sqrt(1 + ratio) if D > 0 else 0.0
    low, high, branch = estimate - half, estimate + half, "studentized"
    bridge = None if loss_bounds is None else ZeroBridge(loss_bounds, level)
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
        "estimate": estimate, "low": float(low), "high": float(high), "half": float(half),
        "conventional_half": float(usual), "size_ratio": relative, "ratio": ratio, "models": K + 1,
        "fold": k, "left_out": len(left_out), "branch": branch,
    }


def _own_losses(fit, weight) -> np.ndarray:
    losses = fit(weight)
    return np.array(losses, dtype=None if is_boolean(losses) else float)


def _loss_vectors(fit, weights, n, n_jobs) -> list[np.ndarray]:
    """The losses of every model, from training it or as given; booleans stay booleans."""
    found = (run_all(_own_losses, [(fit, w) for w in weights], n_jobs) if callable(fit)
             else list(fit))
    if len(found) != len(weights):
        raise ValueError(f"need {len(weights)} vectors of losses, one per fold and one of the "
                         f"planned model, got {len(found)}")
    found = [np.asarray(x) if is_boolean(x) else np.asarray(x, dtype=float) for x in found]
    if any(losses.shape != (n,) or not np.isfinite(losses).all() for losses in found):
        raise ValueError("fit(w) must return one finite loss per row, also for rows with w = 0")
    return found
