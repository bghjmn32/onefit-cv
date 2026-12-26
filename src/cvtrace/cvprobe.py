"""Confidence intervals for K-fold cross-validation of gradient-trained models.

This module trains the K models once, keeps the parameters met on the way, and returns an interval
for the average risk of the K trained models on new data.

Let ``n = K b`` and let ``e_i`` be the held-out loss of row ``i``.  The interval is
``mean(e) +/- z sqrt((D + C) / n)``, where ``D`` is the mean within-fold variance of the losses and
``C`` estimates the covariance between folds,

    C = 1/n * sum of d_ij d_ji over rows i, j in different folds.

``d_ij`` is the change of ``e_i``, centred within its fold, when row ``j`` gets weight zero in the
training of the model that is tested on ``i``; the weights of the other rows stay as they are.
These deletions are linearised along the training path.  For folds ``k`` and ``l``, ``h`` rows of
each fold are drawn as sources.

* Forward, model ``k``: propagate the deletion of all sources in ``l`` at once, each multiplied by
  a random sign, and read the effect on the held-out losses of fold ``k``.
* Reverse, model ``l``: propagate the signed held-out losses of the same sources back in time, and
  read the effect of deleting each source in ``k``.

The product of the two readings, summed over the sources in ``k``, estimates the part of ``C`` that
belongs to the pair.  The sources are left out of the curvature of the recursion.  With a single
source the forward recursion is ACC-SGD-IE (arXiv:2510.26185); leaving out all
sources of a pair together lets them share one forward and one reverse pass, so the number of
passes does not grow with ``h`` or ``n``.

Training, gradient accumulation and curvature use the parameter dtype. Live derivative
contrasts use float64. Refits and paired moments use exact binary differences of loss
readings. The sampled dot products accumulate in exact units before output rounding.
The normal interval has zero width at zero variance and carries a warning in that case.
interval(loss_bounds=(lo, hi)) returns the ZeroBridge certificate there, whether no row has a
loss or every row has the largest one. There is no Satterthwaite calibration. Diagnostic refits
are optional. With the default check, run uses three per learner and record uses up to four.
"""

from __future__ import annotations

import ctypes
import hashlib
import heapq
import inspect
import math
import re
from collections.abc import Callable
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cache, partial
from statistics import NormalDist
from typing import Any, NamedTuple

import numpy as np
import torch
from torch import Tensor
from torch.func import grad, jvp, vjp
from torch.utils._pytree import tree_flatten, tree_leaves, tree_map, tree_unflatten

from ._checks import (
    check_bool,
    check_count,
    check_level,
    check_scalar,
    check_variance,
    scaled_se,
    variance_scale,
    variance_value,
)
from .bridge import ZeroBridge
from .core import (
    _UNIT,
    _BlockSums,
    _center_columns,
    _centered_units,
    _Dyadic,
    _dyadic,
    _integer_array,
    _log_interval,
    _ratio_value,
    _scatter,
)

__all__ = ["CVProbe", "Optimizer", "PairedProbe", "ProbeResult", "adam", "compare",
           "covariance_cap", "sgd", "theorem_adamw", "zero_one"]  # fmt: skip

PyTree = Any
Schedule = float | Callable[[int], float]
INTEGERS = (torch.int64, torch.int32, torch.int16, torch.int8, torch.uint8)
META_FIELDS = ("format", "K", "n", "h", "rounds", "seed", "mode", "rows", "design")
_TOP_PER_GROUP = 8
_MAX_INFLUENTIAL = 64
# Format of the records of one procedure and of a pair, which keeps the readings of both. Raise
# them whenever the meaning of an entry or a random draw changes.
FORMAT, PAIR_FORMAT = 2, 3


# ------------------------------------------------------------------------------- training steps
if len(inspect.signature(tree_map).parameters) == 2:
    # PyTorch 2.2 only maps a single tree. The optimizer uses matching structures.
    def tree_map(func, tree, *others):
        leaves, spec = tree_flatten(tree)
        groups = [leaves]
        for other in others:
            values, other_spec = tree_flatten(other)
            if other_spec != spec:
                raise ValueError("optimizer trees must have matching structures")
            groups.append(values)
        return tree_unflatten([func(*items) for items in zip(*groups, strict=True)], spec)


class Optimizer(NamedTuple):
    """A training step, written as pure functions of parameter pytrees.

    ``update(params, state, grads, t)`` returns the new ``(params, state)``; the same arguments must
    give the same result.  ``Optimizer(init, update)`` is enough.  The recursions differentiate
    ``smooth_update`` when it is given and ``update`` otherwise.

    ``adjoint`` is a shortcut for updates that are linear in parameters, state and gradient,
    without a constant term; it is tested on the first training run.  An update that clips the
    gradient is not linear: give ``init`` and ``update`` only.  ``step_size(t)`` and ``momentum``
    describe the update to the diagnostic ``growth`` and have no other use.

    ``rewind(state, grads, t)`` undoes the state part of step ``t``: it returns the state before
    the step from the one after it and the gradient.  Only ``store_updates`` of :class:`CVProbe`
    uses it.
    """

    init: Callable[[PyTree], PyTree]
    update: Callable[..., tuple[PyTree, PyTree]]
    smooth_update: Callable[..., tuple[PyTree, PyTree]] | None = None
    adjoint: Callable[..., tuple[PyTree, PyTree, PyTree]] | None = None
    step_size: Callable[[int], float] | None = None
    momentum: float = 0.0
    rewind: Callable[[PyTree, PyTree, int], PyTree] | None = None


def _schedule(value: Schedule, name: str = "learning rate") -> Callable[[int], float]:
    """A rate evaluated once per step, so that every replay meets the same values."""

    @cache
    def rate(t):
        eta = check_scalar(name, value(t) if callable(value) else value)
        if eta < 0:
            raise ValueError(f"a {name} must be finite and nonnegative, not {eta}")
        return eta

    rate(0)
    return rate


def sgd(lr: Schedule, momentum: float = 0.0, weight_decay: float = 0.0) -> Optimizer:
    """Gradient descent with heavy-ball momentum and L2 weight decay (as in ``torch.optim.SGD``)."""
    momentum = check_scalar("momentum", momentum)
    weight_decay = check_scalar("weight_decay", weight_decay)
    if not (0 <= momentum < 1 and weight_decay >= 0):
        raise ValueError("momentum must lie in [0, 1), weight_decay must be finite and nonnegative")
    lr = _schedule(lr)

    def init(params):
        return tree_map(torch.zeros_like, params) if momentum else ()

    def update(params, state, grads, t):
        if weight_decay:
            grads = tree_map(lambda g, p: g + weight_decay * p, grads, params)
        if momentum:
            grads = state = tree_map(lambda v, g: momentum * v + g, state, grads)
        eta = lr(t)
        return tree_map(lambda p, g: p - eta * g, params, grads), state

    def adjoint(params_bar, state_bar, t):
        eta = lr(t)
        if momentum:
            grads_bar = tree_map(lambda p, v: v - eta * p, params_bar, state_bar)
            state_bar = tree_map(lambda g: momentum * g, grads_bar)
        else:
            grads_bar = tree_map(lambda p: -eta * p, params_bar)
        if weight_decay:
            params_bar = tree_map(lambda p, g: p + weight_decay * g, params_bar, grads_bar)
        return params_bar, state_bar, grads_bar

    return Optimizer(init, update, update, adjoint, lr, momentum)


def _rewind_moments(b1, b2, prepare=None):
    """Undo one update of both moments of Adam, without leaving the range of their exact values.

    Subtracting the last squared gradient cancels most digits of ``v`` near the start of
    training, and can return zero where ``m`` is not zero.  The derivative of the step grows as
    ``m / v**1.5``, so one such coordinate spoils the reading.  After ``t`` steps
    Cauchy-Schwarz gives, for ``b1 <= b2``,

        m**2 <= (1 - b1**t) * (1 - b1) / (1 - b2) * v,

    which the exact moments always satisfy.  It is imposed on ``v`` after every step back.
    """
    if not (b1 and b2):
        return None  # the previous moments left no trace in the present ones

    def rewind(state, grads, t):
        grads = grads if prepare is None else prepare(grads)
        if t == 0:
            return tuple(tree_map(torch.zeros_like, a) for a in state)
        m = tree_map(lambda a, g: (a - (1 - b1) * g) / b1, state[0], grads)
        v = tree_map(lambda a, g: (a - (1 - b2) * g * g) / b2, state[1], grads)
        ratio = (1 - b2) / ((1 - b1) * (1 - b1**t)) if b1 <= b2 else 0.0
        return m, tree_map(lambda s, a: torch.maximum(s, ratio * a * a), v, m)

    return rewind


def adam(
    lr: Schedule, b1: float = 0.9, b2: float = 0.999, eps: float = 1e-8, smoothing: float = 0.1
) -> Optimizer:
    """Adam.  Training is unchanged by ``smoothing``, which only affects the linearisation.

    Training divides by ``sqrt(v) + eps``, where ``v`` is the bias-corrected second moment.  The
    derivative of that quotient is unbounded where all gradients so far were zero or tiny.  The
    recursions differentiate a different function, with denominator
    ``sqrt(v + smoothing**2 * mean(v) + eps**2)``: the mean is taken over each parameter tensor and
    treated as a constant.  Single coordinates can differ a lot from the derivative of the training
    step; the self-check of :meth:`CVProbe.run` compares the outcome with true refits.
    ``smoothing=0`` differentiates the step itself and gives ``nan`` where ``v`` is exactly zero.
    """
    b1, b2 = check_scalar("b1", b1), check_scalar("b2", b2)
    eps, smoothing = check_scalar("eps", eps), check_scalar("smoothing", smoothing)
    if not (smoothing >= 0 and 0 <= b1 < 1 and 0 <= b2 < 1 and eps > 0):
        raise ValueError("adam needs b1 and b2 in [0, 1), eps > 0 and smoothing >= 0")
    lr = _schedule(lr)

    def init(params):
        return tree_map(torch.zeros_like, params), tree_map(torch.zeros_like, params)

    def make(c):
        def update(params, state, grads, t):
            m = tree_map(lambda a, g: b1 * a + (1 - b1) * g, state[0], grads)
            v = tree_map(lambda a, g: b2 * a + (1 - b2) * g * g, state[1], grads)
            c1, c2, eta = 1 - b1 ** (t + 1), 1 - b2 ** (t + 1), lr(t)

            def move(p, a, s):
                s = s / c2
                if c:
                    root = torch.sqrt(s + (c * c) * s.detach().mean() + eps**2)
                else:
                    root = torch.sqrt(s) + eps
                return p - eta * (a / c1) / root

            return tree_map(move, params, m, v), (m, v)

        return update

    return Optimizer(init, make(0.0), make(smoothing), rewind=_rewind_moments(b1, b2))


def theorem_adamw(
    lr: Schedule, wd: Schedule = 0.0, mask: PyTree | None = None, b1: float = 0.9,
    b2: float = 0.999, eps: float = 1e-3, clip: float | None = None, pool: float = 0.0,
) -> Optimizer:  # fmt: skip
    """AdamW with the damping under the root, a smooth step that is trained and differentiated.

    With ``m`` and ``v`` the bias-corrected moments, every step is

        p <- p - lr(t) * (m / sqrt(v + pool**2 * mean(v) + eps**2) + wd(t) * mask * p).

    :func:`adam` trains with ``sqrt(v) + eps`` and differentiates a smoothed version of it.  Here
    both passes use one formula, whose derivative is bounded, so the linearised deletions are the
    derivative of the training that took place.  The trained model differs from that of
    ``torch.optim.AdamW``, more so for larger ``eps``.

    wd
        Decoupled weight decay, a number or a function of the step.
    mask
        Pytree like the parameters with the factor of the decay, for instance 0 for biases.
    clip
        Smooth clipping: the gradient ``g`` becomes ``clip * g / sqrt(clip**2 + |g|**2)``, with the
        norm over all parameters.
    pool
        Adds ``pool**2`` times the mean of ``v`` over the parameter tensor to the damping.
    """
    b1, b2 = check_scalar("b1", b1), check_scalar("b2", b2)
    eps, pool = check_scalar("eps", eps), check_scalar("pool", pool)
    if not (0 <= b1 < 1 and 0 <= b2 < 1 and eps > 0 and pool >= 0):
        raise ValueError("theorem_adamw needs b1 and b2 in [0, 1), eps > 0 and pool >= 0")
    if clip is not None:
        clip = check_scalar("clip", clip)
        if clip <= 0:
            raise ValueError("clip must be positive")
    lr, wd = _schedule(lr), _schedule(wd, "weight decay")

    def init(params):
        return tree_map(torch.zeros_like, params), tree_map(torch.zeros_like, params)

    def clipped(grads):
        if clip is None:
            return grads
        total = sum((g * g).sum() for g in tree_leaves(grads))
        factor = clip / torch.sqrt(clip**2 + total)
        return tree_map(lambda g: factor * g, grads)

    def update(params, state, grads, t):
        grads = clipped(grads)
        m = tree_map(lambda a, g: b1 * a + (1 - b1) * g, state[0], grads)
        v = tree_map(lambda a, g: b2 * a + (1 - b2) * g * g, state[1], grads)
        c1, c2, eta, decay = 1 - b1 ** (t + 1), 1 - b2 ** (t + 1), lr(t), wd(t)
        keep = tree_map(lambda p: 1.0, params) if mask is None else mask

        def move(p, a, s, k):
            s = s / c2
            root = torch.sqrt(s + pool**2 * s.mean() + eps**2)
            return p - eta * ((a / c1) / root + decay * k * p)

        return tree_map(move, params, m, v, keep), (m, v)

    return Optimizer(init, update, rewind=_rewind_moments(b1, b2, clipped))


def zero_one(
    margin: Callable[..., Tensor], bandwidth: float | None = None
) -> Callable[..., Tensor]:
    """Misclassification as a ``score``: hard 0-1 values with a kernel-smoothed derivative.

    ``margin(params, x, y)`` is positive for correct rows: ``(2 y - 1) f`` for two classes,
    ``f_y - max of the others`` for more.  The derivative uses a triangular kernel.  Its width is
    ``bandwidth``, by default ``sd(margin) * b ** (-1/5)`` over the whole held-out fold.
    """
    if bandwidth is not None:
        bandwidth = check_scalar("bandwidth", bandwidth)
        if bandwidth <= 0:
            raise ValueError("bandwidth must be positive and finite")

    def score(params, x, y, width=bandwidth):
        m = margin(params, x, y)
        fixed = m.detach()
        width = _bandwidth(fixed) if width is None else width
        slope = (1 - (fixed / width).abs()).clamp_min(0) / width
        return (fixed <= 0).to(m.dtype) - slope * (m - fixed)

    score.smooth, score.bandwidth = margin, bandwidth
    return score


def _bandwidth(margins: Tensor) -> float:
    if len(margins) < 2:
        raise ValueError("the automatic bandwidth needs at least two rows")
    width = float(margins.double().std()) * len(margins) ** -0.2
    return max(width, 1e-6 * float(margins.abs().max())) or 1.0


# -------------------------------------------------------------------------------------- result
@dataclass(frozen=True)
class ProbeResult:
    """Outcome of :meth:`CVProbe.run`. Variances are on the scale of ``sqrt(n) * mean(e)``.

    ``n_base_fits`` counts logical base-training tasks per learner, including both
    roles of a paired comparison. ``n_extra_fits`` counts explicit diagnostic and
    deletion refits. With ``store_every > 1``, replaying trajectory segments is
    checkpoint recomputation and adds no fits.

    Two heuristics describe how concentrated the held-out losses are.
    ``effective_errors`` is ``n / skewness**2`` and ``effective_tails`` is
    ``n / max(excess_kurtosis, eps)``. Both denominators have a floor of
    ``eps = 1e-300``. Constant losses give zero for both diagnostics.
    """

    estimate: float  # cross-validation estimate
    n: int
    D: float  # mean within-fold variance of the held-out losses
    C: float  # covariance between folds, as the interval uses it: C_raw clipped to its range
    C_raw: float  # the estimate before clipping; it may be negative, or not finite
    C_se: float  # estimated Monte Carlo standard error of C_raw; nan for one round
    C_max: float  # upper bound of C: covariance_cap * D if ``exchangeable``, (K - 1) * D otherwise
    exchangeable: bool  # training treats all rows alike, see :class:`CVProbe`
    signed: bool  # the range of C starts at -D instead of 0, see :meth:`CVProbe.run`
    h: int  # sources per fold
    rounds: int
    method: str  # where C comes from: "trajectory", "records", "refit", or "bound" for C = C_max
    n_base_fits: int  # the K fits of cross-validation
    n_extra_fits: int  # refits made for the self-check or the fallback
    pair_correlation: float  # self-check, worst deletion: linearised against true; nan: no check
    pair_slope: float
    separate_checks: tuple[tuple[float, float], ...]  # after compare(a, b): the same for a and b
    adjoint_error: float  # relative disagreement of the forward and the reverse recursion
    growth: float  # growth of the forward recursion; at most 1 when every step contracts
    effective_errors: float  # rows that carry the loss, by its skewness, see NUMERICAL_CONTRACTS.md
    effective_tails: float  # the same by its kurtosis
    nonnegative: bool
    warnings: tuple[str, ...]  # what the checks found; an empty tuple is not a certificate

    _cap_factor: float = 0.0  # retains C_max / D when the product exceeds host range
    # the mean of a paired difference before it is rounded to ``estimate``
    _mean: Fraction | None = field(default=None, repr=False)
    _K: int = field(default=0, repr=False)  # folds of the table of losses

    _extrema: tuple[float, float] | None = field(default=None, repr=False)

    def __post_init__(self):
        for name in ("n_base_fits", "n_extra_fits"):
            object.__setattr__(self, name, check_count(name, getattr(self, name), 0))

    @property
    def n_fits(self) -> int:
        """All model fits, ``n_base_fits + n_extra_fits``."""
        return self.n_base_fits + self.n_extra_fits

    @property
    def zero_retrain(self) -> bool:
        """True when no extra fits were recorded."""
        return self.n_extra_fits == 0

    def _se(self, covariance):
        if np.isposinf(covariance) and self._cap_factor:
            return scaled_se(1 + self._cap_factor, self.D, self.n)
        if not np.isfinite(self.D) or not np.isfinite(covariance):
            return math.nan
        scale = variance_scale(self.D, covariance)
        return scaled_se(self.D / scale + covariance / scale, scale, self.n)

    @property
    def se(self) -> float:
        """The standard error with the estimated covariance ``C`` between folds."""
        return self._se(self.C)

    @property
    def se_within(self) -> float:
        """The standard error that ignores the covariance between folds."""
        return self._se(0.)

    @property
    def se_upper(self) -> float:
        """The standard error for ``C = C_max``, the bound of ``C`` with ``D`` as estimated."""
        return self._se(self.C_max)

    @property
    def instability(self) -> float:
        """Diagnostic ``|C| / D``; ``nan`` if ``D`` is zero."""
        return abs(self.C) / self.D if self.D > 0 else math.nan

    def p_value(self, null: float = 0.0) -> float:
        """Two-sided p-value of an average risk equal to ``null``; ``nan`` where ``se`` is zero."""
        null, se = check_scalar("null", null), self.se
        if self._mean is None:
            gap = abs(self.estimate - null)
        else:  # a null of the size of the common part must not absorb the contrast
            gap = float(abs(_ratio_value(self._mean - Fraction(null))))
        if gap == 0:
            return 1.0
        return math.erfc(gap / se / math.sqrt(2)) if 0 < se < math.inf else math.nan

    def interval(
        self, level: float = 0.95, log: bool = False,
        loss_bounds: tuple[float, float] | None = None,
    ) -> tuple[float, float]:
        """Interval for the average risk of the K fitted models, with nominal coverage ``level``.

        ``log=True`` builds it for the logarithm of the risk.  Both versions agree to first order;
        the log version is better when few errors carry most of the loss.

        ``loss_bounds`` is the known range ``(lo, hi)`` of the evaluation loss, ``(0, 1)`` for
        :func:`zero_one`.  With it the interval comes from :class:`cvtrace.ZeroBridge` if all
        held-out losses equal ``lo``, or all equal ``hi``, or so few differ that
        ``n D <= a_n (hi - lo)**2``, as in :func:`cvtrace.cv_trace`.
        """
        log = check_bool("log", log)
        level = check_level(level)
        if loss_bounds is not None:
            bridge = ZeroBridge(loss_bounds, level)
            if self._extrema is not None:
                bridge._check_bounds(self._extrema)
            if bridge.applies(self.estimate, self.D, self.n):
                return bridge.interval(self.estimate, self.D, self._K, self.n // self._K)
        quantile = -NormalDist().inv_cdf((1 - level) / 2)
        if not log:
            half = check_scalar("half-width", np.longdouble(quantile) * self.se)
            return self.estimate - half, self.estimate + half
        if not (self.nonnegative and self.estimate > 0):
            raise ValueError("the log interval needs nonnegative losses with a positive mean")
        return _log_interval(self.estimate, self.se, quantile)


# -------------------------------------------------------------------------------------- method
def covariance_cap(K: int, b: int) -> float:
    """Largest possible ``C / D`` with ``K`` folds of ``b`` rows, when training treats rows alike.

    It is the maximum over ``r`` of ``r * binom((K-2)b, r-1) / binom((K-1)b - 1, r-1)``.  As ``b``
    grows it decreases to ``(K-1) ((K-2)/(K-1))**(K-2)``, which is 27/16 for five folds.  Without
    that symmetry ``C / D`` can reach ``K - 1``.
    """
    K, b = check_count("K", K, 2), check_count("b", b, 2)
    ratio = cap = 1.0
    for r in range(1, (K - 1) * b):
        ratio *= (r + 1) / r * ((K - 2) * b - r + 1) / ((K - 1) * b - r)
        if ratio <= cap:
            break
        cap = ratio
    return cap


class CVProbe:
    """Train the K models of cross-validation once, and estimate the variance of its error.

    Parameters
    ----------
    params
        Initial parameters: a pytree of tensors, or a function ``fold -> pytree``, which is called
        once per fold.  They must not depend on the data.  Every entry is trained, on its own: all
        float32 or all float64, on the device of ``X``, none of them frozen, shared, or computed
        from others.  Tied or derived weights are built inside ``loss`` and ``score``.
    loss
        ``loss(params, x, y)`` returns the training loss of every row, shape ``(batch,)``.  It must
        be twice differentiable by ``torch.func``, retain its dependence on parameters and treat
        every row by itself (layer normalisation is fine, batch normalisation is not).
    score
        ``score(params, x, y)`` returns the evaluation loss of every row; see :func:`zero_one` for
        the error rate. A surrogate derivative is permitted when forward and reverse agree.
        Sampled directional checks may miss detached paths or non-smooth points.
    optimizer
        :func:`sgd`, :func:`adam` or any other :class:`Optimizer`.
    X, y
        Data on one device.  Folds are contiguous blocks of equal size, two rows or more, so shuffle
        the rows first.  They are not copied: do not change them while the object is in use.
        Version counters can miss writes through tensor ``.data`` aliases, other aliases
        with independent counters, NumPy or native code. Parameter storage
        checks cover overlaps in the address ranges reported by PyTorch.
    steps
        Number of training steps.
    batches
        ``batches(fold, t)`` returns the rows used at step ``t`` and their weights.  The default is
        every training row with weight ``1/L``.  It may use random numbers but not the data.  It is
        called once per fold and step; the answers are kept and used by every later pass.
    stochastic
        Call ``loss(params, x, y, fold, t, rows)`` instead.  Dropout masks and augmentations must be
        a function of the last three arguments, row by row, so that a refit meets the same noise; a
        row that occurs twice in one step gets the same noise both times.
    exchangeable
        Whether training treats all rows alike, which allows the sharper bound
        :func:`covariance_cap` on ``C``; the bound ``(K - 1) D`` always holds.  It means: every fold
        uses the same rule; permuting the training rows does not change the distribution of the
        trained model; initial values, batches and noise are the same for all folds and rows, or
        drawn at random, independently of the data and between folds.  By default only full batches,
        one start and no noise count; with batches shuffled afresh for every fold pass ``True``.
    chunk
        Largest number of rows passed to ``loss`` or ``score`` at once.
    store_every, store_device
        Memory.  By default the parameters of all steps are kept, ``K * steps`` copies.
        ``store_every=r`` keeps every ``r``-th step and recomputes the rest when needed, with the
        same result, for one more training run per pass.  ``store_device="cpu"`` keeps them in host
        memory.
    store_updates
        Memory, for use with ``store_every=r``.  Between two kept steps store only the parameter
        updates, in the next narrower precision, and hold one state instead of ``r`` during a pass.
        The forward pass repeats the training steps and is unchanged.  The reverse pass walks back
        from the next kept step and is approximate: rounding errors of the momentum grow by
        ``1 / b1`` per step, so keep ``r`` within a few dozen.  The first two steps are kept as well
        because the second moment of Adam loses most digits there.  ``adjoint_error`` of the result
        compares the two passes.  It needs an optimizer with ``adjoint`` or ``rewind``.
    seed
        Seed of the random sources and signs.  Do not reuse the stream that generated the data.
    """

    def __init__(
        self, params: PyTree | Callable[[int], PyTree], loss: Callable[..., Tensor],
        score: Callable[..., Tensor], optimizer: Optimizer, X: Tensor, y: Tensor, steps: int,
        K: int = 5, *, batches: Callable[[int, int], tuple[Tensor, Tensor]] | None = None,
        stochastic: bool = False, exchangeable: bool | None = None, chunk: int | None = None,
        store_every: int = 1, store_device: str | torch.device | None = None, seed: int = 0,
        store_updates: bool = False,
    ):  # fmt: skip
        n, K = len(X), _integer("K", K, 2)
        if n % K or n < 2 * K or len(y) != n or X.device != y.device:
            raise ValueError("X and y need K equal folds of two rows or more, on one device")
        self.X, self.y, self.steps, self.K, self.n = X, y, _integer("steps", steps, 1), K, n
        self.b, self.L, self.device = n // K, n - n // K, X.device
        self._ready()
        one_start = not callable(params)
        starts = [_own(params if one_start else params(k), self.device) for k in range(K)]
        self.params0 = starts.__getitem__
        self.dtype = tree_leaves(starts[0])[0].dtype
        self.score, self.optimizer = score, optimizer
        self.chunk = n if chunk is None else _integer("chunk", chunk, 1)
        stochastic = check_bool("stochastic", stochastic)
        self._raw_loss, self._stochastic = loss, stochastic
        self._smooth = (optimizer.update if optimizer.smooth_update is None
                        else optimizer.smooth_update)
        self.rows = torch.arange(n, device=self.device).view(K, self.b)
        self.batches = self._full_batches() if batches is None else self._tabulate(batches)
        known = batches is None and one_start and not stochastic
        self._declare(known, exchangeable)
        self.store_every, self.store_device = _integer("store_every", store_every, 1), store_device
        self.store_updates = check_bool("store_updates", store_updates)
        if self.store_updates and optimizer.adjoint is None and optimizer.rewind is None:
            raise ValueError("store_updates needs an optimizer with adjoint or rewind")
        self._segment, self._cursor, self._widths, self._units = None, None, {}, {}
        self._prepare(seed)
        direction = _random_like(starts[0], torch.Generator("cpu").manual_seed(0))
        self._path = [self._train(k, direction=direction) for k in range(K)]
        finals = [self._state(k, steps)[0] for k in range(K)]
        with torch.no_grad():
            self.losses = torch.stack([self._held_out(p, k) for k, p in enumerate(finals)])
        self._flat = False
        for k, p in [(0, starts[0]), *enumerate(finals)]:
            self._check_score(p, k, direction)

    _learners = 1

    def _declare(self, known, exchangeable):
        """``_symmetric``: by construction.  ``exchangeable``: by construction or by declaration."""
        self.exchangeable = _declared(exchangeable, known)
        self._symmetric = known and self.exchangeable

    def _prepare(self, seed):
        seed = _integer("seed", seed, 0, 2**64 - 1)
        self._generator = torch.Generator("cpu").manual_seed(seed)
        self._forget()

    def _forget(self):
        """Diagnostics of the passes made since the last call of :meth:`cross_term`."""
        self._growth: list[float] = []
        self._influential: list[tuple[float, int, int, Tensor]] = []
        self._support = [0, 0]  # products of two readings: how many are not zero, how many in all

    def _ready(self):
        """Every pass reads the data through here, so a changed setting is noticed anywhere."""
        if _altered_arithmetic(self.device):
            raise RuntimeError("autocast and inference mode are not supported: later passes would "
                               "not repeat the training run")  # fmt: skip
        versions = id(self.X), self.X._version, id(self.y), self.y._version
        if self.__dict__.setdefault("_versions", versions) != versions:
            raise RuntimeError("X or y was changed in place after training: build a new CVProbe")

    # ---------------------------------------------------------------- what the user supplied
    def _full_batches(self):
        train = [torch.cat([r for j, r in enumerate(self.rows) if j != k]) for k in range(self.K)]
        weight = torch.full((self.L,), 1 / self.L, device=self.device, dtype=self.dtype)
        return lambda fold, t: (train[fold], weight)

    def _tabulate(self, batches):
        """Call ``batches`` once per fold and step; every later pass reads the same table."""
        table = []
        for k in range(self.K):
            path: list[tuple[Tensor, Tensor]] = []
            for t in range(self.steps):
                rows, weights = batches(k, t)
                vectors = rows.ndim == 1 and weights.shape == rows.shape and len(rows) > 0
                if not vectors or rows.dtype not in INTEGERS:
                    raise ValueError("batches must return integer rows and as many weights")
                step = rows.to(self.device, torch.long), weights.to(self.device, self.dtype)
                if path and all(torch.equal(a, b) for a, b in zip(step, path[-1], strict=True)):
                    path.append(path[-1])
                    continue
                rows, weights = step
                if bool(((rows < 0) | (rows >= self.n) | (rows // self.b == k)).any()):
                    raise ValueError(f"a batch of fold {k} contains rows outside its training set")
                if not bool(torch.isfinite(weights).all()):
                    raise ValueError("the weights of a batch must be finite")
                path.append(tuple(a.detach().clone() for a in step))
            table.append(path)
        return lambda fold, t: table[fold][t]

    def _data(self, rows):
        self._ready()
        return self.X[rows], self.y[rows]

    def _per_row(self, name, values, rows):
        if values.shape != rows.shape or values.dtype != self.dtype:
            raise ValueError(f"{name} must return one number per row, of the parameters' type "
                             f"{self.dtype}; got {values.dtype}, shape {tuple(values.shape)}")
        return values

    def _loss(self, params, rows, fold, t):
        extra = (fold, t, rows) if self._stochastic else ()
        return self._per_row("loss", self._raw_loss(params, *self._data(rows), *extra), rows)

    def _scores(self, params, fold, rows):
        kernel = hasattr(self.score, "bandwidth")
        score = partial(self.score, width=self._width(fold)) if kernel else self.score
        return self._per_row("score", score(params, *self._data(rows)), rows)

    def _held_out(self, params, fold):
        parts = self.rows[fold].split(self.chunk)
        return torch.cat([self._scores(params, fold, i) for i in parts])

    @contextmanager
    def _smooth_score(self):
        """Compare margins instead of 0-1 losses: one deletion hardly ever flips a prediction."""
        kept, self.score = self.score, getattr(self.score, "smooth", self.score)
        try:
            yield
        finally:
            self.score = kept

    def _margins(self, fold):
        with self._smooth_score(), torch.no_grad():
            return self._held_out(self._state(fold, self.steps)[0], fold)

    def _width(self, fold):
        """Bandwidth of a 0-1 score, from all rows of the fold whatever ``chunk`` is."""
        if self.score.bandwidth is not None:
            return self.score.bandwidth
        if fold not in self._widths:
            self._widths[fold] = _bandwidth(self._margins(fold))
        return self._widths[fold]

    # -------------------------------------------------------- checks of what the user supplied
    def _check_score(self, params, fold, direction):
        names = ["score", "0-1"] if hasattr(self.score, "bandwidth") else ["score"]
        for name in names:  # of a 0-1 score first the margin, then the kernel around it
            with self._smooth_score() if name == "score" else nullcontext():
                self._check(name, lambda p, i: self._scores(p, fold, i), params, self.rows[fold],
                            direction)  # fmt: skip

    def _check(self, name, function, params, rows, direction):
        """Refuse a loss or score that mixes rows or has a wrong derivative.

        ``function(params, rows)`` is differentiated along one random direction.  Each row must get
        its own numbers, whatever is evaluated beside it and however often; the reverse derivative
        must be the transpose of the forward one; and the values must move as the derivative says.
        """
        rows, eps = rows[: min(256, self.chunk)], torch.finfo(self.dtype).eps
        middle = len(rows) // 2

        def along(i):
            return jvp(lambda p: function(p, i), (params,), (direction,))

        value, slope = along(rows)
        if not bool((torch.isfinite(value) & torch.isfinite(slope)).all()):
            return  # diverged; `run` reports it
        sizes = [float(a.double().abs().mean()) for a in (value, slope)]
        scale = self._units.setdefault(name, sizes)
        part = along(rows[middle:].flip(0))
        for a, b, unit in zip((value, slope), part, scale, strict=True):
            a, b = a[middle:].flip(0).double(), b.double()
            typical = 1e-3 * a.abs().median() + 1e3 * eps * unit
            if bool(((a - b).abs() > typical + 1e-3 * a.abs()).any()):
                raise ValueError(f"the {name} of a row depends on other rows, or varies by call")

        value, slope, size = value.double(), slope.double(), float(slope.abs().max())
        weights = slope / size if size else torch.linspace(1, 2, len(rows), device="cpu").to(slope)
        back = grad(lambda p: (weights.to(self.dtype) * function(p, rows)).sum())(params)
        terms = [a.double() * u.double() for a, u in _pairs(back, direction)]
        gap = abs(sum(float(a.sum()) for a in terms) - float(weights @ slope))
        allowed = 1e-3 * float(_norm(weights) * _norm(slope))
        wrong = gap > allowed + 1e3 * eps * sum(float(a.abs().sum()) for a in terms)
        if name == "loss" or (name == "score" and not size):  # a score may define its derivative

            def at(h):
                with torch.no_grad():
                    moved = tree_map(lambda p, u: p + h * u, params, direction)
                    return function(moved, rows).double()

            step = eps ** (1 / 3)
            wide, narrow = ((at(h) - at(-h)) / (2 * h) for h in (step, step / 4))
            gap = min(float(_norm(a - slope)) for a in (wide, narrow))
            allowed = 0.1 * float(_norm(narrow)) + 400 * eps / step * float(_norm(value))
            wrong |= gap > max(allowed, 2 * float(_norm(wide - narrow)))
        if wrong:
            raise ValueError(f"the derivative of the {name} is wrong: jvp, grad and the values "
                             "disagree. The usual cause is torch.no_grad, torch.inference_mode or "
                             "detach inside the function")  # fmt: skip
        if name == "score" and params is not self.params0(0):
            self._flat |= not size

    def _inspect(self, fold, t, direction, before, after):
        """Checks during the first training run, at the start and at a few later steps."""
        if not all(bool(torch.isfinite(a).all()) for a in tree_leaves((before, after))):
            return  # diverged; `run` reports it
        (params, state, grads), linear = before, self.optimizer.adjoint is not None
        steps = {0, self.steps // 2, self.steps - 1} if fold == 0 else {fold * self.steps // self.K}
        if t in steps:
            rows = self.batches(fold, t)[0]
            self._check("loss", lambda p, i: self._loss(p, i, fold, t), params, rows, direction)
        if linear and t in steps:  # `adjoint` promises a linear update; is it one, and transposed?
            generator = torch.Generator("cpu").manual_seed(t)
            tangent, back = (_random_like(a, generator) for a in (before, before[:2]))

            def move(p, s, g):
                return self._smooth(p, s, g, t)

            with torch.no_grad():
                direct, claimed = move(*tangent), self.optimizer.adjoint(*back, t)
            linear = _close(direct, jvp(move, before, tangent)[1])
            if not (linear and _close(claimed, vjp(move, *before)[1](back))):
                raise ValueError(NOT_LINEAR)
        if linear and self.optimizer.update is not self._smooth:
            with torch.no_grad():
                if not _close(after, self._smooth(params, state, grads, t)):
                    raise ValueError(NOT_LINEAR)

    # ------------------------------------------------------------------ training and storage
    def _gradient(self, params, rows, weights, fold, t):
        total = None
        for i, w in zip(rows.split(self.chunk), weights.split(self.chunk), strict=True):
            g = grad(lambda p, i=i, w=w: (w * self._loss(p, i, fold, t)).sum())(params)
            total = g if total is None else tree_map(torch.add, total, g)
        return tree_map(Tensor.detach, total)

    def _step(self, params, state, fold, t, drop=None):
        rows, weights = self.batches(fold, t)
        if drop is not None:
            weights = weights * (rows != drop)
        grads = self._gradient(params, rows, weights, fold, t)
        with torch.no_grad():
            return (*self.optimizer.update(params, state, grads, t), grads)

    def _train(self, fold, drop=None, direction=None):
        """Final parameters of one model, trained with weight zero for row ``drop``.

        The first run, which gets a ``direction`` for its checks, returns the whole path instead:
        ``(params, state, grads)`` before every step, ``None`` where nothing is stored, and the end.
        """
        params, linear = self.params0(fold), self.optimizer.adjoint is not None
        state, path = self.optimizer.init(params), []
        for t in range(self.steps):
            new_params, new_state, grads = self._step(params, state, fold, t, drop)
            if direction is not None:
                before, kept = (params, state, grads), None
                self._inspect(fold, t, direction, before, (new_params, new_state))
                if t % self.store_every == 0 or (self.store_updates and t <= 2):
                    need_state = not linear or self.store_every > 1 or t == 0
                    kept = (params, state if need_state else None, None if linear else grads)
                elif self.store_updates:
                    kept = _Update.of(params, new_params)
                path.append(self._move(kept, self.store_device))
            params, state = new_params, new_state
        return params if direction is None else [*path, (params, state, None)]

    def refit(self, fold: int, drop: int | None = None) -> PyTree:
        """Final parameters of a model trained again, as before but without the row ``drop``."""
        fold = _integer("fold", fold, 0, self.K - 1)
        drop = None if drop is None else _integer("drop", drop, 0, self.n - 1)
        if drop is not None and drop // self.b == fold:
            raise ValueError(f"row {drop} is held out in fold {fold}: it is not a training row")
        return self._train(fold, drop)

    def _losses_now(self, fold):
        return self._held_out(self._state(fold, self.steps)[0], fold).detach()

    def _losses_without(self, fold, j):
        return self._held_out(self._train(fold, drop=j), fold).detach()

    def _rounding(self, fold):
        """Changes of the held-out losses of a fold below this size are rounding errors."""
        return 64 * torch.finfo(self.dtype).eps * float(self._losses_now(fold).abs().max())

    @staticmethod
    def _move(tree, device):
        if device is None:
            return tree
        return tree_map(lambda a: a.to(device) if torch.is_tensor(a) else a, tree)

    def _state(self, fold, t, backward=False):
        """``(params, state, grads)`` before step ``t``, recomputed when it was not stored."""
        back = self.device if self.store_device else None
        if self.store_updates:
            return self._walk(fold, t, backward, back)
        if self._path[fold][t] is not None:
            return self._move(self._path[fold][t], back)
        start = t - t % self.store_every
        if self._segment is None or self._segment[0] != (fold, start):
            params, state, _ = self._move(self._path[fold][start], back)
            linear, states = self.optimizer.adjoint is not None, []
            for u in range(start, min(start + self.store_every, self.steps)):
                new_params, new_state, grads = self._step(params, state, fold, u)
                states.append((params, state, None if linear else grads))
                params, state = new_params, new_state
            self._segment = ((fold, start), states)
        return self._segment[1][t - start]

    def _walk(self, fold, t, backward, device):
        """The same with ``store_updates``, one step at a time from the nearest kept step.

        Forward passes come from the kept step before ``t`` and repeat the training.  Reverse
        passes come from the one after it and undo the steps.  The walk only depends on where it
        starts, not on the passes made before.
        """
        path, step = self._path[fold], -1 if backward else 1
        start = t
        while isinstance(path[start], _Update):
            start -= step
        cursor, self._cursor = self._cursor, None
        if start == t:
            now = self._move(path[t], device)
        else:
            if cursor is not None and cursor[:2] == (fold, backward) and (
                    0 <= (t - cursor[2]) * step < (t - start) * step):
                start, now = cursor[2:]
            else:
                now = self._move(path[start], device)
            for u in range(start + step, t + step, step):
                now = self._undo(now, fold, u, device) if backward else self._redo(now, fold, u)
        self._cursor = fold, backward, t, now
        return now

    def _redo(self, before, fold, t):
        params, state, grads = before
        if self.optimizer.adjoint is not None:
            return *self._step(params, state, fold, t - 1)[:2], None
        with torch.no_grad():
            params, state = self.optimizer.update(params, state, grads, t - 1)
        return params, state, self._gradient(params, *self.batches(fold, t), fold, t)

    def _undo(self, after, fold, t, device):
        params, state, _ = after
        update = self._move(self._path[fold][t], device)
        params = tree_map(lambda p, s, a: p + a * s.to(p.dtype), params, *update)
        if self.optimizer.adjoint is not None:
            return params, None, None  # neither the state nor the gradient enters the recursion
        grads = self._gradient(params, *self.batches(fold, t), fold, t)
        with torch.no_grad():
            return params, self.optimizer.rewind(state, grads, t), grads

    # ------------------------------------------------------------------- the two recursions
    def _curvature(self, params, direction, rows, curvature, forcing, fold, t):
        """``sum_i curvature_i H_i direction + sum_i forcing_i g_i``, and all ``<g_i, direction>``.

        ``g_i`` and ``H_i`` are the gradient and the Hessian of the training loss of row ``i``.
        One Hessian-vector product; the forcing enters as a second tangent.
        """
        zero = torch.zeros((), device=self.device, dtype=self.dtype)
        total, slopes = None, []
        parts = (a.split(self.chunk) for a in (rows, curvature, forcing))
        for i, c, f in zip(*parts, strict=True):

            def gradient(p, tau, i=i, c=c, f=f):
                def objective(q):
                    losses = self._loss(q, i, fold, t)
                    return ((c + tau * f) * losses).sum(), losses

                return grad(objective, has_aux=True)(p)

            d, slope = jvp(gradient, (params, zero), (direction, zero + 1))[1]
            total = d if total is None else tree_map(torch.add, total, d)
            slopes.append(slope)
        return tree_map(Tensor.detach, total), torch.cat(slopes).detach()

    def _check_removed(self, fold, removed):
        if (not isinstance(removed, Tensor) or removed.device != self.device
                or removed.dtype != torch.bool or removed.shape != (self.n,)):
            raise ValueError("removed must be a mask, one bool for every row of the data")
        if bool(removed[self.rows[fold]].any()):
            raise ValueError("removed marks a held-out row of this fold, which is no training row")

    def _vector(self, name, x, size):
        if (not isinstance(x, Tensor) or x.shape != (size,) or x.device != self.device
                or x.is_complex()):
            raise ValueError(f"{name} must be a real vector of length {size} on {self.device}")
        x = x.to(self.dtype)
        if not bool(torch.isfinite(x).all()):
            raise ValueError(f"{name} must be finite in training precision")
        return x

    def forward(
        self, fold: int, signs: Tensor, removed: Tensor, growth: bool = False
    ) -> tuple[Tensor, PyTree]:
        """Linearised effect of deleting ``sum_j signs_j * (row j)`` from the training of ``fold``.

        ``signs`` has length ``n``; ``removed`` marks the rows left out of the curvature, which must
        include all rows with a sign.  Returns the change of the held-out losses (loss now minus
        loss after deletion) and of the final parameters.  ``growth=True`` also records the largest
        ratio of ``|U_t|`` to the size ``A`` that the forcing alone could give it:
        ``B = momentum * B + |forcing_t|``, ``A = A + step_size(t) * B``.
        """
        fold = _integer("fold", fold, 0, self.K - 1)
        self._check_removed(fold, removed)
        signs = self._vector("signs", signs, self.n)
        if bool((signs[~removed] != 0).any()):
            raise ValueError("signs must have length n, and rows with a sign be marked as removed")
        params, state, _ = self._state(fold, 0)
        U, V = tree_map(torch.zeros_like, params), tree_map(torch.zeros_like, state)
        linear = self.optimizer.adjoint is not None
        growth = check_bool("growth", growth) and self.optimizer.step_size is not None
        gathered = pushed = ratio = torch.zeros((), device=self.device, dtype=torch.float64)
        for t in range(self.steps):
            params, state, grads = self._state(fold, t)
            rows, w = self.batches(fold, t)
            if growth:
                ratio = torch.maximum(ratio, _ratio(_norm(U), pushed))
                at, push = signs[rows] != 0, 0.0
                if at.any():
                    push = _norm(self._gradient(params, rows[at], (w * signs[rows])[at], fold, t))
                gathered = self.optimizer.momentum * gathered + push
                pushed = pushed + abs(self.optimizer.step_size(t)) * gathered
            dg, _ = self._curvature(params, U, rows, w * ~removed[rows], w * signs[rows], fold, t)
            if linear:
                with torch.no_grad():
                    U, V = self._smooth(U, V, dg, t)
            else:
                out = jvp(lambda p, s, g, t=t: self._smooth(p, s, g, t),
                          (params, state, grads), (U, V, dg))[1]  # fmt: skip
                U, V = tree_map(Tensor.detach, out)
        if growth:
            self._growth.append(float(torch.maximum(ratio, _ratio(_norm(U), pushed))))
        final = self._state(fold, self.steps)[0]
        parts = self.rows[fold].split(self.chunk)
        out = [jvp(lambda p, i=i: self._scores(p, fold, i), (final,), (U,))[1] for i in parts]
        return torch.cat(out).detach(), U

    def reverse(self, fold: int, weights: Tensor, removed: Tensor) -> Tensor:
        """Adjoint of :meth:`forward`, read at the removed rows, in double precision.

        ``weights`` has length ``b``.  Entry ``j`` of the result is the inner product of ``weights``
        with the change of the held-out losses when row ``j`` is deleted, zero if it is not removed.
        """
        fold = _integer("fold", fold, 0, self.K - 1)
        self._check_removed(fold, removed)
        weights = self._vector("weights", weights, self.b)
        final, state, _ = self._state(fold, self.steps)
        bar = None
        parts = zip(self.rows[fold].split(self.chunk), weights.split(self.chunk), strict=True)
        for i, r in parts:
            g = grad(lambda p, i=i, r=r: (r * self._scores(p, fold, i)).sum())(final)
            bar = g if bar is None else tree_map(torch.add, bar, g)
        bar, state_bar = tree_map(Tensor.detach, bar), tree_map(torch.zeros_like, state)
        effect = torch.zeros(self.n, device=self.device, dtype=torch.float64)
        for t in reversed(range(self.steps)):
            params, state, grads = self._state(fold, t, backward=True)
            rows, w = self.batches(fold, t)
            if self.optimizer.adjoint is not None:
                with torch.no_grad():
                    bar, state_bar, grads_bar = self.optimizer.adjoint(bar, state_bar, t)
            else:
                pull = vjp(lambda p, s, g, t=t: self._smooth(p, s, g, t), params, state, grads)[1]
                bar, state_bar, grads_bar = tree_map(Tensor.detach, pull((bar, state_bar)))
            out = removed[rows]
            none = torch.zeros_like(w)
            curved, slopes = self._curvature(params, grads_bar, rows, w * ~out, none, fold, t)
            with torch.no_grad():
                effect.index_add_(0, rows, (w * out).double() * slopes.double())
                bar = tree_map(torch.add, bar, curved)
        return effect

    # ------------------------------------------------------------- covariance between folds
    def default_h(self) -> int:
        """Default source rows ``h`` per fold: ``ceil(1.5 sqrt(b))``, at most ``b // 2``."""
        return min(math.ceil(1.5 * math.sqrt(self.b)), self.b // 2)

    def _centre(self, x):
        if isinstance(x, _Dyadic):
            values, unit = _centered_units(x)
            return torch.from_numpy(np.asarray(values / unit, dtype=float)).to(self.device)
        return _residuals(x, loo=True)

    def _draw_sources(self, fold, h):
        order = torch.randperm(self.b, generator=self._generator, device="cpu")
        return self.rows[fold][order[: _integer("h", h, 1, self.b)].to(self.device)]

    def _draw_signs(self, h):
        signs = torch.randint(0, 2, (h,), generator=self._generator, device="cpu") * 2 - 1
        return signs.to(self.device, self.dtype)

    def _draw_cycle(self):
        return torch.randperm(self.K, generator=self._generator, device="cpu").tolist()

    def _mark(self, rows):
        marked = torch.zeros(self.n, dtype=torch.bool, device=self.device)
        marked[rows.to(self.device)] = True
        return marked

    def _remember(self, effect, fold, rows, removed):
        """Keep the rows with the largest effects, and which rows were removed with them."""
        size, order = effect[rows].abs().sort(descending=True)
        removed = removed.cpu()
        top = zip(size[:_TOP_PER_GROUP].tolist(), rows[order[:_TOP_PER_GROUP]].tolist(),
                  strict=True)
        entries = self._influential + [(s, fold, j, removed) for s, j in top]
        self._influential = heapq.nlargest(_MAX_INFLUENTIAL, entries, key=lambda entry: entry[0])

    # A pair reads both procedures and keeps the readings apart: what they have in common is only
    # removed by centring, and may be larger than the difference by more than the precision.
    _signs = (1,)

    def _forward_parts(self, *args):
        """Centred forward readings of every procedure."""
        return [self._centre(self.forward(*args)[0])]

    def _reverse_parts(self, *args):
        return [self.reverse(*args)]

    def _product_totals(self, alpha, beta, factor):
        totals, support = _product_totals(alpha, beta, factor, self._signs)
        self._support[0] += support[0]
        self._support[1] += support[1]
        return totals

    def cross_term(self, h: int | None = None, rounds: int = 2, mode: str = "pairs") -> list[float]:
        """Contributions to ``C``; their sum divided by ``rounds`` is the estimate.

        ``mode="pairs"`` visits all K(K-1)/2 pairs of folds: K - 1 passes over the K models per
        round.  ``mode="ring"`` visits K pairs, neighbours in a random circular order: 2 passes, the
        same expectation, more noise.  ``mode="pooled"`` removes the sources of all folds together:
        2 passes and a larger bias, because K - 1 times as many rows leave the curvature.
        """
        if mode not in ("pairs", "ring", "pooled"):
            raise ValueError("mode must be 'pairs', 'ring' or 'pooled'")
        h = self.default_h() if h is None else _integer("h", h, 1, self.b)
        blocks = []
        self._forget()
        rounds = _integer("rounds", rounds, 1)
        for r in range(rounds):
            blocks += self._one_round(h, mode, r)
        return _Readings(blocks)

    def _one_round(self, h, mode, r):
        if mode == "pooled":
            alpha, beta = self._readings(*self._draw_design(h), "pooled")
            factor = Fraction(self.b**2, h**2 * self.n)
            return self._product_totals(
                *(x.reshape(len(x), self.K, h) for x in (alpha, beta)), factor
            ).tolist()
        K = self.K
        if mode == "ring" and K > 2:
            cycle = self._draw_cycle()
            pairs = list(zip(cycle, cycle[1:] + cycle[:1], strict=True))
        else:  # the two roles of a pair swap from one round to the next
            pairs = [(k, l) for k in range(K) for l in range(k + 1, K)]  # noqa: E741
            swap = [(k + l + r) % 2 == 0 for k, l in pairs]  # noqa: E741
            pairs = [p[::-1] if s else p for p, s in zip(pairs, swap, strict=True)]
        scale = Fraction(K * (K - 1), 2 * len(pairs))
        return [scale * self._pair_block(k, l, h) for k, l in pairs]  # noqa: E741

    def _pair_block(self, k, l, h):  # noqa: E741
        """Estimate of the part of ``C`` of the folds ``k`` (forward) and ``l`` (reverse)."""
        sources_l, sources_k = self._draw_sources(l, h), self._draw_sources(k, h)
        signs = torch.zeros(self.n, device=self.device, dtype=self.dtype)
        signs[sources_l] = self._draw_signs(h)
        shape = len(self._signs), self.n
        beta = torch.zeros(shape, device=self.device, dtype=torch.float64)
        beta[:, self.rows[k]] = torch.stack(
            self._forward_parts(k, signs, self._mark(sources_l), True))
        alpha = torch.stack(self._reverse_parts(
            l, self._centre(signs[self.rows[l]]), self._mark(sources_k)))
        self._remember(_contrast(alpha, self._signs), l, sources_k, sources_k)
        factor = Fraction(2 * self.b**2, self.n * h**2)
        return self._product_totals(alpha[:, sources_k], beta[:, sources_k], factor)

    def _draw_design(self, h):
        """Sources of all folds, and one sign for each of them."""
        sources = [self._draw_sources(fold, h) for fold in range(self.K)]
        signs = torch.zeros(self.n, device=self.device, dtype=self.dtype)
        for rows in sources:
            signs[rows] = self._draw_signs(h)
        return sources, signs

    def _readings(self, sources, signs, mode):
        """Effects at the sources, by the reverse (alpha) and the forward (beta) recursion.

        ``"pooled"``: every model is read once, without the sources of all other folds, ``K h``
        numbers each.  ``"pairs"``: model ``k`` is read once for every other fold ``l``, without the
        sources of ``l``, ``K (K-1) h`` numbers each, ordered by the fold of the source, then by the
        other fold.  Either way ``(b/h)^2 / n * sum(alpha * beta)`` estimates ``C``.  The first axis
        of both is the procedure, of length one except for a pair.
        """
        K, parts = self.K, len(self._signs)
        others = [[l for l in range(K) if l != k] for k in range(K)]  # noqa: E741
        groups = [[o] if mode == "pooled" else [[l] for l in o] for o in others]  # noqa: E741
        width = 1 if mode == "pooled" else K
        shape = 2, parts, width, self.n
        alpha, beta = torch.zeros(shape, device=self.device, dtype=torch.float64)
        for k, own in enumerate(self.rows):
            centred = self._centre(signs[own])
            for group in groups[k]:
                removed = torch.cat([sources[l] for l in group])  # noqa: E741
                mask, forced = self._mark(removed), torch.zeros_like(signs)
                forced[removed] = signs[removed]
                slot = 0 if mode == "pooled" else group[0]
                beta[:, slot, own] = torch.stack(self._forward_parts(k, forced, mask, True))
                effect = torch.stack(self._reverse_parts(k, centred, mask))
                self._remember(_contrast(effect, self._signs), k, removed, removed)
                alpha[:, 0 if mode == "pooled" else k] += effect
        partners = [[0] if mode == "pooled" else o for o in others]
        return tuple(
            torch.stack([x[:, p][:, :, rows] for p, rows in zip(partners, sources, strict=True)], 1)
            .flatten(1) for x in (alpha, beta))  # fmt: skip

    @staticmethod
    def _monte_carlo_error(blocks, rounds, mode):
        """Standard error of ``sum(blocks) / rounds`` over new sources and signs.

        Only repeated rounds count.  With ``mode="pairs"`` the blocks of a round are independent
        and their variances add up; in the other modes only the total of a round repeats.
        """
        if rounds < 2:
            return math.nan
        raw = np.asarray(_exact_readings(blocks), dtype=object).reshape(rounds, -1)
        if any(isinstance(v, float) and not math.isfinite(v) for v in raw.flat):
            return math.nan
        if mode != "pairs":
            raw = raw.sum(axis=1, keepdims=True)
        # r * sum((x - mean(x))**2), exact even for overflowing individual rounds.
        scatter = rounds * sum(x*x for x in raw.flat) - sum(x*x for x in raw.sum(axis=0))
        variance = scatter / (rounds**2 * (rounds - 1))
        root = _ratio_value(variance, root=True)
        return check_variance("Monte Carlo error", root) if np.isfinite(root) else math.inf

    # ------------------------------------------------------------------- records of single runs
    def _row_key(self, rows=None):
        """Hash of what identifies the rows: their numbers, or else the bytes of ``y`` and ``X``."""
        if rows is None:
            self._ready()
            return _digest(self.y, self.X)
        rows = torch.as_tensor(rows, device="cpu")
        if rows.shape != (self.n,) or rows.dtype not in INTEGERS or len(rows.unique()) != self.n:
            raise ValueError("rows must be a vector with a different integer for every row of X")
        return _digest(rows)

    def record(
        self, seed: int, h: int | None = None, rounds: int = 2, check: int = 2,
        rows: Tensor | None = None, mode: str = "pairs",
    ) -> dict[str, Any]:  # fmt: skip
        """What :func:`compare` needs to know about this procedure, without its models or data.

        The sources and signs depend on ``seed`` only, not on the procedure, so any two records of
        the same rows with the same ``seed``, ``h``, ``rounds`` and ``mode`` can be compared later.
        They can be stored with ``torch.save`` or ``numpy.savez``.
        Formats 2 and 3 check structure and digest compatibility. They do not authenticate
        the origin or contents of a record.

        ``mode="pairs"`` reads every model once for every other fold, with only the sources of that
        fold out of the curvature: ``2 (K-1)`` passes over the K models and ``2 K (K-1) h`` numbers
        per round.  ``mode="pooled"`` removes the sources of all folds together: 2 passes and
        ``2 K h`` numbers, but a larger bias; see API_REFERENCE.md.

        Each learner refits ``check`` rows drawn using only the seed, plus up to ``check``
        distinct influential rows among the 64 retained entries. This costs up to four
        refits by default and none at ``check=0``. The shared draws let :func:`compare`
        check the difference itself. Missing diagnostics are stored as ``None``.
        A deletion whose true losses are not finite fails the check: the agreement is zero and its
        row of ``check_true`` is stored as zeros.

        The record of a :class:`PairedProbe` has format 3. Its ``loss``, ``alpha`` and ``beta``
        have a first axis of length two for the procedures, since their difference may not be
        representable. Reading a record accepts either format.

        Rows are recognised by a hash of ``y`` and ``X``: bytes, type and shape.  If the procedures
        use different features, pass ``rows`` to both records, a different integer for every row.
        """
        if mode not in ("pairs", "pooled"):
            raise ValueError("the mode of a record must be 'pairs' or 'pooled'")
        h = self.default_h() if h is None else _integer("h", h, 1, self.b)
        rounds, check = _integer("rounds", rounds, 1), _integer("check", check, 0)
        seed, key = _integer("seed", seed, 0), self._row_key(rows)
        kept = self._generator, self._growth, self._influential, self._support
        try:
            self._prepare(seed)
            designs = [self._draw_design(h) for _ in range(rounds)]
            common = [self._draw_point(designs[0][0], mode) for _ in range(check)]
            readings = [self._readings(*design, mode) for design in designs]
            linear, true, rounding = self._deletions(self._largest(check) + common)
            agreement = _worst(linear, true, rounding)
            adjoint, growth = self._adjoint_error(check), self._largest_growth()
            near = self._near_zero()
            learner = {
                "exchangeable": self.exchangeable, "symmetric": self._symmetric,
                "agreement": None if math.isnan(agreement[0]) else agreement,
                "adjoint": None if math.isnan(adjoint) else adjoint,
                "growth": None if math.isnan(growth) else growth,
                "near_zero": None if near == math.inf else near,
                "base_fits": self.K * self._learners, "refits": len(linear) * self._learners,
                "rounding": rounding[len(rounding) - check :],
            }  # fmt: skip
        finally:
            self._generator, self._growth, self._influential, self._support = kept
        drawn = [a.cpu() for sources, signs in designs for a in (*sources, signs.double())]
        alpha, beta = (torch.stack([r[i] for r in readings], 1).cpu() for i in (0, 1))
        pair = len(self._signs) > 1
        if pair:
            loss = torch.stack([x.detach().double() for x in self._loss_parts()]).flatten(1).cpu()
        else:
            alpha, beta, loss = alpha[0], beta[0], self.losses.detach().flatten().cpu().clone()
        true = torch.where(torch.isfinite(true).all(dim=1, keepdim=True), true, 0.)
        rec = {
            "meta": {"format": PAIR_FORMAT if pair else FORMAT, "n": self.n, "K": self.K,
                     "h": h, "rounds": rounds, "seed": seed, "mode": mode, "rows": key,
                     "design": _digest(*drawn)},
            "loss": loss,
            "alpha": alpha, "beta": beta,
            "check_linear": linear[len(linear) - check :], "check_true": true[len(true) - check :],
            "learner": learner,
        }  # fmt: skip

        _checked_record(rec)
        return rec

    def _loss_parts(self):
        """The held-out losses of every procedure, before any difference is rounded."""
        return [self.losses]

    def _largest_growth(self):
        return max((math.inf if math.isnan(g) else g for g in self._growth), default=math.nan)

    # --------------------------------------------------------------------------- true refits
    def refit_cross_term(self, m: int = 5) -> float:
        """The same sum from true deletions of ``m`` rows per fold: ``m K (K-1)`` refits.

        Nothing is linearised, and with ``m = b`` nothing is random either.  The result is ``nan``
        if the losses after a deletion are not finite.
        """
        m, K = _integer("m", m, 1, self.b), self.K
        sources = [self._draw_sources(fold, m) for fold in range(K)]
        sampled = np.arange(K * m).reshape(K, m)
        totals = _BlockSums(K * m)

        def block(k, other):
            columns = [self._change(k, j) for j in sources[other].tolist()]
            if not all(_is_finite(x) for x in columns):
                return None
            changes = _Dyadic(np.column_stack([_tensor_units(x) for x in columns]))
            rows = sources[k].cpu().numpy() - k * self.b
            return _centered_units(changes, rows)

        finite = True
        for k in range(K):
            for other in range(k):  # make every refit, so that their number is known
                blocks = block(k, other), block(other, k)
                finite = finite and None not in blocks
                if finite:
                    totals.add_pair(sampled[k], sampled[other], *blocks)
        if not finite:
            return math.nan
        return _reading(totals.mean(Fraction(self.b, m)))

    def _change(self, fold, j):
        """True change of the held-out losses of a fold: now, minus after the deletion of ``j``.

        Exact, or a tensor of ``nan`` if one of the losses is not finite.
        """
        return self._exact_change([self._losses_now(fold), self._losses_without(fold, j)], (1, -1))

    def _exact_change(self, losses, signs):
        if not all(_is_finite(x) for x in losses):
            return torch.full((self.b,), math.nan, dtype=torch.float64, device=self.device)
        return _Dyadic(_signed_sum([_tensor_units(x) for x in losses], signs))

    def _largest(self, number):
        """The deletions with the largest estimated effect: ``(tested fold, row, removed rows)``."""
        chosen: list[tuple[int, int, Tensor]] = []
        for _, fold, j, removed in self._influential:
            if len(chosen) < number and j not in [row for _, row, _ in chosen]:
                chosen.append((fold, j, removed))
        return chosen

    def _draw_point(self, sources, mode):
        """A random deletion among given sources, with the curvature it is read with."""
        fold, step, place = (
            int(torch.randint(0, top, (1,), generator=self._generator, device="cpu"))
            for top in (self.K, self.K - 1, len(sources[0]))
        )
        other = (fold + 1 + step) % self.K
        mixed = [rows for k, rows in enumerate(sources) if k != fold]
        removed = torch.cat(mixed) if mode == "pooled" else sources[other]
        return fold, int(sources[other][place]), removed

    def _deletions(self, chosen):
        """Centred effects of single deletions, one row each: linearised, true, rounding error."""
        linear, true, rounding = [torch.zeros(0, self.b, dtype=torch.float64, device="cpu")], [], []
        true += linear
        with self._smooth_score():
            for fold, j, removed in chosen:
                one = torch.zeros(self.n, device=self.device, dtype=self.dtype)
                one[j] = 1
                read = torch.stack(self._forward_parts(fold, one, self._mark(removed)))
                linear.append(_contrast(read, self._signs)[None].cpu())
                true.append(self._centre(self._change(fold, j))[None].cpu())
                rounding.append(self._rounding(fold))
        return torch.cat(linear), torch.cat(true), rounding

    def _adjoint_error(self, check=1, found=None):
        """Disagreement of the two recursions about the largest deletion, for the score in use."""
        found = self._influential if found is None else found
        if not check or not found:
            return math.nan
        _, fold, j, removed = found[0]
        one, mask = torch.zeros(self.n, device=self.device, dtype=self.dtype), self._mark(removed)
        one[j] = 1
        effect = self.forward(fold, one, mask)[0].double()
        size = float(effect.abs().max())
        if not 0 < size < math.inf:
            return math.nan
        expected = float((effect / size) @ effect)
        return abs(float(self.reverse(fold, effect / size, mask)[j]) - expected) / expected

    def check_against_refits(
        self, pairs: int = 2, h: int | None = None, mode: str = "pairs"
    ) -> tuple[float, float]:
        """Correlation and slope of a linearised against the true deletion of one row: the worst.

        Checked are the ``pairs`` rows with the largest effect found by the last
        :meth:`cross_term`, where the linearisation fails first, and one random row: one refit each.
        Both numbers are ``nan`` if no effect is above rounding error, zero if one is not finite.
        """
        if mode not in ("pairs", "ring", "pooled"):
            raise ValueError("mode must be 'pairs', 'ring' or 'pooled'")
        h = self.default_h() if h is None else _integer("h", h, 1, self.b)
        pairs = _integer("pairs", pairs, 1)
        chosen = self._largest(pairs)
        while len(chosen) <= pairs:
            chosen.append(self._draw_point([self._draw_sources(k, h) for k in range(self.K)], mode))
        return _worst(*self._deletions(chosen))

    # ------------------------------------------------------------------------------ interval
    def run(
        self, h: int | None = None, rounds: int | None = None, mode: str = "pairs", check: int = 2,
        fallback: int | str | None = None, tol: float = 0.3, max_rounds: int = 8,
        signed: bool = False,
    ) -> ProbeResult:  # fmt: skip
        """Estimate the variance of the estimate; ``mode`` is that of :meth:`cross_term`.

        Parameters
        ----------
        h
            Sources per fold; default ``ceil(1.5 sqrt(b))``, at most ``b / 2``.
        rounds
            Number of independent rounds.  By default start with 2 and add rounds until the Monte
            Carlo error of ``C`` is below ``tol * (D + C)``, at most ``max_rounds``.  One round is
            enough for large ``n``, but then its Monte Carlo error is unknown.
        check
            Number of influential rows refitted for the self-check, which adds one random row;
            0 switches it off.
        fallback
            What to do if a check fails, the recursion grows, or the estimate lies far outside its
            range.  By default only warn.  An integer replaces the estimate by
            :meth:`refit_cross_term` with this ``m``; ``"bound"`` replaces it by the upper bound
            ``C_max``. If the final estimate (including any requested refit) is
            nonfinite, the interval always uses ``C_max``.
        signed
            By default a negative estimate counts as zero: where the covariance is negative, the
            interval is then too long.  ``True`` uses its sign, with ``D + C`` cut off at zero.
        """
        K = self.K
        h = self.default_h() if h is None else _integer("h", h, 1, self.b)
        signed = check_bool("signed", signed)
        check, max_rounds = _integer("check", check, 0), _integer("max_rounds", max_rounds, 1)
        if fallback not in (None, "bound"):
            fallback = _integer("fallback", fallback, 1, self.b)
        tol = check_scalar("tol", tol)
        if tol < 0:
            raise ValueError("tol must be finite and nonnegative")
        done = min(2, max_rounds) if rounds is None else _integer("rounds", rounds, 1)
        self._ready()
        parts = self._loss_parts()
        pair = parts if len(parts) > 1 else None
        estimate, D = _moments(self.losses, pair, self._signs)
        cap = covariance_cap(K, self.b) if self.exchangeable else K - 1
        C_max = variance_value(D, cap)
        blocks = _exact_readings(self.cross_term(h, done, mode))
        while True:
            C = _reading(_total(blocks) / done)
            C_se = self._monte_carlo_error(blocks, done, mode)
            used = min(max(C, -D if signed else 0.0), C_max)
            scale = max(D, abs(used), C_se) or 1.0
            small = np.isfinite(C_se) and C_se / scale <= tol * (D / scale + used / scale)
            enough = small and not _thin(self._support)
            if rounds is not None or done >= max_rounds or not np.isfinite(C) or enough:
                break
            blocks += self._one_round(h, mode, done)
            done += 1
        correlation = slope = math.nan
        if check:
            correlation, slope = self.check_against_refits(check, h, mode)
        adjoint, growth = self._adjoint_error(check), self._largest_growth()
        notes = _doubts(correlation, slope, adjoint, growth, check) + _far_off(D, C, C_max)
        method, extra = "trajectory", (check + 1) * self._learners if check else 0
        if fallback is not None and any(note != NO_EFFECT for note in notes):
            C_se = math.nan
            if fallback == "bound":
                method = "bound"
            else:
                C, method = self.refit_cross_term(fallback), "refit"
                extra += fallback * K * (K - 1) * self._learners
        return _result(
            self.losses, estimate, D, C, C_se, C_max, signed, method, notes, self._support,
            self._near_zero(), h, pair=pair, signs=self._signs,
            exchangeable=self.exchangeable, rounds=done,
            _cap_factor=cap,
            n_base_fits=K * self._learners, n_extra_fits=extra, pair_correlation=correlation,
            pair_slope=slope, separate_checks=(), adjoint_error=adjoint, growth=growth,
        )  # fmt: skip

    def _near_zero(self) -> float:
        """Held-out rows that carry the derivative of the score, where that is not all of them."""
        if not hasattr(self.score, "bandwidth"):
            return 0 if self._flat else math.inf
        return sum(int((self._margins(k).abs() < self._width(k)).sum()) for k in range(self.K))


class PairedProbe(CVProbe):
    """Compare two training procedures on the same folds: average risk of ``a`` minus that of ``b``.

    ``a`` and ``b`` are :class:`CVProbe` objects on the same rows in the same order.  Both use the
    same sources and signs, so what the two procedures have in common cancels.

    rows
        By default both must hold the same ``X`` and ``y``.  If their features differ, pass
        ``rows=(numbers of the rows of a, numbers of the rows of b)``, see :meth:`CVProbe.record`.
    exchangeable
        The sharper bound needs both procedures *together* to treat all rows alike.  That is known
        if both do so by construction (full batches, one start, no noise).  Declaring it for each
        of them does not count: two random procedures may share random numbers in a way that breaks
        the symmetry of the pair.  If yours do not, pass ``True`` here.
    """

    _learners = 2
    _signs = (1, -1)

    def __init__(
        self, a: CVProbe, b: CVProbe, seed: int = 0, *,
        rows: tuple[Tensor, Tensor] | None = None, exchangeable: bool | None = None,
    ):  # fmt: skip
        if isinstance(a, PairedProbe) or isinstance(b, PairedProbe):
            raise TypeError("nested PairedProbe instances are not supported")
        if a.n != b.n or a.K != b.K or a.device != b.device:
            raise ValueError("both procedures must use the same rows and the same folds")
        numbers = (None, None) if rows is None else rows
        keys = {p._row_key(r) for p, r in zip((a, b), numbers, strict=True)}
        if len(keys) > 1:
            raise ValueError("both procedures need the same rows in the same order: " + ROWS_HINT)
        self.probes, self._key = (a, b), keys.pop()
        self.n, self.K, self.b, self.L = a.n, a.K, a.b, a.L
        self.device, self.dtype, self.rows = a.device, torch.float64, a.rows
        self._declare(a._symmetric and b._symmetric, exchangeable)
        self._loss_pair = (a.losses, b.losses)
        self.losses = a.losses.double() - b.losses.double()  # display only
        self._prepare(seed)

    def _ready(self):
        for probe in self.probes:
            probe._ready()

    def _row_key(self, rows=None):
        return self._key if rows is None else super()._row_key(rows)

    def _loss_parts(self):
        return list(self._loss_pair)

    def _passes(self, fold, signs, removed, growth=False):
        out = []
        for probe in self.probes:
            kept, probe._growth = probe._growth, self._growth
            try:
                out.append(probe.forward(fold, signs, removed, growth))
            finally:
                probe._growth = kept
        return out

    def forward(self, fold, signs, removed, growth=False):
        """The rounded difference. The estimate of ``C`` centres both readings first."""
        (x, U), (z, V) = self._passes(fold, signs, removed, growth)
        return x.double() - z.double(), (U, V)

    def _forward_parts(self, *args):
        return [self._centre(x) for x, _ in self._passes(*args)]

    def reverse(self, fold, weights, removed):
        """:meth:`CVProbe.reverse` of ``a`` minus that of ``b``."""
        a, b = self._reverse_parts(fold, weights, removed)
        return a - b

    def _reverse_parts(self, fold, weights, removed):
        return [p.reverse(fold, weights, removed) for p in self.probes]

    def refit(self, fold, drop=None):
        """Final parameters of ``a`` and of ``b`` trained again, see :meth:`CVProbe.refit`."""
        return tuple(p.refit(fold, drop) for p in self.probes)

    def _losses_now(self, fold):
        a, b = (p._losses_now(fold).double() for p in self.probes)
        return a - b

    def _losses_without(self, fold, j):
        a, b = (p._losses_without(fold, j).double() for p in self.probes)
        return a - b

    def _change(self, fold, j):
        return self._exact_change([probe._change(fold, j) for probe in self.probes], self._signs)

    def _rounding(self, fold):
        return sum(p._rounding(fold) for p in self.probes)

    def _adjoint_error(self, check=1):
        """The larger of the errors of both procedures, each by itself."""
        errors = [p._adjoint_error(check, self._influential) for p in self.probes]
        return max((e for e in errors if not math.isnan(e)), default=math.nan)

    def _near_zero(self):
        return min(p._near_zero() for p in self.probes)

    @contextmanager
    def _smooth_score(self):
        with self.probes[0]._smooth_score(), self.probes[1]._smooth_score():
            yield


def compare(
    a: dict[str, Any], b: dict[str, Any] | None = None, *,
    exchangeable: bool | None = None, signed: bool = False,
) -> ProbeResult:  # fmt: skip
    """Interval for the risk of ``a`` minus the risk of ``b``, from records made at any time.

    ``a`` and ``b`` come from :meth:`CVProbe.record`; ``compare(a)`` is the interval for ``a``
    alone. Formats 2 and 3 check the structure and compare metadata and digests for
    rows, folds, modes, sources and signs. They provide no cryptographic provenance.
    The record of a :class:`PairedProbe` already is a difference, and ``compare(record)`` equals
    its :meth:`~CVProbe.run` for the same sources and signs.

    ``pair_correlation`` and ``pair_slope`` belong to the difference, at the rows that both records
    refitted.  The checks of each procedure by itself are in ``separate_checks``; passing both says
    nothing about the difference.  ``exchangeable`` is that of :class:`PairedProbe`, ``signed`` that
    of :meth:`CVProbe.run`.
    """
    signed = check_bool("signed", signed)
    records = [_checked_record(r) for r in ((a,) if b is None else (a, b))]
    metas, learners = ([r[key] for r in records] for key in ("meta", "learner"))
    different = [key for key in META_FIELDS if key != "format" and metas[0][key] != metas[-1][key]]
    if different:
        hint = f" ({ROWS_HINT})" if "rows" in different else ""
        raise ValueError(f"the records do not match: different {', '.join(different)}{hint}")
    n, K, h, rounds = (metas[0][key] for key in ("n", "K", "h", "rounds"))
    common = min(len(r["check_linear"]) for r in records)

    def value(key, rows=None):
        first, *second = (r[key][:rows].double() for r in records)
        return first - second[0] if second else first

    size = n // K
    signs = [s * t for s, r in zip((1, -1), records, strict=False)
             for t in ((1, -1) if len(r["loss"]) > 1 else (1,))]
    pair = [x.reshape(K, -1) for r in records for x in r["loss"]]
    losses = _contrast(torch.stack([x.double() for x in pair]), signs)
    if len(pair) == 1:
        losses, pair = pair[0].double(), None
    alpha, beta = (torch.cat([r[key] for r in records]) for key in ("alpha", "beta"))
    totals, support = _product_totals(alpha, beta, Fraction(size**2, h**2 * n), signs)
    known = [x["exchangeable" if b is None else "symmetric"] for x in learners]
    exchangeable, (estimate, D) = _declared(exchangeable, all(known)), _moments(losses, pair, signs)
    cap = covariance_cap(K, size) if exchangeable else K - 1
    C, C_max = _reading(_total(totals) / rounds), variance_value(D, cap)
    C_se = CVProbe._monte_carlo_error(totals, rounds, "records")
    own = [tuple(x["agreement"]) for x in learners]
    correlation, slope, notes = *own[0], []
    if b is not None:
        rounding = [sum(r) for r in zip(*(x["rounding"][:common] for x in learners), strict=True)]
        linear, true = (value(key, common) for key in ("check_linear", "check_true"))
        correlation, slope = _worst(linear, true, rounding)
        notes += _doubts(correlation, slope, math.nan, math.nan, common)
        if not common and any(x["refits"] for x in learners):
            notes.append("one record was made with check=0: the difference was not checked")
    for name, x in zip(("first", "second"), learners, strict=False):
        found = _doubts(*x["agreement"], x["adjoint"], x["growth"], x["refits"])
        notes += found if b is None else [f"{name} record by itself: {note}" for note in found]

    def largest(key):
        return max((x[key] for x in learners if not math.isnan(x[key])), default=math.nan)

    return _result(
        losses, estimate, D, C, C_se, C_max, signed, "records", notes + _far_off(D, C, C_max),
        support, min(x["near_zero"] for x in learners), h,
        pair=pair, signs=signs, exchangeable=exchangeable, rounds=rounds, _cap_factor=cap,
        n_base_fits=sum(x["base_fits"] for x in learners),
        n_extra_fits=sum(x["refits"] for x in learners), pair_correlation=correlation,
        pair_slope=slope, separate_checks=() if b is None else tuple(own),
        adjoint_error=largest("adjoint"), growth=largest("growth"),
    )  # fmt: skip


def _checked_learner(raw, n, K, h, rounds, mode):
    """Validate fit counts and diagnostic domains. None denotes an unmeasured diagnostic."""
    x = dict(raw)
    fields = {"exchangeable", "symmetric", "base_fits", "refits", "rounding",
              "agreement", "adjoint", "growth", "near_zero"}
    if set(x) != fields or not all(isinstance(x[k], bool) for k in ("exchangeable", "symmetric")):
        raise ValueError("invalid learner fields")
    if x["symmetric"] and not x["exchangeable"]:
        raise ValueError("inconsistent symmetry")
    base = _integer("base_fits", x["base_fits"], K, 2 * K)
    refits = _integer("refits", x["refits"], 0)
    if not isinstance(x["rounding"], list | tuple):
        raise ValueError("invalid rounding")
    checks = len(x["rounding"])
    units = base // K
    x["base_fits"], x["refits"] = base, refits
    extra = refits // units - checks
    # Each source can occur once per other model per round. Even when
    # repeated rows fill the retained list, it takes at least this many
    # distinct sources to supply its entries. _largest deduplicates by row.
    groups = K - 1 if mode == "pairs" else 1
    group_size = h if mode == "pairs" else h * (K - 1)
    retained = min(_MAX_INFLUENTIAL, rounds * K * groups * min(group_size, _TOP_PER_GROUP))
    multiplicity = rounds * (K - 1)
    minimum = min(checks, (retained + multiplicity - 1) // multiplicity)
    maximum = min(checks, n, K * h * rounds, retained)
    if base % K or refits % units or not minimum <= extra <= maximum:
        raise ValueError("inconsistent fit counts")
    x["rounding"] = [check_scalar("rounding", v) for v in x["rounding"]]
    if any(v < 0 for v in x["rounding"]):
        raise ValueError("negative rounding")
    if not checks and (x["agreement"] is not None or x["adjoint"] is not None):
        raise ValueError("unexpected self-check")
    if x["agreement"] is None:
        x["agreement"] = (math.nan, math.nan)
    else:
        if not isinstance(x["agreement"], list | tuple):
            raise ValueError("invalid agreement")
        corr, slope = x["agreement"]
        corr = check_scalar("correlation", corr)
        if abs(corr) > 1 + 1e-12:
            raise ValueError("invalid correlation")
        x["agreement"] = (corr, check_scalar("slope", slope))
    for key in ("adjoint", "growth"):
        if x[key] is None:
            x[key] = math.nan
        else:
            x[key] = check_scalar(key, x[key])
            if x[key] < 0:
                raise ValueError(f"negative {key}")
    near = x["near_zero"]
    x["near_zero"] = math.inf if near is None else _integer("near_zero", near, 0, n)
    return x


def _checked_record(record):
    """Apply the same format, count and tensor checks to either side, also after loading."""
    try:
        if "meta" not in record:
            raise ValueError("missing format metadata")
        meta = _plain(record["meta"])
        if set(meta) != set(META_FIELDS) or _integer("format", meta["format"], 0) not in (
                FORMAT, PAIR_FORMAT):
            raise ValueError(f"expected format {FORMAT}, or {PAIR_FORMAT} for a pair, "
                             "and all metadata fields")
        K = _integer("K", meta["K"], 2)
        n = _integer("n", meta["n"], 2 * K)
        b, remainder = divmod(n, K)
        if remainder:
            raise ValueError("n must equal K times the fold size")
        h = _integer("h", meta["h"], 1, b)
        rounds = _integer("rounds", meta["rounds"], 1)
        seed = _integer("seed", meta["seed"], 0, 2**64 - 1)
        mode = meta["mode"]
        if not isinstance(mode, str) or mode not in ("pairs", "pooled"):
            raise ValueError("invalid record mode")
        for key in ("rows", "design"):
            if not isinstance(meta[key], str) or not re.fullmatch("[0-9a-f]{64}", meta[key]):
                raise ValueError(f"different {key} digest format")
        learner = _checked_learner(_plain(record["learner"]), n, K, h, rounds, mode)
        parts = learner["base_fits"] // K
        if meta["format"] != (PAIR_FORMAT if parts > 1 else FORMAT):
            raise ValueError("the format disagrees with the number of procedures; make records "
                             "of a pair again if they date from an earlier version")
        metadata = dict(meta, format=int(meta["format"]), K=K, n=n, h=h, rounds=rounds, seed=seed)
        out = {"meta": metadata, "learner": learner}
        readings = K * h * (1 if mode == "pooled" else K - 1)
        checks = len(learner["rounding"])
        shapes = {"loss": (n,), "alpha": (rounds, readings), "beta": (rounds, readings)}
        if parts > 1:
            shapes = {key: (parts, *shape) for key, shape in shapes.items()}
        several = set(shapes)
        shapes |= {"check_linear": (checks, b), "check_true": (checks, b)}
        if set(record) != set(out) | set(shapes):
            raise ValueError("unexpected or missing record fields")
        for key, shape in shapes.items():
            value = record[key]
            if not isinstance(value, Tensor | np.ndarray):
                raise ValueError(f"{key} must be a tensor or array")
            t = torch.as_tensor(value, device="cpu")
            dtypes = (torch.float32, torch.float64) if key == "loss" else (torch.float64,)
            if (t.shape != shape or t.layout != torch.strided or t.dtype not in dtypes
                    or not bool(torch.isfinite(t).all())):
                raise ValueError(f"{key} must be finite floating point with shape {shape}")
            # From here on the first axis of the readings is always the procedure.
            out[key] = t.detach()[None] if key in several and parts == 1 else t.detach()
        return out
    except (KeyError, AttributeError, IndexError, TypeError, RuntimeError,
            OverflowError, ValueError) as exc:
        raise ValueError(f"damaged record: {exc}") from exc


# ------------------------------------------------------------------- from estimates to a result
class _Readings(list):
    """Expose the numeric list API while retaining exact blocks for inference."""

    def __init__(self, blocks):
        self.exact = blocks
        super().__init__(_reading(x) for x in blocks)


def _exact_readings(blocks):
    if isinstance(blocks, _Readings):
        return blocks.exact
    result = []
    for value in blocks:
        if isinstance(value, Fraction):
            result.append(value)
        elif isinstance(value, int | np.integer):
            result.append(Fraction(int(value)))
        elif np.isfinite(value):
            result.append(Fraction(*value.as_integer_ratio()))
        else:
            result.append(math.nan)
    return result


def _signed_sum(parts, signs):
    return sum(int(sign) * part for sign, part in zip(signs, parts, strict=True))


def _contrast(parts, signs):
    """The signed sum over the first axis in float64, for display and for ranking."""
    return _signed_sum(parts, signs) if len(signs) > 1 else parts[0]


def _is_finite(x):
    return isinstance(x, _Dyadic) or bool(torch.isfinite(x).all())


def _product_totals(alpha, beta, factor, signs=(1,)):
    """Exact dot products along the last axis of signed sums over the first axis."""
    def units(x):
        parts, unit = _integer_array(x.detach().cpu().numpy())
        return _signed_sum(parts, signs), unit

    if not (_is_finite(alpha) and _is_finite(beta)):
        # Diverged live trajectories use the documented nonfinite fallback.
        shape = alpha.shape[1:-1]
        return (np.full(shape, math.nan) if shape else math.nan), (0, alpha[0].numel())
    a, da = units(alpha)
    b, db = units(beta)
    products = a * b
    totals = products.sum(axis=-1) * (Fraction(factor) / (da * db))
    return totals, (np.count_nonzero(products), products.size)


def _total(blocks):
    # Fraction + nan first converts the fraction to float, which may overflow.
    if any(isinstance(v, float) and not math.isfinite(v) for v in blocks):
        return math.nan
    return sum(blocks)


def _reading(value):
    """Keep nonfinite trajectory estimates for the upper-bound fallback."""
    if isinstance(value, Fraction):
        value = _ratio_value(value)
    return check_variance("trace", value) if np.isfinite(value) else float(value)


def _residuals(x, *, loo=False):
    """Apply the same last-axis fold contrasts to probe readings and refits."""
    block = x.detach().double().reshape(-1, x.shape[-1]).cpu().numpy()
    centered = _center_columns(block.T, loo=loo)
    return torch.from_numpy(centered.T).reshape(x.shape).to(x.device)


def _tensor_units(x):
    if isinstance(x, _Dyadic):
        return x.data
    return _dyadic(x.detach().double().cpu().numpy())


def _moments(losses: Tensor, pair=None, signs=(1, -1)) -> tuple[float, float]:
    """Subtract paired observations before forming exact fold sums and squares."""
    inputs = (losses,) if pair is None else pair
    if not all(bool(torch.isfinite(x).all()) for x in inputs):
        raise FloatingPointError("the held-out losses are not finite: training diverged")
    units = [_tensor_units(x) for x in inputs]
    values = units[0] if pair is None else _signed_sum(units, signs)
    variance = _scatter(values, _UNIT)
    D = _ratio_value(variance)
    # Single-procedure records retain their original tensor-mean range
    # contract. A paired mean is a contrast of the two unrounded totals.
    if pair is None:
        estimate = float(losses.double().mean())
    else:
        try:
            estimate = float(Fraction(sum(values.flat), _UNIT * values.size))
        except OverflowError as exc:
            raise FloatingPointError("the paired mean exceeds the float64 range") from exc
    if (D == 0 and variance) or not math.isfinite(estimate) or not np.isfinite(D):
        raise FloatingPointError("the held-out losses are too large or too small to compute their "
                                 "mean and variance: rescale the score")
    return estimate, check_variance("D", D)


def _display(value):
    """Format squared units without narrowing extended exponents to float64."""
    if isinstance(value, np.longdouble):
        return np.format_float_scientific(value, precision=2, trim="-")
    return f"{value:.3g}"


def _result(losses, estimate, D, C, C_se, C_max, signed, method, notes, support, near, h,
            pair=None, signs=(1, -1), **facts):
    """Clip ``C`` to its range, replace it if it is not finite, and add the remarks."""
    notes = list(notes)
    if not np.isfinite(C) and method != "bound":
        method = "bound"
        notes.append("no finite estimate of C: the interval uses the upper bound C_max")
    used = C_max if method == "bound" else min(max(C, -D if signed else 0.0), C_max)
    sampled, b = method in ("trajectory", "records"), losses.shape[1]
    noise = 0.0 if np.isnan(C_se) or not sampled else C_se
    mean = None
    if pair is None:
        errors, tails = _effective_errors(losses)
        extrema = float(losses.min()), float(losses.max())
        nonnegative = extrema[0] >= 0
    else:
        values = _signed_sum([_tensor_units(x) for x in pair], signs).ravel()
        mean = Fraction(sum(values), _UNIT * values.size)
        centered = values.size * values - sum(values)
        scaled = np.asarray(centered / (max(abs(centered)) or 1), dtype=float)
        errors, tails = _effective_errors(torch.from_numpy(scaled))
        extrema = Fraction(min(values), _UNIT), Fraction(max(values), _UNIT)
        nonnegative = extrema[0] >= 0
    if sampled and h > b // 2:
        notes.append(f"h = {h} is more than half a fold: the sources leave the curvature together, "
                     "so C is biased, not more exact")
    if sampled and _thin(support):
        notes.append(f"only {support[0]} of {support[1]} products of readings are not zero: C and "
                     "its Monte Carlo error C_se rest on them")
    if noise > 0.35 * D:
        notes.append(f"large Monte Carlo error ({_display(noise)}, D = {_display(D)}): "
                     "raise max_rounds")
    if sampled and facts["rounds"] < 2:
        notes.append("one round: the Monte Carlo error of C is unknown")
    scale = variance_scale(D, used) if np.isfinite(used) else 1.
    total = D / scale + used / scale
    if signed and D > 0 and total < max(0.2 * (D / scale), 2 * (noise / scale)):
        notes.append(f"the signed variance D + C = {_display(variance_value(total, scale))} "
                     "is close to zero "
                     f"(D = {_display(D)}, "
                     f"C_se = {_display(C_se)}): the interval may be far too short; raise rounds")
    if D == 0:
        notes.append("all held-out losses of a fold are equal: the interval means nothing without "
                     "interval(loss_bounds=(lo, hi))")
    last, hint = math.inf, "use interval(log=True)" if nonnegative else "the interval may be short"
    for size, kind in ((errors, "skewed"), (tails, "heavy-tailed")) if D > 0 else ():
        if size < 5 <= last:
            notes.append(f"{kind} losses, a few rows carry them ({size:.1f} effective errors): D "
                         "itself is unreliable and the interval too short, whatever the method")
        elif size < 30 <= last:
            notes.append(f"{kind} losses ({size:.0f} effective errors): {hint}")
        last = size
    if near < 10:
        why = "with a margin near zero" if near else "and is zero elsewhere: see zero_one"
        notes.append(f"the derivative of the score, and with it C, rests on {near} rows {why}")
    return ProbeResult(
        estimate=estimate, n=losses.numel(), D=D, C=used, C_raw=C, C_se=C_se, C_max=C_max,
        signed=signed, h=h, method=method, effective_errors=errors, effective_tails=tails,
        nonnegative=nonnegative, warnings=tuple(notes), _mean=mean, _K=len(losses),
        _extrema=extrema, **facts,
    )  # fmt: skip


def _effective_errors(losses: Tensor) -> tuple[float, float]:
    """``n / skewness**2`` and ``n / excess kurtosis``: no unit or zero point enters."""
    x = _residuals(losses.flatten())
    size = float(x.abs().max())
    if not size:
        return 0.0, 0.0
    x = x / size
    second, third, fourth = (float((x**p).mean()) for p in (2, 3, 4))
    squared, excess = third**2 / second**3, fourth / second**2 - 3
    return len(x) / max(squared, 1e-300), len(x) / max(excess, 1e-300)


# ------------------------------------------------------------------------------------ warnings
NOT_LINEAR = ("an optimizer with adjoint must have a linear update, the same as its smooth_update, "
              "and adjoint must be the transpose; if update clips or rescales the gradient, give "
              "only init and update")  # fmt: skip
ROWS_HINT = ("X and y are compared byte by byte; if only the features differ, pass rows=, a "
             "different integer for every row, for both")  # fmt: skip


def _misfit(correlation: float, slope: float) -> float:
    """How badly a linearised deletion misses the true one; from 1 on it fails."""
    if slope <= 0:
        return math.inf
    size = math.log(slope)
    return max((1 - correlation) / 0.4, size / math.log(2), size / math.log(0.7))


def _doubts(correlation, slope, adjoint, growth, checked) -> list[str]:
    """Reasons not to trust the recursions.  Numbers that were not measured are ``nan``."""
    found = []
    if checked and math.isnan(correlation):
        found.append(NO_EFFECT)
    if _misfit(correlation, slope) >= 1:
        found.append(f"the linearisation misses true deletions (worst row: correlation "
                     f"{correlation:.2f}, slope {slope:.2f}): train for fewer steps, or use a "
                     "fallback")
    if adjoint > 0.01:
        found.append(f"the forward and the reverse recursion disagree by {adjoint:.1%}: a wrong "
                     "derivative, or rounding errors that grow; use float64 or a fallback")
    if growth > 3:
        found.append(f"the recursion grows (ratio {growth:.1f} > 3): use se_upper or fallback")
    return found


NO_EFFECT = "the rows checked have no effect above rounding error: the self-check says nothing"


def _far_off(D, C, C_max) -> list[str]:
    if -D <= np.longdouble(C) / 1.5 <= C_max:
        return []
    return [f"C = {_display(C)} is far outside its estimated range "
            f"[{_display(-D)}, {_display(C_max)}]: too few "
            "sources or rounds, a linearisation that fails, or a bound that does not apply"]


def _thin(support) -> bool:
    """Most products are zero and few are left: their spread says little about the noise."""
    return support[0] < min(30, support[1] / 2)


def _agreement(linear: Tensor, true: Tensor, rounding: float) -> tuple[float, float]:
    """Correlation and slope of the linearised effects of one deletion against the true ones."""
    a, z = float(linear.abs().max()), float(true.abs().max())
    if not (math.isfinite(a) and math.isfinite(z)):
        return 0.0, 0.0
    if max(a, z) <= rounding:
        return math.nan, math.nan
    if a == 0 or z == 0:
        return 0.0, 0.0
    x, y = linear.double() / a, true.double() / z
    xy, xx, yy = float(x @ y), float(x @ x), float(y @ y)
    return xy / math.sqrt(xx * yy), xy / yy * (a / z)


def _worst(linear, true, rounding) -> tuple[float, float]:
    """The agreement of the deletion that fits worst, among those with an effect."""
    found = [_agreement(*row) for row in zip(linear, true, rounding, strict=True)]
    found = [pair for pair in found if not math.isnan(pair[0])]
    return max(found, key=lambda pair: _misfit(*pair), default=(math.nan, math.nan))


# ------------------------------------------------------------------------------------- helpers
def _declared(exchangeable: bool | None, known: bool) -> bool:
    if not (exchangeable is None or isinstance(exchangeable, bool | np.bool_)):
        raise ValueError("exchangeable must be None, True or False")
    return known if exchangeable is None else bool(exchangeable)


class _Update(NamedTuple):
    """Difference of two successive parameter trees, in the next narrower precision."""

    small: PyTree  # relative to the largest entry of each tensor
    scale: PyTree

    @classmethod
    def of(cls, before, after):
        def scale(p, q):
            size = (p - q).abs().max() if p.numel() else p.new_zeros(())
            return torch.where(size > 0, size, 1.0).to(p.dtype)

        def small(p, q, a):
            return ((p - q) / a).to(torch.float32 if p.dtype == torch.float64 else torch.float16)

        sizes = tree_map(scale, before, after)
        return cls(tree_map(small, before, after, sizes), sizes)


def _own(params: PyTree, device: torch.device) -> PyTree:
    """A private copy of the initial parameters, which must be independent of each other."""
    leaves = tree_leaves(params)
    kinds = {(a.dtype, a.device) if torch.is_tensor(a) else type(a) for a in leaves}
    if kinds not in ({(torch.float32, device)}, {(torch.float64, device)}):
        raise ValueError(f"params must be a pytree of tensors, all float32 or all float64, on the "
                         f"device of X ({device}); got {kinds}")
    if any(not a.is_leaf for a in leaves):
        raise ValueError("a parameter was computed from other tensors: pass those instead, and "
                         "compute it inside loss and score")
    frozen = [a for a in leaves if not a.requires_grad]
    if 0 < len(frozen) < len(leaves) or any(isinstance(a, torch.nn.Parameter) for a in frozen):
        raise ValueError("some parameters have requires_grad=False, but every entry of params is "
                         "trained: use the frozen ones inside loss and score, not in params")
    # Separate wrappers of overlapping NumPy slices can have different base pointers.
    storage = [a.untyped_storage() for a in leaves if a.numel()]
    spans = sorted((s.data_ptr(), s.data_ptr() + s.nbytes()) for s in storage)
    if any(start < prev[1] for prev, (start, _) in zip(spans, spans[1:], strict=False)):
        raise ValueError("two entries of params share memory. A weight used twice must be passed "
                         "once and used twice inside loss and score; clone() separate parameters")
    return tree_map(lambda a: a.detach().clone(), params)


def _altered_arithmetic(device: torch.device) -> bool:
    try:
        autocast = torch.is_autocast_enabled(device.type)
    except TypeError:  # before PyTorch 2.4
        autocast = torch.is_autocast_enabled() or torch.is_autocast_cpu_enabled()
    return autocast or torch.is_inference_mode_enabled()


def _digest(*tensors: Tensor) -> str:
    """Hash of the raw bytes of tensors, with their types and shapes."""
    digest = hashlib.sha256()
    for a in tensors:
        a = a.detach().cpu().contiguous()
        digest.update(f"{a.dtype} {tuple(a.shape)};".encode())
        size = a.numel() * a.element_size()
        if size:
            digest.update((ctypes.c_char * size).from_address(a.data_ptr()))
    return digest.hexdigest()


def _plain(value: Any) -> dict[str, Any]:
    """A dictionary, also after ``numpy.load``, which wraps it in an array."""
    if isinstance(value, np.ndarray) and value.ndim == 0:
        value = value.item()
    if not isinstance(value, dict):
        raise ValueError("expected a dictionary")
    return value


def _integer(name: str, value: Any, low: int, high: float = math.inf) -> int:
    value = check_count(name, value, low)
    if value > high:
        raise ValueError(f"{name} must be at most {high}")
    return value


def _pairs(a: PyTree, b: PyTree):
    return zip(tree_leaves(a), tree_leaves(b), strict=True)


def _norm(tree: PyTree) -> Tensor:
    """Euclidean norm in double precision, scaled so that no square overflows or vanishes."""
    leaves = [a for a in tree_leaves(tree) if a.numel()]
    size = torch.stack([a.abs().max() for a in leaves]).max().double()
    scale = torch.where(size > 0, size, 1.0)
    return size * torch.sqrt(sum(((a.double() / scale) ** 2).sum() for a in leaves))


def _ratio(size: Tensor, bound: Tensor) -> Tensor:
    return torch.where(bound > 0, size / bound, torch.zeros_like(bound))


def _random_like(tree: PyTree, generator: torch.Generator) -> PyTree:
    """Random numbers, in every tensor of the size of its entries (or of all, where it is zero)."""
    overall = float(_norm(tree)) / math.sqrt(sum(a.numel() for a in tree_leaves(tree))) or 1.0

    def draw(a):
        size = float(_norm(a)) / math.sqrt(a.numel()) if a.numel() else 0.0
        noise = torch.randn(a.shape, generator=generator, device="cpu", dtype=a.dtype)
        return noise.to(a.device) * (size or overall)

    return tree_map(draw, tree)


def _close(a: PyTree, b: PyTree) -> bool:
    """Equal up to rounding, tensor by tensor."""
    return all(
        x.shape == y.shape
        and float((x - y).abs().max()) <= 1e-3 * max(float(x.abs().max()), float(y.abs().max()))
        for x, y in _pairs(a, b) if x.numel()
    )  # fmt: skip
