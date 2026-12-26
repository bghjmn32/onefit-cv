r"""Two-layer networks with all weights trained by a few full-batch gradient steps.

``f(x) = sum_r a_r tanh(w_r' x)`` starts from fixed ``(W_0, a_0)`` and takes ``steps`` gradient
steps of size ``tau`` on the average training loss.

After **one** step the weights are linear in the training points, so removing a point is a
rank-one change of ``W`` plus a shift of ``a`` and every deletion is exact.  After several steps
:class:`TrajectoryNet` propagates a first-order deletion along the training path, removing the
deleted point from the curvature at each step. Combine it with
``cv_trace(..., method="subsample")`` to correct the remaining error by a few refits.
"""

from __future__ import annotations

import warnings
from copy import copy
from fractions import Fraction
from math import frexp
from numbers import Rational

import numpy as np
from scipy.special import expit

from .._checks import (
    check_bool,
    check_count,
    check_finite,
    check_response,
    check_scalar,
    nominal_count,
    variance_mean,
)
from ..core import _center_columns, _Dyadic, _fold_table, _integer_array
from .base import FoldFit, Model, signed_labels
from .glm import margin_loss

__all__ = ["OneStepNet", "TrajectoryNet", "one_step_trace"]


def _refit_agreement(linear, exact, loss_scale=0.):
    """Within-fold correlation and slope of linear on exact, in separate units."""
    linear, exact = (np.asarray(x, dtype=np.longdouble) for x in (linear, exact))
    a, b = (_center_columns(x).ravel() for x in (linear, exact))
    sa, sb = np.max(np.abs(a)), np.max(np.abs(b))
    scale = max(loss_scale, np.abs(linear).max(), np.abs(exact).max())
    tolerance = 8 * np.finfo(float).eps * scale
    if max(sa, sb) <= tolerance and np.max(np.abs(linear - exact)) <= tolerance:
        # No distinguishable contrast: report agreement, not a fitted coefficient.
        return 1., 1., False
    if not sa or not sb:
        return 0., 0., True
    u, v = a / sa, b / sb
    correlation = (u / np.linalg.norm(u)) @ (v / np.linalg.norm(v))
    slope = (u @ v) / (v @ v) * sa / sb
    return float(np.clip(correlation, -1., 1.)), check_scalar("refit slope", slope), True


def _forward(X, W, a, hard):
    # For hard margins keep the reduction order independent of the batch size.
    if hard:
        h = np.tanh(np.einsum("md,rd->mr", X, W))
        return h, np.einsum("mr,r->m", h, a)
    h = np.tanh(X @ W.T)
    return h, h @ a


def _near_subnormal(x):
    return (x != 0) & (abs(x) < np.finfo(float).tiny / np.finfo(float).eps)


def _first_step(initial, tau, size, *factors, hard):
    """Multiply exact binary factors and remove each row before rounding weights.

    The products and sums are exact for the binary64 factors that are passed in.
    The factors themselves (tanh, expit and residuals) carry their usual rounding.
    """
    start, unit = _integer_array(initial)
    numerator, denominator = tau.as_integer_ratio()
    denominator *= size
    arrays = []
    for factor in factors:
        values, scale = _integer_array(factor)
        arrays.append(values)
        denominator *= scale
    # Broadcast views only. Materialize integer products one coordinate at a time.
    arrays = np.broadcast_arrays(*arrays)
    full = np.empty_like(initial)
    deleted = np.empty(arrays[0].shape)
    shifts = np.empty_like(deleted) if hard else None
    for index in np.ndindex(initial.shape):
        column = (slice(None), *index)
        updates = numerator * arrays[0][column]
        for values in arrays[1:]:
            updates *= values[column]
        if hard:
            try:
                shifts[column] = updates / denominator
            except OverflowError as exc:
                raise ValueError("one-step updates exceed the float64 range") from exc
        updates *= unit
        total = start[index] * denominator + sum(updates)
        try:
            full[index] = total / (unit * denominator)
            deleted[column] = (total - updates) / (unit * denominator)
        except OverflowError as exc:
            raise ValueError("one-step weights exceed the float64 range") from exc
    return full, deleted, shifts


class _NetFit(FoldFit):
    def __init__(self, X, y, W, a, tau, steps, task, loss, size):
        X = np.array(X, dtype=float, copy=True)
        y = np.array(y, dtype=float, copy=True)
        if task == "classification":
            y = signed_labels(y)
        self.X, self.y, self.task, self.loss = X, y, task, loss
        self.info = {}
        self._check_model = None
        self._one_step = steps == 1
        self._hard = steps == 1 and task == "classification" and loss == "zero_one"
        rate = tau / size
        L = len(X)
        for step in range(steps):
            h, f = _forward(X, W, a, self._hard)
            slope = 1 - h**2
            if task == "classification":
                s = expit(-y * f)
                rho, rho_prime = y * s, -s * (1 - s)
            else:
                rho, rho_prime = y - f, -np.ones(L)
            if self._one_step:
                new_W, self._deleted_W, dW = _first_step(
                    W, tau, size, rho[:, None, None], slope[:, :, None], a[None, :, None],
                    X[:, None, :], hard=self._hard,
                )
                new_a, self._deleted_a, da = _first_step(
                    a, tau, size, rho[:, None], h, hard=self._hard,
                )
                if self._hard:
                    # A rounded subnormal update can become a normal margin
                    # after a large query projection. Inspect it before projection.
                    self._fragile = (_near_subnormal(W).any() | _near_subnormal(a).any()
                                     | _near_subnormal(new_W).any()
                                     | _near_subnormal(new_a).any()
                                     | _near_subnormal(self._deleted_W).any(axis=(1, 2))
                                     | _near_subnormal(self._deleted_a).any(axis=1)
                                     | _near_subnormal(dW).any(axis=(1, 2))
                                     | _near_subnormal(da).any(axis=1))
                    self._abs_W = abs(W) + abs(dW).sum(axis=0)
                    self._abs_a = abs(a) + abs(da).sum(axis=0)
                W, a = new_W, new_a
                break
            grad_a = rho[:, None] * h
            grad_z = rho[:, None] * slope * a
            if step:
                # directional derivative of every per-example gradient along (dW_i, da_i)
                dz = np.einsum("ld,ird->lir", X, dW)
                df = h @ da.T + np.einsum("lr,lir->li", slope * a, dz)
                drho = rho_prime[:, None] * df
                # Deletion i removes gradient i and its contribution to the curvature.
                own = np.arange(L)
                drho[own, own], dz[own, own] = 0.0, 0.0
                move_a = np.einsum("li,lr->ir", drho, h) + np.einsum(
                    "lr,lir->ir", rho[:, None] * slope, dz
                )
                inner = drho[:, :, None] * (slope * a)[:, None, :]
                inner += (rho[:, None] * slope)[:, None, :] * da[None]
                inner += (rho[:, None] * a * (-2 * h * slope))[:, None, :] * dz
                inner[own, own] = 0.0
                move_W = np.einsum("lir,ld->ird", inner, X)
                da = da + rate * (move_a + grad_a)
                dW = dW + rate * (move_W + grad_z[:, :, None] * X[:, None, :])
            else:
                da = rate * grad_a
                dW = rate * grad_z[:, :, None] * X[:, None, :]
            a = a + rate * grad_a.sum(axis=0)
            W = W + rate * grad_z.T @ X
        self.W, self.a = W, a
        if not self._one_step or self._hard:
            self._da, self._dW = da, dW

    def predict(self, X):
        return _forward(np.asarray(X, dtype=float), self.W, self.a, self._hard)[1]

    def _loss(self, f, y):
        if self.task == "classification":
            y = signed_labels(y)
            return margin_loss(self.loss, (y[:, None] if f.ndim == 2 else y) * f)
        y = np.asarray(y, dtype=float)
        return (f - (y[:, None] if f.ndim == 2 else y)) ** 2

    def losses(self, X, y):
        return self._loss(self.predict(X), y)

    def deleted_predictions(self, X, cols):
        """Predictions on ``X`` with each training point in ``cols`` removed."""
        X = np.asarray(X, dtype=float)
        if self._one_step and not self._hard:
            hidden = np.tanh(np.einsum("md,jrd->mjr", X, self._deleted_W[cols]))
            return np.einsum("mjr,jr->mj", hidden, self._deleted_a[cols])
        base = X @ self.W.T
        # The unscaled feature inner product may underflow or overflow before
        # multiplication by the gradient, even when the fitted shift is finite.
        shift = np.einsum("md,jrd->mjr", X, self._dW[cols])
        preactivation = base[:, None, :] - shift
        hidden = np.tanh(preactivation)
        scores = np.einsum("mjr,jr->mj", hidden, self.a - self._da[cols])
        if self._hard:
            # Bound cancellation in the two updates and the output dot product.
            # tanh is 1-Lipschitz. The band selects work, never the sign of a tie.
            eps = 16 * np.finfo(float).eps * (sum(self.X.shape) + len(self.a))
            magnitude = abs(X) @ self._abs_W.T
            band = eps * ((magnitude @ self._abs_a)[:, None] + abs(hidden) @ self._abs_a)
            # A subnormal subtraction can lose the margin before a large
            # output weight amplifies it. Exclude identically zero operands.
            tiny = 4 * np.finfo(float).tiny
            # Both rounded operands may be zero despite nonzero factors.
            possible = (X != 0) @ (self._abs_W != 0).T
            active = possible[:, None, :] | (base[:, None, :] != 0) | (shift != 0)
            small = ((abs(base[:, None, :]) < tiny) | (abs(shift) < tiny)
                     | (abs(preactivation) < tiny))
            ambiguous = ((abs(scores) <= np.maximum(band, 64 * np.finfo(float).smallest_subnormal))
                         | ~np.isfinite(scores) | (active & small).any(axis=2))
            ambiguous |= self._fragile[cols] | _near_subnormal(X).any(axis=1)[:, None]
            for j in np.flatnonzero(ambiguous.any(axis=0)):
                rows = ambiguous[:, j]
                W, a = self._deleted_W[cols[j]], self._deleted_a[cols[j]]
                scores[rows, j] = _forward(X[rows], W, a, True)[1]
        return scores

    def delta(self, X, y, cols):
        return self._delta_block(X, y, cols).rounded()

    def _delta_block(self, X, y, cols):
        base = self.losses(X, y)[:, None]
        if self._check_model is not None:
            # Rank diagnostic columns once, keeping the trace itself unrounded.
            all_cols = np.arange(len(self.y))
            deleted = self._loss(self.deleted_predictions(X, all_cols), y)
            effects = _Dyadic.difference(base, deleted)
            self._check_deletions(X, y, base, effects.rounded())
            self._check_model = None
            return _Dyadic(effects.data[:, cols])
        return _Dyadic.difference(base, self._loss(self.deleted_predictions(X, cols), y))

    def _check_deletions(self, X, y, base, effects):
        model = self._check_model
        effects = check_finite("linearized deletions", effects)
        norms = np.hypot.reduce(effects, axis=0)
        cols = np.argsort(-norms, kind="stable")[:model.check_refits]
        exact = np.empty((len(y), len(cols)))
        for j, col in enumerate(cols):
            keep = np.arange(len(self.y)) != col
            refit = model.fit(self.X[keep], self.y[keep], nominal_size=len(self.y))
            self.extra_fits += 1
            exact[:, j] = base[:, 0] - refit.losses(X, y)

        # Compare the same within-fold contrasts that enter the trace.
        linear = effects[:, cols]
        exact = check_finite("refit deletions", exact)
        correlation, slope, informative = _refit_agreement(linear, exact, np.abs(base).max())
        self.info = {
            "checked_columns": cols.tolist(),
            "linearization_informative": informative,
            "linearization_correlation": correlation,
            "linearization_slope": slope,
        }
        if correlation < 0.6 or slope < 0.7 or slope > 2.0:
            warnings.warn(
                f"TrajectoryNet linearization disagrees with refits (correlation "
                f"{correlation:.3g}, slope {slope:.3g}). Check with method='refit'.",
                RuntimeWarning, stacklevel=3,
            )


class TrajectoryNet(Model):
    """Two-layer tanh network after ``steps`` full-batch gradient steps.

    The deleted point also leaves the curvature of the first-order recursion. Each fold
    retains O(L * width * d) deletion parameters for L training rows and d features.
    For larger or multi-layer models and public-seed comparisons see :mod:`cvtrace.cvprobe`.
    When ``tau * steps`` is large, check against ``method="refit"`` or use ``check_refits=2``.

    Parameters
    ----------
    width, tau, steps
        Hidden width, step size, and number of steps on the average training loss.
    task
        ``"classification"`` trains the logistic loss on labels in ``{-1, 1}``;
        ``"regression"`` trains and reports squared error (with the factor 1/2 in training).
    loss
        Reported classification loss: ``"brier"``, ``"log_loss"`` (also ``"log"`` or
        ``"logistic"``) or ``"zero_one"``. Regression always reports squared error.
    init
        Optional ``(W_0, a_0)``.  By default the entries of ``W_0`` are ``N(0, 1/d)`` drawn from
        ``seed`` and ``a_0`` is constant with unit Euclidean norm.  The initialisation is shared
        by all folds and refits. Without ``init``, ``seed`` must be a nonnegative integer.
    check_refits
        In analytic mode, refit this many deletions per fold, choosing the largest column
        norms of the held-out loss changes. The default 0 needs no refits. The correlation
        and slope of centred linearized effects against exact effects appear in each fit's
        ``info`` and in ``result.info["linearization_checks"]``. Checks leave the trace unchanged.
        Matching shifts without a resolvable contrast give two agreement values of 1
        and ``linearization_informative=False``. Only the correlation is bounded by one.
    """

    deletion_kind = "first order along the trajectory"

    def __init__(
        self, width: int = 1, tau: float = 2.0, steps: int = 5, task: str = "classification",
        loss: str = "brier", init: tuple[np.ndarray, np.ndarray] | None = None, seed: int = 0,
        check_refits: int = 0,
    ):
        if task not in ("classification", "regression"):
            raise ValueError("task must be 'classification' or 'regression'")
        steps, width = check_count("steps", steps), check_count("width", width)
        tau = check_scalar("tau", tau)
        if tau < 0:
            raise ValueError("tau must be non-negative")
        if loss in ("log", "logistic"):
            loss = "log_loss"
        if task == "classification" or loss != "squared":
            margin_loss(loss, np.zeros(1))
        self.width, self.tau, self.steps, self.task = width, float(tau), steps, task
        if init is None:
            seed = check_count("seed", seed, least=0)
        else:
            if not isinstance(init, (tuple, list)) or len(init) != 2:
                raise ValueError("init must contain (W, a)")
            W, a = (check_finite("init", part).copy() for part in init)
            if W.ndim != 2 or W.shape[0] != width or a.shape != (width,):
                raise ValueError("init requires W of shape (width, d) and a of shape (width,)")
            init = W, a
        self.loss, self.init, self.seed = loss, init, seed
        self.check_refits = check_count("check_refits", check_refits, least=0)

    @property
    def loss_bounds(self):
        return super().loss_bounds if self.task == "classification" else None

    def loss_scale(self, y):
        return self._scale_name(self.loss if self.task == "classification" else "squared", y)

    def initial_weights(self, d: int) -> tuple[np.ndarray, np.ndarray]:
        """Weights ``(W, a)`` before the first step, for inputs with ``d`` features."""
        if self.init is not None:
            if self.init[0].shape != (self.width, d):
                raise ValueError("init must have one column per feature")
            return self.init[0].copy(), self.init[1].copy()
        W = np.random.default_rng(self.seed).normal(size=(self.width, d)) / np.sqrt(d)
        return W, np.full(self.width, 1 / np.sqrt(self.width))

    def _validate_response(self, y):
        check_response(y, scalar=True)
        if self.task == "classification":
            signed_labels(y)

    def fit(self, X, y, nominal_size=None):
        size = nominal_count(nominal_size, X, y)
        if self.check_refits > len(y) and size == len(y):
            raise ValueError("check_refits exceeds the number of training rows")
        W, a = self.initial_weights(np.shape(X)[1])
        fit = _NetFit(X, y, W, a, self.tau, self.steps, self.task, self.loss, size)
        if self.check_refits and size == len(y):
            # Replay the actual start, even with a random initializer.
            fit._check_model = copy(self)
            fit._check_model.init = W, a
        return fit

    def as_control(self):
        control = copy(self)
        control.check_refits = 0
        return control

    def diagnostics(self, fits):
        if not self.check_refits:
            return {}
        return {"linearization_checks": [fit.info for fit in fits]}


class OneStepNet(TrajectoryNet):
    """Two-layer tanh network after one gradient step on all weights; deletion is exact."""

    deletion_kind = "exact (rank-one weight change)"

    def __init__(self, width: int = 1, tau: float = 2.0, **kwargs):
        super().__init__(width=width, tau=tau, steps=1, **kwargs)


def _moment_rows(psi, v, folds):
    """Contract fold moments in the supplied units, keeping the row contributions."""
    K, b = folds.shape
    q = np.zeros(K * b, dtype=psi.dtype)
    for t in range(K):
        for s in range(K):
            if s == t:
                continue
            rows, others = folds[t], folds[s]
            right = v[others] if v.ndim == 2 else v[others, t]
            left = v[rows] if v.ndim == 2 else v[rows, s]
            # sum_j (psi_i' v_{j,t}) (psi_j' v_{i,s}) over fold s
            q[rows] += ((left @ (psi[others].T @ right)) * psi[rows]).sum(axis=1)
    return q


def _moment_scalar(name, value):
    if isinstance(value, np.integer):
        return int(value)
    if isinstance(value, Rational) and not isinstance(value, bool):
        return value
    return check_scalar(name, value)


def _scaled_moments(psi, v, tau, d, folds, size):
    # Each row contains two factors each of psi, v and tau. Separate powers
    # of two before contracting, then restore them only after normalization.
    rate, et = frexp(tau)
    ep, ev = (frexp(abs(x).max())[1] for x in (psi, v))
    # When a common scale would erase smaller entries in the fourth-order
    # product, reuse the exact contraction on the input floats' binary ratios.
    low = sum(frexp(np.min(abs(x), where=x != 0, initial=np.inf))[1] - high - 1
              for x, high in ((psi, ep), (v, ev)))
    if 2 * low < np.finfo(float).minexp:
        exact = np.frompyfunc(Fraction, 1, 1)
        rows = _moment_rows(exact(psi), exact(v), folds)
        try:
            q = np.asarray(rows * (Fraction(tau)**2 * d / size**2), dtype=float)
        except OverflowError as exc:
            raise ValueError("one-step row products exceed the float64 range") from exc
        return check_scalar("one-step trace", variance_mean(q)), q
    ed = d.bit_length()
    factor = (rate / size)**2 * (d / (1 << ed))
    exponent = 2 * (ep + ev + et) + ed
    with np.errstate(over="ignore", under="ignore"):
        rows = _moment_rows(np.ldexp(psi, -ep), np.ldexp(v, -ev), folds)
        q = np.ldexp(rows * factor, exponent)
    if not np.isfinite(q).all():
        raise ValueError("one-step row products exceed the float64 range")
    return check_scalar("one-step trace", variance_mean(q)), q


def one_step_trace(psi, v, tau, d, folds, design="isotropic_gaussian", return_q=False):
    r"""Leading-order trace of the one-step network from ``r x r`` fold moments.

    .. math::
        \widehat C=\frac{\tau^2 d}{L\,K(K-1)}\sum_{t\ne s}\operatorname{tr}(M_{ts}M_{st}),
        \qquad M_{ts}=\frac1b\sum_{i\in I_t}\psi_i v_{i,s}^{\top}.

    The formula replaces ``(x_i'x_j)^2`` by its mean ``d``, which is the value for isotropic
    Gaussian inputs, ``x ~ N(0, I_d)``.  It is not valid for other designs; use
    :func:`cvtrace.cv_trace` with :class:`OneStepNet`, which is exact for any inputs.  All
    numeric arrays are promoted to float64. Object arrays support exact fractions.

    Parameters
    ----------
    psi
        ``(n, r)`` derivative of the held-out loss with respect to the hidden pre-activations.
    v
        ``(n, r)`` first-layer gradient directions, or ``(n, K, r)`` if they differ by fit.
    tau, d
        Step size and input dimension.
    folds
        ``(K, b)`` index array.
    design
        Must be ``"isotropic_gaussian"``; it states the assumption at the call site.
    return_q
        Also return the row products ``q_i = sum_j B_ij B_ji`` implied by the formula, which
        satisfy ``q.sum() / n == C`` and feed the degrees of freedom.
    """
    return_q = check_bool("return_q", return_q)
    if design != "isotropic_gaussian":
        raise ValueError("the closed-form moments hold for design='isotropic_gaussian' only")
    psi, v = np.asarray(psi), np.asarray(v)
    d = check_count("d", d)
    if psi.ndim != 2 or not psi.shape[1]:
        raise ValueError("psi must have shape (n, r) with r positive")
    n, r = psi.shape
    folds = _fold_table(folds, n)
    K, b = folds.shape
    if v.shape not in ((n, r), (n, K, r)):
        raise ValueError("v must have shape (n, r) or (n, K, r) matching psi and folds")
    L = (K - 1) * b
    if psi.dtype.hasobject or v.dtype.hasobject:
        # Never run object matmul with fixed-width NumPy scalars. A private
        # array also keeps canonicalization from mutating the caller's data.
        psi, v = psi.astype(object), v.astype(object)
        for name, array in (("psi", psi), ("v", v)):
            for i, value in enumerate(array.flat):
                array.flat[i] = _moment_scalar(name, value)
        tau = _moment_scalar("tau", tau)
        if isinstance(tau, Rational) and all(
            isinstance(x, Rational) for a in (psi, v) for x in a.flat
        ):
            q = _moment_rows(psi, v, folds) * (Fraction(tau)**2 * d / L**2)
            C = q.sum() / n
            return (C, q) if return_q else C
    psi, v = check_finite("psi", psi), check_finite("v", v)
    C, q = _scaled_moments(psi, v, check_scalar("tau", tau), d, folds, L)
    return (C, q) if return_q else C
