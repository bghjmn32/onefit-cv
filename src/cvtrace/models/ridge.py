r"""Ridge regression with exact deletion, and its proportional-dimension variance.

The fit minimises ``||y - X w||^2 + lam * L * ||w||^2`` with ``L`` training points.  By the
Sherman--Morrison--Woodbury identity all single-point deletions follow from one
factorisation: ``d x d`` when ``d < L`` (primal) and ``L x L`` when ``d >= L`` (dual).
"""

from __future__ import annotations

import math
import warnings
from copy import copy

import numpy as np
from scipy.linalg import cho_factor, cho_solve

from .._checks import check_bool, check_finite, check_response, check_scalar, nominal_count
from ..core import _center_columns, _fold_table
from .base import FoldFit, Model, _callback_input

__all__ = ["KernelRidge", "Ridge", "RidgeFit", "fixed_risk_variance"]

#: ``1 - leverage`` at or below this has no correct digits left to divide by
MIN_SLACK = 1e-12


def _spd_inverse(A: np.ndarray) -> np.ndarray:
    return cho_solve(cho_factor(A), np.eye(len(A)))


#: products of two factors within this many binary orders of their peaks stay normal numbers
BAND = 480


def _bands(factor, axis):
    """Split ``values * 2**exponent`` into parts of limited range, relative to the line peaks.

    Every nonzero entry is in exactly one part and keeps its full significand.
    """
    values, exponent = factor
    mantissa, power = np.frexp(values)
    power = power + exponent
    empty = -(1 << 24)
    power = np.where(mantissa == 0, empty, power)
    top = power.max(axis=axis, keepdims=True, initial=empty)
    top = np.where(top == empty, 0, top)
    drop = np.where(mantissa == 0, 0, top - power)
    last = int(drop.max(initial=0)) // BAND
    if not last:
        return [(np.ldexp(mantissa, -drop), top)]
    band = drop // BAND
    parts = []
    for i in range(last + 1):
        chosen = (band == i) & (mantissa != 0)
        if chosen.any():
            shift = np.where(chosen, i * BAND - drop, 0)
            parts.append((np.ldexp(np.where(chosen, mantissa, 0.), shift), top - i * BAND))
    return parts


def _add(left, right):
    """Sum of two ``(values, exponent)`` terms, rounded once, before units are restored."""
    (a, ea), (b, eb) = ((m, e + s) for (m, e), s in
                        ((np.frexp(x), s) for x, s in (left, right)))
    ea, eb = np.where(a == 0, eb, ea), np.where(b == 0, ea, eb)
    exponent = np.maximum(ea, eb)
    with np.errstate(under="ignore"):
        return np.ldexp(a, ea - exponent) + np.ldexp(b, eb - exponent), exponent


def _product(left, right):
    """Matrix product of two ``(values, exponent)`` factors, returned in the same form.

    One exponent per row and column cannot represent a line whose entries differ by more than
    the floating range, although a tiny entry may meet a huge partner.  Entries are therefore
    grouped by magnitude.  Ordinary data have a single group and need one BLAS product.
    """
    total = None
    for a, ea in _bands(left, 1):
        for b, eb in _bands(right, 0):
            term = a @ b, ea + eb
            total = term if total is None else _add(total, term)
    return total


def _restore(values, exponent):
    with np.errstate(over="ignore", under="ignore"):
        return np.ldexp(values, exponent)


def _rows(factor, rows):
    """Rows of a ``(values, exponent)`` pair whose exponents may be broadcast."""
    values, exponent = factor
    return values[rows], np.broadcast_to(exponent, values.shape)[rows]


def _penalty(lam, size):
    # Keep the product representable even when lam * size is out of range.
    m, e = math.frexp(lam)
    p, extra = math.frexp(m * size)
    return p, e + extra


def _loss_change(gain, residual, shift, linearized=False):
    """Apply the gain before squaring, using one query-by-deletion buffer per output.

    Each argument is a pair ``(values, exponent)``.
    """
    def parts(factor):
        mantissa, power = np.frexp(factor[0])
        return mantissa, power + factor[1]

    (g, eg), (r, er), (s, es) = map(parts, (gain, residual, shift))
    out = np.zeros_like(g)
    for j in range(r.shape[1]):
        # Keep the displacement in binary units until it meets the residual.
        # Even a subnormal shift can give a normal first-order loss change.
        u, eu = g * s[:, j], eg + es[:, j]
        v, ev = r[:, j, None], er[:, j, None]
        if linearized:
            out -= np.ldexp(u * v, eu + ev + 1)
        else:
            # Combine 2*r + u before restoration so its two parts can cancel.
            exponent = np.maximum(eu, ev + 1)
            exponent = np.where(v == 0, eu, exponent)
            with np.errstate(under="ignore"):
                combined = np.ldexp(v, ev + 1 - exponent) + np.ldexp(u, eu - exponent)
                out -= np.ldexp(u * combined, eu + exponent)
    return out


class RidgeFit(FoldFit):
    """Ridge fit with vector or scalar responses and squared-error loss.

    ``unstable`` marks training points whose leverage equals one to rounding error, or is not a
    number.  Their exact deletion cannot be computed from this fit, so ``delta`` refuses them,
    unless ``fallback`` allows the first-order value.
    """

    def __init__(self, X, y, lam, size, form, linearized=False, fallback=False):
        self.X = np.array(X, dtype=float, copy=True)
        self.Y = np.array(check_response(y), dtype=float, copy=True).reshape(len(self.X), -1)
        L, d = self.X.shape
        penalty, pe = _penalty(lam, size)
        self.ridge = float(_restore(penalty, pe))
        self.linearized = check_bool("linearized", linearized)
        self.form = form if form != "auto" else ("primal" if d < L else "dual")
        if self.form not in ("primal", "dual"):
            raise ValueError("form must be 'auto', 'primal' or 'dual'")
        design = self.X if self.form == "primal" else self.X.T
        # Scale every row and column of the regularised system by a power of two that
        # brings its diagonal near one. This leaves the rounding of the factorisation
        # unchanged and keeps features (or rows) of very different size in range. A cross
        # product lost here is far below the backward error of the factorisation.
        peak = np.max(abs(design), axis=0, initial=0.)
        power = np.where(peak > 0, np.maximum(np.frexp(peak)[1], (pe - 1) // 2), (pe - 1) // 2)
        scaled = _restore(design, -power)
        ridge = _restore(penalty, pe - 2 * power)
        self.inv_mantissa = _spd_inverse(scaled.T @ scaled + np.diag(ridge))
        self.inv_exp = -(power[:, None] + power)
        if self.form == "primal":
            self._coef = _product(self._inverse(), _product((self.X.T, 0), (self.Y, 0)))
            fitted, exponent = _product((self.X, 0), self._coef)
            residual = _add((self.Y, 0), (-fitted, exponent))
            leverage = np.einsum("ij,jk,ik->i", scaled, self.inv_mantissa, scaled)
            self.one_minus_leverage = 1 - leverage
        else:
            dual, exponent = _product(self._inverse(), (self.Y, 0))
            self._coef = _product((self.X.T, 0), (dual, exponent))
            residual = penalty * dual, exponent + pe
            self.one_minus_leverage = ridge * np.diag(self.inv_mantissa)
        self.inverse = _restore(*self._inverse())
        self._public_coef = _restore(*self._coef)
        self._training_residual = residual
        self.unstable = ~(self.one_minus_leverage > MIN_SLACK)
        self._fallback = check_bool("fallback", fallback) or self.linearized
        slack = np.where(self.unstable, 1.0, self.one_minus_leverage)
        values, exponent = residual
        self._set_loo(residual if linearized else (values / slack[:, None], exponent))

    def _inverse(self, cols=slice(None)):
        return self.inv_mantissa[:, cols], self.inv_exp[:, cols]

    def _set_loo(self, residual):
        # The deletion needs the residual before it is rounded to the units of the response.
        self._loo = residual
        self._public_loo = _restore(*residual)

    @property
    def loo_residual(self):
        return self._public_loo

    @loo_residual.setter
    def loo_residual(self, values):
        self._set_loo((np.asarray(values, dtype=float), 0))

    @property
    def coef(self):
        return self._public_coef

    @coef.setter
    def coef(self, values):
        """Keep scaled prediction coefficients aligned with a replacement by a subclass."""
        self._public_coef = np.asarray(values, dtype=float)
        self._coef = self._public_coef, 0

    def linearize(self) -> RidgeFit:
        """The same fit with first-order deletions, without solving again."""
        fit = copy(self)
        fit.linearized = fit._fallback = True
        fit._set_loo(self._training_residual)
        return fit

    def times_inverse(self, A):
        """``A (X'X + ridge I)^{-1}`` from the stored factorisation, without a ``d x d`` array
        in the dual form."""
        A = np.asarray(A, dtype=float)
        if self.form == "primal":
            return A @ self.inverse
        return (A - ((A @ self.X.T) @ self.inverse) @ self.X) / self.ridge

    def predict(self, X):
        return _restore(*_product((np.asarray(X, dtype=float), 0), self._coef))

    def losses(self, X, y):
        target = np.asarray(check_response(y), dtype=float).reshape(len(X), -1)
        return ((target - self.predict(X)) ** 2).sum(axis=1)

    def prediction_gain(self, X, cols):
        """``g[i, j]``: deleting ``j`` lowers prediction ``i`` by ``g * loo_residual[j]``."""
        return _restore(*self._gain(X, cols))

    def _gain(self, X, cols):
        if self.form == "primal":
            directions = _product(self._inverse(), (self.X[cols].T, 0))
        else:
            directions = _product((self.X.T, 0), self._inverse(cols))
        return _product((np.asarray(X, dtype=float), 0), directions)

    def delta(self, X, y, cols):
        if not self._fallback and self.unstable[cols].any():
            raise ValueError(
                "a training point has leverage 1 to rounding error (1 - h <= "
                f"{MIN_SLACK:g}), so its deletion cannot be computed from this fit; rescale the "
                "features, increase lam, or use method='refit'"
            )
        target = np.asarray(check_response(y), dtype=float).reshape(len(X), -1)
        residual = target - self.predict(X), 0
        return _loss_change(self._gain(X, cols), residual, _rows(self._loo, cols), self.linearized)


class Ridge(Model):
    """Ridge regression, squared-error loss, exact deletion.

    Parameters
    ----------
    lam
        Penalty per training point; the objective is ``||y - Xw||^2 + lam * L * ||w||^2``.
    form
        ``"auto"``, ``"primal"`` or ``"dual"``.
    linearized
        Replace each deletion by its derivative with respect to the weight of the point.  This
        is the version used for :meth:`~cvtrace.CVTraceResult.expected_risk_variance` in fixed
        dimension; leave it off everywhere else.
    """

    loss = "squared"

    deletion_kind = "exact"

    def __init__(self, lam: float = 0.5, form: str = "auto", linearized: bool = False):
        if check_scalar("lam", lam) <= 0:
            raise ValueError("lam must be positive")
        if form not in ("auto", "primal", "dual"):
            raise ValueError("form must be 'auto', 'primal' or 'dual'")
        linearized = check_bool("linearized", linearized)
        self.lam, self.form, self.linearized = float(lam), form, linearized
        self._fallback = False
        if linearized:
            self.deletion_kind = "first order"

    def fit(self, X, y, nominal_size=None):
        size = nominal_count(nominal_size, X, y, scalar=False)
        return RidgeFit(X, y, self.lam, size, self.form, self.linearized, self._fallback)

    def as_control(self):
        control = copy(self)
        control._fallback = True
        return control


class _KernelRidgeFit(FoldFit):
    def __init__(self, kernel, X, y, ridge):
        self.kernel, self.X = kernel, _callback_input(X)
        gram = self._cross(self.X)
        scale = np.sqrt(np.maximum(np.diag(gram), 0.0))
        if (np.abs(gram - gram.T) > 1e-10 * np.outer(scale, scale) + 1e-12).any():
            raise ValueError("the training kernel matrix must be symmetric")
        penalty, pe = ridge
        ge = int(np.frexp(np.max(abs(gram)))[1]) if gram.any() else pe
        power = 2 * ((max(ge, pe) - 1) // 2)
        self.inv_exp = -power
        gram = _restore(gram, -power)
        system = 0.5 * gram + 0.5 * gram.T + _restore(penalty, pe - power) * np.eye(len(X))
        try:
            self.inv_mantissa = _spd_inverse(system)
        except np.linalg.LinAlgError as exc:
            raise ValueError("regularised kernel must be positive definite") from exc
        # Reuse the dual inverse to check conditioning without another factorisation.
        condition = np.linalg.norm(system, 1) * np.linalg.norm(self.inv_mantissa, 1)
        if not np.isfinite(condition) or condition >= 1 / MIN_SLACK:
            raise ValueError("ill-conditioned regularised kernel matrix; increase lam")
        self.inverse = _restore(self.inv_mantissa, self.inv_exp)
        target = check_finite("targets", check_response(y)).reshape(len(X), -1)
        self._dual = _product((self.inv_mantissa, self.inv_exp), (target, 0))
        self.dual = _restore(*self._dual)
        self._diag = np.diag(self.inv_mantissa)
        self.diagonal = np.diag(self.inverse)
        if not np.all(np.isfinite(self._diag) & (self._diag > 0)):
            raise ValueError("invalid inverse kernel diagonal")

    def _cross(self, X):
        cross = check_finite("kernel", self.kernel(_callback_input(X), self.X.copy()))
        if cross.shape != (len(X), len(self.X)):
            raise ValueError("kernel must return one value per pair of rows")
        return cross

    def predict(self, X):
        return _restore(*_product((self._cross(X), 0), self._dual))

    def losses(self, X, y):
        residual = check_finite("targets", check_response(y)).reshape(len(X), -1) - self.predict(X)
        return (residual**2).sum(axis=1)

    def delta(self, X, y, cols):
        cross = self._cross(X), 0
        targets = check_finite("targets", check_response(y)).reshape(len(X), -1)
        residual = targets - _restore(*_product(cross, self._dual)), 0
        gain = _product(cross, (self.inv_mantissa[:, cols], self.inv_exp))
        values, exponent = _rows(self._dual, cols)
        # The dual coefficient and the inverse diagonal carry the same power of two.
        shift = values / self._diag[cols, None], exponent - self.inv_exp
        return _loss_change(gain, residual, shift)


class KernelRidge(Model):
    """Kernel ridge with a fixed positive semidefinite callable kernel and squared loss.

    kernel(X1, X2) returns the pairwise Gram block. With P = (K + lam L I)^(-1),
    deletion j subtracts (K_test P)[:, j] times (P y)[j] / P[j, j] from predictions.
    All deletions use one dual factorisation and the same nominal training size L.
    The fit rejects a regularised Gram matrix with a 1-norm condition number
    of at least 1e12. Increase lam or rescale the kernel in that case.

    For a precomputed Gram matrix G, pass row indices as the features::

        indices = np.arange(len(y))[:, None]
        model = KernelRidge(lambda a, b: G[np.ix_(a[:, 0], b[:, 0])])
        result = cv_trace(model, indices, y)
    """

    loss = "squared"

    def __init__(self, kernel, lam: float = 0.5):
        if not callable(kernel):
            raise TypeError("kernel must be callable")
        if check_scalar("lam", lam) <= 0:
            raise ValueError("lam must be positive")
        self.kernel, self.lam = kernel, float(lam)

    def fit(self, X, y, nominal_size=None):
        size = nominal_count(nominal_size, X, y, scalar=False)
        return _KernelRidgeFit(self.kernel, X, y, _penalty(self.lam, size))


# ------------------------------------------------------------ fixed population risk
def _jet_mul(*jets):
    """Multiply elements ``a + b h + c k + d hk`` of the ring with ``h^2 = k^2 = 0``."""
    a, b, c, d = jets[0]
    for p, q, r, s in jets[1:]:
        a, b, c, d = a * p, a * q + b * p, a * r + c * p, a * s + b * r + c * q + d * p
    return a, b, c, d


def _jet_moment(x, dx):
    """Cross moments of ``x_t + h dx_t`` and ``x_s + k dx_s`` for every fold pair ``(t, s)``."""
    m = x.shape[1]
    mixed = dx @ x.T / m
    return x @ x.T / m, mixed, mixed.T, dx @ dx.T / m


def fixed_risk_variance(X: np.ndarray, y: np.ndarray, K=5, lam: float = 0.5, fits=None) -> float:
    r"""Variance of ``sqrt(n) (CV - mu_L)`` for ridge in proportional dimension.

    Here ``mu_L`` is the expected risk of a model trained on ``L`` points, a fixed number.
    That target ignores the realised training sets, so the variance also contains the
    fluctuation of the fitted risks.  The estimator is consistent for Gaussian designs with
    ``d / L`` bounded; it is not guaranteed to be positive in finite samples and is returned
    unmodified.

    Everything is computed from the factorisations inside the ``K`` fold fits.  When ``d >= L``
    those are ``L x L``, and no ``d x d`` array is formed.

    Parameters
    ----------
    X, y
        Data; the design is assumed centred with identity covariance.
    K
        Number of contiguous folds or a ``(K, b)`` index array.
    lam
        Ridge penalty per training point.
    fits
        The ``K`` :class:`RidgeFit` objects of a previous run on the same data and folds, such as
        ``cv_trace(Ridge(lam), X, y, folds=folds, keep_fits=True).fits``.  No model is fitted
        then.  Without ``fits`` the ``K`` fold models are fitted here.

        Fits of ``Standardized(Ridge(lam))`` are accepted with a warning.  Every fold then uses
        its own standardised design, but the effect of a point on the means and scales is not
        included.  That effect is of first order as soon as the fitted risk depends on them, in
        particular when the response has a non-zero mean, because the model has no intercept.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import fixed_risk_variance
    >>> rng = np.random.default_rng(0)
    >>> X = rng.normal(size=(200, 50))
    >>> fixed_risk_variance(X, X[:, 0] + rng.normal(size=200)) > 0
    True
    """
    if check_scalar("lam", lam) <= 0:
        raise ValueError("lam must be positive")
    lam = float(lam)
    X, y = check_finite("X", X), check_finite("y", y)
    if y.ndim != 1:
        raise ValueError("fixed_risk_variance needs a scalar response")
    if X.ndim != 2 or len(X) != len(y):
        raise ValueError("X must have one row per response")
    n = len(y)
    folds = _fold_table(K, n)
    order = folds.ravel()
    raw_X, y = X[order], y[order]
    K, b = folds.shape
    L = n - b
    fold_of = np.repeat(np.arange(K), b)
    if fits is None:
        fits = [Ridge(lam).fit(raw_X[fold_of != t], y[fold_of != t]) for t in range(K)]
    if len(fits) != K:
        raise ValueError(f"expected {K} fold fits, got {len(fits)}")
    if any(hasattr(fit, "transform") for fit in fits):
        warnings.warn(
            "the features were standardised in every training fold; fixed_risk_variance holds the "
            "means and scales fixed and can be far too small, for instance when the response has a "
            "non-zero mean. Standardise once with statistics that do not depend on the sample",
            UserWarning, stacklevel=2,
        )

    r = np.empty((K, n))  # leave-one-out residuals; plain residuals on the held-out fold
    dr = np.empty((K, n))
    traces = np.zeros(4)
    for t, fit in enumerate(fits):
        held = fold_of == t
        train = ~held
        X = raw_X
        if hasattr(fit, "transform"):
            X, fit = fit.transform(raw_X), fit.fit
        same = np.isclose(fit.ridge, lam * L, rtol=1e-12, atol=0.0)
        if not (same and np.array_equal(fit.X, X[train]) and np.array_equal(fit.Y[:, 0], y[train])):
            raise ValueError(f"fit {t} does not belong to these data, folds and penalty")
        if fit.unstable.any():
            raise ValueError(f"fit {t} has a training point with leverage 1 to rounding error")
        raw = y - X @ fit.coef[:, 0]
        z = L * fit.times_inverse(X[held])
        gain = z @ X.T
        shrink = np.ones(n)
        shrink[train] = fit.one_minus_leverage
        r[t] = raw / shrink
        own = np.zeros(n)
        own[held] = np.diag(gain[:, held]) * raw[held]
        dr[t] = (own - raw[held] @ gain - train * r[t] / L * (gain**2).sum(axis=0)) / (shrink * b)
        u = L * fit.times_inverse(z)
        traces += [np.sum(X[held] * z), -np.sum(z * z), np.sum(z * u), -np.sum(u * u)]
    t0, t1, t2, t3 = traces / n**2

    g, c = K / (K - 1), 1 / lam
    a = 1 / (1 + g * t0)
    a1 = -g * a * a * t1
    a2 = -g * a * (a * t2 + a1 * t1)
    a3 = -g * a * (a * t3 + a1 * t2 + a2 * t1)
    s1 = a1 - c * a
    s2 = a2 - c * s1
    s3 = a3 - c * s2
    f1 = (t1 + c * t0) / s1
    f2 = (t2 + c * t1 - f1 * s2) / s1**2
    f3 = (t3 + c * t2 - f1 * s3 - 2 * f2 * s1 * s2) / s1**3
    denominator = 1 + g * a * a * f1
    if denominator <= 0:
        raise ArithmeticError("the proportional-dimension expansion is not valid for these data")

    T = (-f1, -f2 / denominator, -f2 / denominator, -f3 / denominator**2)
    off = 1 - np.eye(K)
    S = _jet_moment(g * a * off, K * np.eye(K) - (g * a) ** 2 * f1 / denominator * off)
    R = _jet_moment(r, dr)
    # Difference the squares and their derivatives before forming large products.
    # The uncentred moment R above is part of the estimator and must stay raw.
    r0, dr0 = r[:, :1], dr[:, :1]
    square = (r - r0) * (r + r0)
    dsquare = 2 * ((r - r0) * dr + r0 * (dr - dr0))
    W = _jet_moment(_center_columns(square.T).T, _center_columns(dsquare.T).T)
    value = np.mean(_jet_mul(S, W)[3] - 2 * _jet_mul(S, S, T, R, R)[3])
    return check_scalar("fixed risk variance", value)
