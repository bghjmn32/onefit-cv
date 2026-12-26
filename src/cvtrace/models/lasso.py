r"""Elastic net and lasso with support-locked deletion.

The objective is that of scikit-learn,
``||y - Xw||^2 / (2L) + alpha * l1_ratio * ||w||_1 + alpha * (1 - l1_ratio) / 2 * ||w||^2``.
On the active set the solution is a ridge-type linear system, so the Woodbury update on the
active columns gives a candidate deleted solution without running the solver again.
The update is the *unique* mathematical solution of the deleted problem if

* the Gram matrix of the active columns without the point is positive definite,
* every active coefficient keeps its sign and stays away from zero, and
* every inactive feature stays strictly inside the l1 bound.

The strict inequalities matter: with equality the update is still a minimiser, but the lasso may
have others and a solver may return one of them.  All margins are relative to the size of the
quantities compared. A finite-tolerance solver can stop on another support even at a
unique optimum. The certificate also checks separation at the solver tolerances.

:meth:`ElasticNetFit.support_locked` evaluates this certificate for every point, also when the
active set is empty.  What happens to a point without a certificate is the ``deletion_policy``:

``"strict"``
    Use the active-set formula anyway.  Never refits; the share of certified points is reported
    as ``support_lock_rate``.
``"hybrid"``
    Cold-refit every point without a certificate and use the analytic update elsewhere.
``"hybrid_leverage"``
    Refit only those whose active-set leverage exceeds ``refit_leverage``.  These are the points
    for which the formula fails badly: a point that alone keeps a feature active has leverage
    close to one, its removal drops the feature, and the factor ``1/(1-h)`` explodes.
"""

from __future__ import annotations

import warnings

import numpy as np
from scipy.linalg import cho_factor, cho_solve
from sklearn.exceptions import ConvergenceWarning
from sklearn.linear_model import ElasticNet as _SkElasticNet

from .._checks import check_bool, check_count, check_response, check_scalar, nominal_count
from ..core import _Dyadic, _dyadic
from .base import FoldFit, Model

__all__ = ["DELETION_POLICIES", "ElasticNet", "ElasticNetFit", "Lasso"]

DELETION_POLICIES = ("strict", "hybrid", "hybrid_leverage")
_SINGULAR = 1e-8  # leverage above 1 - _SINGULAR: the deleted active-set system is singular
_MARGIN = 1e-9  # relative distance from equality that the certificate asks for
_DEFINITE = 1e-10  # smallest eigenvalue of a Gram matrix scaled to unit diagonal


def _solver_bounds(y, lengths, ridge, size, tol, kkt_tol):
    """Bounds in the unnormalised objective, monotone under removal of a row."""
    # A gap <= tol ||y||^2 bounds the change in augmented fitted values
    # [X; sqrt(ridge) I] w relative to the optimum by this radius.
    radius = np.sqrt(2 * tol) * np.linalg.norm(y)
    # Also enforce a scale-aware ceiling when absolute kkt_tol is very loose.
    limit = min(size * kkt_tol, radius * np.hypot(lengths.max(), np.sqrt(ridge)))
    return radius, limit


def _solve(X, y, alpha, l1_ratio, size, tol, max_iter, start=None):
    """Coordinate descent for the objective normalised by ``size``; the only solver call."""
    solver = _SkElasticNet(
        alpha=alpha * size / len(y), l1_ratio=l1_ratio, fit_intercept=False, tol=tol,
        max_iter=max_iter, warm_start=start is not None,
    )
    if start is not None:
        # Coordinate descent never updates an empty column, so it must start at zero.
        solver.coef_ = np.where(X.any(axis=0), start, 0.0)
    with warnings.catch_warnings():
        warnings.simplefilter("error", ConvergenceWarning)
        return solver.fit(X, y).coef_.copy()


class ElasticNetFit(FoldFit):
    """Lasso or elastic net fitted to one training set."""

    def __init__(self, X, y, alpha, l1_ratio, size, tol, max_iter, kkt_tol, leverage=True,
                 policy="strict", refit_leverage=0.5, start=None):
        leverage = check_bool("leverage", leverage)
        refit_leverage = check_scalar("refit_leverage", refit_leverage)
        self._settings = (alpha, l1_ratio, size, tol, max_iter, kkt_tol)
        self.X, self.y = np.array(X, dtype=float, copy=True), np.array(y, dtype=float, copy=True)
        L = len(self.y)
        self.coef = _solve(self.X, self.y, alpha, l1_ratio, size, tol, max_iter, start)
        self.active = np.flatnonzero(self.coef)
        self._l1 = alpha * l1_ratio * size
        self._ridge = ridge = alpha * (1 - l1_ratio) * size
        A = self.X[:, self.active]
        self.gain = np.zeros((0, L))
        #: smallest eigenvalue of the active Gram matrix, scaled to unit diagonal
        self.definite = 1.0
        #: whether the coefficients solve the active-set equations to rounding error
        self.polished = True
        if self.active.size:
            gram = A.T @ A + ridge * np.eye(self.active.size)
            unit = 1 / np.sqrt(np.diag(gram))
            scaled = gram * unit[:, None] * unit
            self.definite = float(np.linalg.eigvalsh(scaled)[0])
            self.polished = False
            if self.definite > _DEFINITE:
                factor = cho_factor(scaled)
                signs = np.sign(self.coef[self.active])
                polished = unit * cho_solve(factor, unit * (A.T @ self.y - self._l1 * signs))
                if np.array_equal(np.sign(polished), signs):  # remove solver error on the support
                    self.coef[self.active] = polished
                    self.polished = True
                self.gain = unit[:, None] * cho_solve(factor, unit[:, None] * A.T)
                self._factor, self._unit = factor, unit
            else:  # collinear active columns; only a first-order table can be given
                inverse = np.linalg.pinv(scaled, rcond=_DEFINITE, hermitian=True)
                self.gain = unit[:, None] * (inverse @ (unit[:, None] * A.T))
        self.residual = self.y - self.X @ self.coef
        gradient = self.X.T @ self.residual - ridge * self.coef
        violation = np.abs(gradient) - self._l1
        violation[self.active] = np.abs(
            gradient[self.active] - self._l1 * np.sign(self.coef[self.active])
        )
        self._lengths = np.linalg.norm(self.X, axis=0)
        self._radius, self._kkt_limit = _solver_bounds(
            self.y, self._lengths, ridge, size, tol, kkt_tol
        )
        worst = max(violation.max(), 0.0)
        self.kkt_violation = float(worst / size)
        if not np.isfinite(worst) or worst > self._kkt_limit:
            raise RuntimeError(f"optimality conditions violated by {self.kkt_violation:.2e}")
        self.hat = np.einsum("ij,ji->i", A, self.gain)
        #: points whose deletion leaves no invertible active-set system
        self.singular = ~(self.hat <= 1 - _SINGULAR) | (self.definite <= _DEFINITE)
        #: exact deleted residual of each training point, given an unchanged support
        self.exact_loo_residual = self.residual / np.where(self.singular, 1.0, 1 - self.hat)
        self.loo_residual = self.exact_loo_residual if leverage else self.residual
        self._leverage, self._policy, self._refit_leverage = leverage, policy, refit_leverage
        self._locked = None
        self._refits = {}

    def predict(self, X):
        return np.asarray(X, dtype=float) @ self.coef

    def losses(self, X, y):
        return (np.asarray(y, dtype=float) - self.predict(X)) ** 2

    @property
    def to_refit(self) -> np.ndarray:
        """Training points that the deletion policy sends back to the solver."""
        if self._policy == "strict":
            return np.zeros(len(self.y), dtype=bool)
        failed = ~self.support_locked()
        if self._policy == "hybrid":
            return failed
        return failed & (self.singular | (self.hat > self._refit_leverage))

    def delta(self, X, y, cols):
        block = self._delta_block(X, y, cols)
        return block.rounded() if isinstance(block, _Dyadic) else block

    def _delta_block(self, X, y, cols):
        X = np.asarray(X, dtype=float)
        refit = self.to_refit[cols]
        if self._leverage and (self.singular[cols] & ~refit).any():
            raise RuntimeError(
                "a training point has active-set leverage 1 or the active columns are collinear, "
                "so its deletion has no active-set formula; use deletion_policy='hybrid' or "
                "'hybrid_leverage', or l1_ratio < 1"
            )
        step = (X[:, self.active] @ self.gain[:, cols]) * self.loo_residual[cols]
        r = np.asarray(y, dtype=float) - self.predict(X)
        out = -step * (2 * r[:, None] + step)
        if not refit.any():
            return out
        out[:, refit] = 0.
        units = _dyadic(out)
        base = _dyadic(r**2)
        for position in np.flatnonzero(refit):
            coef = self._without(int(cols[position]))
            units[:, position] = base - _dyadic((np.asarray(y, dtype=float) - X @ coef)**2)
        return _Dyadic(units)

    @property
    def extra_fits(self):
        return len(self._refits)

    def _without(self, j):
        """One cold refit, using the original nominal size."""
        if j not in self._refits:
            keep = np.delete(np.arange(len(self.y)), j)
            refit = ElasticNetFit(self.X[keep], self.y[keep], *self._settings, start=None)
            self._refits[j] = refit.coef
        return self._refits[j]

    def support_locked(self) -> np.ndarray:
        """Certificate per training point that its deletion keeps the active set and all signs.

        The deleted problem then has exactly one solution, and it is the active-set update with
        the full ``1/(1-h)`` factor.  The certificate is about that solution, whatever the
        ``leverage`` option; with ``leverage=False`` the table holds a first-order approximation
        also at certified points, see :attr:`exact`.

        Uniqueness needs a positive definite active Gram matrix ``G - a_j a_j'``, whose smallest
        eigenvalue is at least ``1 - h_j`` times that of ``G``, and strict inequalities in the
        optimality conditions. The checks include rounding, the coordinate-descent
        dual-gap tolerance and the accepted KKT residual. They require every solution
        meeting those tolerances to have the same support and signs. Numerical
        agreement after polishing is subject to floating-point error.
        """
        if self._locked is None:
            locked = np.zeros(len(self.y), dtype=bool)
            if self.polished:
                # Any overflow or underflow in a bound makes the certificate unavailable.
                with np.errstate(over="raise", divide="raise", invalid="raise", under="raise"):
                    try:
                        locked = self._certify()
                    except FloatingPointError:
                        pass
            self._locked = locked
        return self._locked

    def _deleted_curvature(self, A, gamma):
        """Lower bound on the smallest eigenvalue of each surviving active system.

        R is only an approximate inverse. If ||I - R G||_inf <= eta < 1, the exact
        inverse has norm at most ||R||_inf / (1 - eta). Check the gain solves against
        G as well, before using their leverages in G_j >= (1 - h_j) G.
        """
        p = A.shape[1]
        eye = np.eye(p)
        unit = self._unit
        R = unit[:, None] * cho_solve(self._factor, eye) * unit
        G = A.T @ A + self._ridge * eye
        # Absolute dot-product sums cover formation of G even after cancellation.
        scale = np.abs(A).T @ np.abs(A) + self._ridge * eye
        defect = np.abs(eye - R @ G) + gamma * (eye + np.abs(R) @ scale)
        eta = (1 + gamma) * np.linalg.norm(defect, np.inf)
        if not eta < 1:
            return np.zeros(len(A))
        lower = (1 - eta) / ((1 + gamma) * np.linalg.norm(R, np.inf))
        gain_residual = np.abs(A.T - G @ self.gain)
        gain_residual += gamma * (np.abs(A.T) + scale @ np.abs(self.gain))
        gain_error = np.linalg.norm(gain_residual, axis=0) / lower
        row_norm = np.linalg.norm(A, axis=1)
        slack = 1 - self.hat - gamma * (1 + row_norm * np.linalg.norm(self.gain, axis=0))
        slack -= (1 + gamma) * row_norm * gain_error
        curvature = lower * slack * (1 - gamma)
        # Reject near-rank loss even when rounding makes a leverage look safe.
        return np.where(curvature > _DEFINITE * np.linalg.norm(scale, np.inf), curvature, 0.0)

    def _certify(self):
        """A posteriori error bounds for the computed rank-one updates, without refits.

        Re-evaluate the *deleted* active equations on the original data. Their defect
        includes all errors of forming and solving the normal equations, residual
        cancellation, and the rank-one update. Dividing by the curvature lower bound
        converts that defect to coefficient uncertainty. Propagate it through X_S and
        each inactive column before testing strict stationarity.
        """
        n, p = len(self.y), self.active.size
        A = self.X[:, self.active]
        # Inflate the usual k*u/(1-k*u) dot-product allowance for the two matrix
        # products, penalty arithmetic, norm reductions and rounding of the bounds.
        u = np.finfo(float).eps / 2
        k = 32 * (n + p + 8)
        locked = np.zeros(n, dtype=bool)
        if k * u >= 0.01 or self._l1 <= np.finfo(float).tiny:
            return locked
        gamma = k * u / (1 - k * u)
        curvature = self._deleted_curvature(A, gamma) if p else np.ones(n)
        valid = np.flatnonzero((curvature > 0) & ~self.singular)
        inactive = np.setdiff1d(np.arange(self.X.shape[1]), self.active)
        lengths = self._lengths[:, None]
        # A cold solution meeting the gap bound can shift gradient i by at most
        # ||[X; sqrt(ridge) I]_i|| * radius. A nonzero coefficient there would
        # also require a gradient within the KKT limit of the l1 boundary.
        # Use full-data bounds, which cover every deletion at the same nominal size.
        solver_slack = np.hypot(lengths[inactive], np.sqrt(self._ridge)) * self._radius
        solver_slack = (solver_slack + self._kkt_limit) * (1 + gamma)
        norm_A = np.linalg.norm(A)
        coef = self.coef[self.active, None]
        signs = np.sign(coef)
        for start in range(0, len(valid), 256):
            part = valid[start:start + 256]
            move = self.gain[:, part] * self.exact_loo_residual[part]
            beta = coef - move
            residual = self.y[:, None] - A @ beta
            residual[part, np.arange(len(part))] = 0.0
            gradient = self.X.T @ residual
            # || |A| |beta| || <= ||A||_F ||beta||_2 also covers cancellation
            # inside a prediction, even when the computed residual vanishes.
            magnitude = np.linalg.norm(self.y) + norm_A * np.linalg.norm(beta, axis=0)
            rounding = gamma * (magnitude + np.linalg.norm(residual, axis=0))
            defect = np.abs(gradient[self.active] - self._ridge * beta - self._l1 * signs)
            defect += lengths[self.active] * rounding
            defect += gamma * (self._ridge * np.abs(beta) + self._l1)
            error = (1 + gamma) * np.linalg.norm(defect, axis=0) / curvature[part]
            # Once inactive columns are excluded, small deleted curvature can
            # amplify even a small prediction error into a change of active sign.
            solver_error = (1 + gamma) * self._radius / np.sqrt(curvature[part])
            floor = _MARGIN * np.maximum(np.abs(coef), np.abs(move)) + error + solver_error
            stable = (signs * beta > floor).all(axis=0)
            threshold = self._l1 * (1 - _MARGIN)
            stable &= (defect < threshold).all(axis=0)
            uncertainty = lengths[inactive] * (rounding + (1 + gamma) * norm_A * error)
            stable &= (np.abs(gradient[inactive]) + uncertainty + solver_slack < threshold).all(
                axis=0
            )
            locked[part] = stable
        return locked

    @property
    def exact(self) -> np.ndarray:
        """Columns certified for the unique optimizer with solver-tolerance separation.

        Cold refits on this support solve the same equations after polishing.
        Floating-point results need not be bitwise identical.
        """
        return self.support_locked() & self._leverage


class ElasticNet(Model):
    """Elastic net without intercept, squared-error loss.

    Parameters
    ----------
    alpha, l1_ratio, tol, max_iter
        As in scikit-learn.
    kkt_tol
        Upper bound on the accepted optimality violation per nominal observation.
        A second ceiling is the dual-gap radius times the largest augmented
        column norm, divided by the nominal size. Both tolerances must be positive.
    deletion_policy
        ``"strict"`` (default) never refits.  ``"hybrid"`` refits all points whose deletion
        lacks a certificate and ``"hybrid_leverage"`` those that also exceed
        ``refit_leverage``.  Refits are counted in ``result.n_extra_fits``.
    refit_leverage
        Active-set leverage in ``[0, 1)`` above which ``"hybrid_leverage"`` refits.
    leverage
        ``False`` drops the ``1/(1-h)`` factor, a cruder first-order version that is not exact
        for any policy; it can only be combined with ``"strict"``.

    Notes
    -----
    ``result.info`` reports ``support_lock_rate``, the share of deletions whose formula is
    certified for the unique optimum with solver separation, ``n_uncertified``,
    ``max_leverage``, ``deletion_policy`` and
    ``certificate``.  With ``leverage=False`` the certificate is ``"approx_active_set"`` instead
    of ``"support_lock"``: no deletion counts as exact, ``support_lock_rate`` is 0, and the share
    that keeps its active set is given separately as ``approx_active_set_rate``.
    """

    loss = "squared"

    def __init__(
        self,
        alpha: float = 1.0,
        l1_ratio: float = 0.5,
        tol: float = 1e-8,
        max_iter: int = 100_000,
        kkt_tol: float = 1e-5,
        deletion_policy: str = "strict",
        refit_leverage: float | None = None,
        leverage: bool = True,
    ):
        leverage = check_bool("leverage", leverage)
        l1_ratio = check_scalar("l1_ratio", l1_ratio)
        max_iter = check_count("max_iter", max_iter)
        tol, kkt_tol = check_scalar("tol", tol), check_scalar("kkt_tol", kkt_tol)
        if tol <= 0 or kkt_tol <= 0:
            raise ValueError("tol and kkt_tol must be positive")
        if not (check_scalar("alpha", alpha) > 0 and 0 < l1_ratio <= 1):
            raise ValueError("need alpha > 0 and 0 < l1_ratio <= 1")
        if deletion_policy not in DELETION_POLICIES:
            raise ValueError(f"deletion_policy must be one of {DELETION_POLICIES}")
        if refit_leverage is not None and deletion_policy != "hybrid_leverage":
            raise ValueError("refit_leverage needs deletion_policy='hybrid_leverage'")
        if refit_leverage is not None:
            refit_leverage = check_scalar("refit_leverage", refit_leverage)
            if not 0 <= refit_leverage < 1:
                raise ValueError("refit_leverage must lie in [0, 1)")
        if not leverage and deletion_policy != "strict":
            raise ValueError("leverage=False is an approximation; use deletion_policy='strict'")
        self.alpha, self.l1_ratio = float(alpha), float(l1_ratio)
        self.tol, self.max_iter, self.kkt_tol = tol, max_iter, kkt_tol
        self.deletion_policy, self.leverage = deletion_policy, leverage
        self.refit_leverage = refit_leverage
        self.deletion_kind = {
            "strict": "active-set formula, exact while the support is locked",
            "hybrid": "active-set formula, refit uncertified deletions",
            "hybrid_leverage": "active-set formula, refit uncertified high-leverage deletions",
        }[deletion_policy]
        if not leverage:
            self.deletion_kind = "approx_active_set, first-order formula without leverage"

    def _validate_response(self, y):
        check_response(y, scalar=True)

    def fit(self, X, y, nominal_size=None):
        threshold = 0.5 if self.refit_leverage is None else self.refit_leverage
        size = nominal_count(nominal_size, X, y)
        return ElasticNetFit(
            X, y, self.alpha, self.l1_ratio, size, self.tol, self.max_iter,
            self.kkt_tol, self.leverage, self.deletion_policy, threshold,
        )

    def as_control(self):
        return ElasticNet(
            self.alpha, self.l1_ratio, self.tol, self.max_iter, self.kkt_tol, leverage=False
        )

    def diagnostics(self, fits):
        exact = np.concatenate([fit.exact for fit in fits])
        report = {
            "deletion_policy": self.deletion_policy,
            "certificate": "support_lock" if self.leverage else "approx_active_set",
            "support_lock_rate": float(exact.mean()),
            "n_uncertified": int((~exact).sum()),
            "max_leverage": float(max(fit.hat.max(initial=0.0) for fit in fits)),
        }
        if not self.leverage:
            kept = np.concatenate([fit.support_locked() for fit in fits])
            report["approx_active_set_rate"] = float(kept.mean())
        return report


class Lasso(ElasticNet):
    """Lasso: :class:`ElasticNet` with ``l1_ratio = 1``."""

    def __init__(self, alpha: float = 1.0, **kwargs):
        super().__init__(alpha=alpha, l1_ratio=1.0, **kwargs)
