r"""L2-penalised logistic regression with one-step deletion.

The fit minimises ``sum_i log(1 + exp(-y_i x_i'w)) + (lam/2) * L * ||w||^2`` for labels in
``{-1, 1}``.  Deleting a point is approximated by one Newton step from the full fit with the
Hessian of the remaining points, the usual approximate leave-one-out formula.
"""

from __future__ import annotations

from copy import copy

import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.special import expit

from .._checks import (
    check_bool,
    check_count,
    check_finite,
    check_response,
    check_scalar,
    nominal_count,
)
from ..core import _Dyadic
from .base import FoldFit, Model, signed_labels
from .ridge import MIN_SLACK

__all__ = ["Logistic", "LogisticFit", "margin_loss"]


def margin_loss(kind: str, margin: np.ndarray) -> np.ndarray:
    """Loss as a function of the margin ``y * score``.

    Native ``zero_one`` counts ``margin <= 0`` as an error, including ties for either label.
    """
    margin = check_finite("margins", margin)
    if kind == "brier":
        return expit(-margin) ** 2
    if kind == "log_loss":
        return np.logaddexp(0.0, -margin)
    if kind == "zero_one":
        return (margin <= 0).astype(float)
    raise ValueError(f"unknown loss {kind!r}; choose brier, log_loss or zero_one")


class LogisticFit(FoldFit):
    """Logistic regression fitted to one training set."""

    def __init__(self, X, y, lam, loss, size, tol, max_iter, fallback=False):
        X, y = np.asarray(X, dtype=float), signed_labels(y)
        self.loss = loss
        L, d = X.shape
        # With d >= L the solution lies in the row space of X, so work in L coordinates.
        if d >= L:
            U, sv, Vt = np.linalg.svd(X, full_matrices=False)
            Z, self._rotation = U * sv, Vt.T
        else:
            Z, self._rotation = X, None
        ridge = lam * size
        w = np.zeros(Z.shape[1])

        def objective(v):
            return np.logaddexp(0.0, -y * (Z @ v)).sum() + 0.5 * ridge * (v @ v)

        value = objective(w)
        absolute = np.abs(Z)
        unit = sum(Z.shape) * np.finfo(float).eps  # relative rounding error of a product with Z
        for _ in range(max_iter):
            s = expit(-y * (Z @ w))
            curvature = s * (1 - s)
            grad = ridge * w - Z.T @ (y * s)
            hessian = (Z.T * curvature) @ Z + ridge * np.eye(Z.shape[1])
            factor = cho_factor(hessian)
            # Stop when no coefficient alone can lower the mean objective by more than tol**2 / 2,
            # or when rounding hides the gradient.  Both limits have the units of the gradient, so
            # the units of the features do not matter.
            margin_error = unit * (absolute @ np.abs(w))
            rounding = absolute.T @ (unit * s + curvature * margin_error) + unit * ridge * np.abs(w)
            limit = np.maximum(tol * np.sqrt(size * np.diag(hessian)), rounding)
            if (np.abs(grad) <= limit).all():
                break
            step = cho_solve(factor, grad)
            slack = 1e-12 * (1 + abs(value)) + s @ margin_error  # rounding of the objective
            scale = 1.0
            while True:
                trial = objective(w - scale * step)
                if trial <= value - 1e-4 * scale * (grad @ step) + slack or scale < 1e-10:
                    break
                scale /= 2
            w, value = w - scale * step, trial
        else:
            raise RuntimeError("Newton iterations did not converge")
        self.w = w
        self.coef = w if self._rotation is None else self._rotation @ w
        # Sum objective (including the penalty): the common 1/L cancels.
        self.gradient = grad
        self._newton = cho_solve(factor, grad)
        self._gain = cho_solve(factor, Z.T)
        leverage = np.einsum("ij,ji->i", Z, self._gain)
        slack = 1 - curvature * leverage
        self.unstable = ~(slack > MIN_SLACK)
        self._fallback = check_bool("fallback", fallback)
        # Apply the downdated inverse to grad + x_j y_j s_j.
        self._step = (y * s + curvature * (Z @ self._newton)) / np.where(
            self.unstable, 1.0, slack
        )

    def decision_function(self, X):
        return check_finite("scores", np.asarray(X, dtype=float) @ self.coef)

    def losses(self, X, y):
        return margin_loss(self.loss, signed_labels(y) * self.decision_function(X))

    def deleted_scores(self, X, cols):
        """Scores on ``X`` after deleting each training point in ``cols``."""
        if not self._fallback and self.unstable[cols].any():
            raise ValueError(
                "a training point has leverage 1 to rounding error, so its Newton deletion step is "
                "undefined; rescale the features, increase lam, or use method='refit'"
            )
        X = np.asarray(X, dtype=float)
        coords = X if self._rotation is None else X @ self._rotation
        updated = self.w - self._newton
        scores = (coords @ updated)[:, None] - (coords @ self._gain[:, cols]) * self._step[cols]
        return check_finite("deleted scores", scores)

    def delta(self, X, y, cols):
        return self._delta_block(X, y, cols).rounded()

    def _delta_block(self, X, y, cols):
        y = signed_labels(y)
        full = self.losses(X, y)[:, None]
        deleted = margin_loss(self.loss, y[:, None] * self.deleted_scores(X, cols))
        return _Dyadic.difference(full, deleted)


class Logistic(Model):
    """L2-penalised logistic regression without intercept.

    Add a constant column to ``X`` for a (penalised) intercept.

    Parameters
    ----------
    lam
        Penalty per training point; the penalty is ``(lam/2) * L * ||w||^2``.
    loss
        ``"brier"``, ``"log_loss"`` or ``"zero_one"``.
    tol, max_iter
        Newton's method stops when no coefficient alone could lower the mean objective by more than
        ``tol**2 / 2``, or when rounding hides the gradient.  It raises an error if this takes more
        than ``max_iter`` steps.
    """

    deletion_kind = "one Newton step"

    def __init__(
        self, lam: float = 0.25, loss: str = "brier", tol: float = 1e-10, max_iter: int = 100
    ):
        max_iter = check_count("max_iter", max_iter)
        tol = check_scalar("tol", tol)
        if tol <= 0:
            raise ValueError("tol must be positive")
        if check_scalar("lam", lam) <= 0:
            raise ValueError("lam must be positive")
        margin_loss(loss, np.zeros(1))
        self.lam, self.loss, self.tol, self.max_iter = float(lam), loss, tol, max_iter
        self._fallback = False

    def _validate_response(self, y):
        signed_labels(check_response(y, scalar=True))

    def fit(self, X, y, nominal_size=None):
        size = nominal_count(nominal_size, X, y)
        return LogisticFit(
            X, y, self.lam, self.loss, size, self.tol, self.max_iter, self._fallback
        )

    def as_control(self):
        control = copy(self)
        control._fallback = True
        return control
