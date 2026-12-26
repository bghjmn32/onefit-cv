"""K-fold cross-validation of ridge, kernel ridge and least squares in closed form.

The scripts that need thousands of data sets per cell use these functions instead of
:func:`cvtrace.cv_trace`.  Both compute the same estimate, ``D`` and ``C``; every smoke run checks
that with :func:`check_against_package`.
"""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from cvtrace.core import clip_variance


@dataclass(frozen=True)
class LinearCV:
    """Out-of-fold quantities; the arrays have one row per test case."""

    residual: np.ndarray  # y minus the out-of-fold prediction
    weights: np.ndarray  # H: predictions are H @ y; zero inside the own fold
    shift: np.ndarray  # change of the residual when a training row is deleted
    dual: np.ndarray  # (K, n): dual coefficients, zero inside the own fold; None in primal form
    coef: np.ndarray  # (K, d): coefficients; None when only a Gram matrix was given


def linear_cv(y, K: int, penalty: float, X=None, gram=None) -> LinearCV:
    """Minimise ``|y - Xw|^2 + penalty * |w|^2`` in every fold; ``penalty`` is the total penalty.

    ``gram`` replaces ``X`` for kernels.  ``penalty = 0`` needs ``X`` with fewer columns than
    training rows.
    """
    n = len(y)
    b, folds = n // K, np.arange(n).reshape(K, -1)
    primal = gram is None and X.shape[1] <= n - b
    if not primal and gram is None:
        gram = X @ X.T
    residual, weights, shift = np.empty(n), np.zeros((n, n)), np.zeros((n, n))
    dual, coef = np.zeros((K, n)), [] if X is not None else None
    for k, test in enumerate(folds):
        train = np.r_[0 : k * b, (k + 1) * b : n]
        if primal:
            A = X[train]
            system = A.T @ A
            system.flat[:: X.shape[1] + 1] += penalty
            half = np.linalg.solve(system, A.T)
            H, w = X[test] @ half, half @ y[train]
            step = (y[train] - A @ w) / (1 - np.einsum("ij,ji->i", A, half))
        else:
            system = gram[np.ix_(train, train)].copy()
            system.flat[:: len(train) + 1] += penalty
            inverse = np.linalg.inv(system)
            H, a = gram[np.ix_(test, train)] @ inverse, inverse @ y[train]
            dual[k, train] = a
            w = X[train].T @ a if X is not None else None
            step = a / np.diag(inverse)
        residual[test] = y[test] - H @ y[train]
        weights[np.ix_(test, train)] = H
        shift[np.ix_(test, train)] = H * step
        if coef is not None:
            coef.append(w)
    return LinearCV(residual, weights, shift, None if primal else dual,
                    None if coef is None else np.array(coef))


def deletion_table(cv: LinearCV) -> np.ndarray:
    """Squared loss now minus squared loss after deleting each training row."""
    return -cv.shift * (2 * cv.residual[:, None] + cv.shift)


def centred(table: np.ndarray, K: int) -> np.ndarray:
    """Subtract the fold mean from every column and multiply by b / (b - 1)."""
    n = len(table)
    b = n // K
    block = table.reshape(K, b, -1)
    return ((block - block.mean(axis=1, keepdims=True)) * (b / (b - 1))).reshape(n, -1)


def components(losses: np.ndarray, table: np.ndarray, K: int) -> tuple[float, float]:
    """``D`` and ``C`` of the paper."""
    P = centred(table, K)
    D = losses.reshape(K, -1).var(axis=1, ddof=1).mean()
    return float(D), float(np.einsum("ij,ji->", P, P) / len(losses))


def spread(cv: LinearCV, K: int) -> float:
    """u = v / (K - 1 + v), with v the average sum of squared prediction weights."""
    v = np.einsum("ij,ij->", cv.weights, cv.weights) / len(cv.residual)
    return float(v / (K - 1 + v))


def one_number(D: float, risk: float, u: float, K: int) -> float:
    """``D`` plus the variance that the within-fold formula misses, from ``u`` alone."""
    return D + 4 * (K - 1) * risk**2 * u * (1 - u) ** 2


def clipped(D: float, C: float, n: int, K: int) -> float:
    """The variance used by the package interval."""
    return clip_variance(D, C, K, n // K)


def check_against_package(seed: int = 0) -> float:
    """Largest relative difference to :func:`cvtrace.cv_trace` on small random problems."""
    import cvtrace

    rng, worst = np.random.default_rng(seed), 0.0
    for d in (8, 60):
        X = rng.normal(size=(40, d))
        y = X[:, 0] + rng.normal(size=40)
        package = cvtrace.cv_trace(cvtrace.Ridge(0.05), X, y, K=5)
        cv = linear_cv(y, 5, 0.05 * 32, X=X)
        D, C = components(cv.residual**2, deletion_table(cv), 5)
        for ours, theirs in ((np.mean(cv.residual**2), package.estimate), (D, package.D),
                             (C, package.C)):
            worst = max(worst, abs(ours - theirs) / abs(theirs))
    if worst > 1e-8:
        raise AssertionError(f"closed form and package differ by {worst:.1e}")
    return worst
