"""The K base fits of a cross-validation run, shared by every variance estimator."""

from __future__ import annotations

from fractions import Fraction

import numpy as np

from ._checks import check_count
from .core import _UNIT, CVTraceResult, _Dyadic, _ratio_value, _scatter


class FoldRun:
    """Fits the ``K`` fold models once and serves losses and deletion blocks from them."""

    def __init__(self, model, X, y, folds):
        # A learner may reuse the caller's buffers during its first fit.
        X, y, folds = np.array(X, copy=True), np.array(y, copy=True), folds.copy()
        self.model, self.X, self.y, self.folds = model, X, y, folds
        self.K, self.b = folds.shape
        self.train = [np.delete(folds, t, axis=0).ravel() for t in range(self.K)]
        self.fits = [model.fit(X[rows], y[rows]) for rows in self.train]
        self.loss_units = np.empty(len(y), dtype=object)
        for t, rows in enumerate(folds):
            self.loss_units[rows] = self.fits[t]._loss_units(*self.held(t))
        self.losses = _Dyadic(self.loss_units).rounded()

    def held(self, t):
        """Advanced indexing gives each evaluation its own writable buffers."""
        rows = self.folds[t]
        return self.X[rows], self.y[rows]

    def positions(self, t: int, s: int) -> np.ndarray:
        """Rows of the training set of fit ``t`` that hold fold ``s``."""
        start = (s - (s > t)) * self.b
        return np.arange(start, start + self.b)

    def delta(self, t: int, s: int) -> np.ndarray:
        return self.fits[t]._delta_block(*self.held(t), self.positions(t, s))

    def result(self, totals, sums, method, refits=0, keep_fits=False, **info):
        units = check_count("fit_units", self.model.fit_units, 0)
        refits = check_count("refits", refits, 0)
        extra = refits * units + sum(check_count("extra_fits", fit.extra_fits, 0)
                                     for fit in self.fits)
        bounds = self.model.loss_bounds
        if bounds is None and all(getattr(fit, "boolean", False) for fit in self.fits):
            bounds = (0.0, 1.0)  # the loss function returns booleans
        return CVTraceResult(
            self.losses, self.folds, _ratio_value(_scatter(self.loss_units[self.folds], _UNIT)),
            totals.mean(), totals.rows(), sums.rows() if sums else None,
            _exact_columns=tuple(sums.values) if sums else None,
            _exact_losses=tuple(Fraction(v, _UNIT) for v in self.loss_units),
            _exact_q=tuple(totals.values),
            method=method, n_base_fits=self.K * units,
            n_extra_fits=extra, loss_bounds=bounds,
            info={"loss": self.model.loss_scale(self.y), **info,
                  **({} if method == "refit" else self.model.diagnostics(self.fits))},
            frozen_preprocessing=self.model.frozen_preprocessing and method == "analytic",
            fits=tuple(self.fits) if keep_fits else None,
        )
