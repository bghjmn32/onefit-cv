"""Feature standardisation learned inside every training fold."""

from __future__ import annotations

import numpy as np

from .._checks import check_bool, check_count, check_finite, check_samples, check_scalar
from .base import FoldFit, Model

__all__ = ["Standardized", "StandardizedFit"]


class StandardizedFit(FoldFit):
    """Model fitted to one training set whose features were standardised on that set."""

    def __init__(self, owner, X, y, nominal_size):
        X = check_finite("training features", X)
        self.row_norm, self.clip = owner.row_norm, owner.clip
        exponent = np.frexp(abs(X).max(axis=0))[1]
        scaled = np.ldexp(X, -exponent)
        self.center = check_finite("column means", np.ldexp(scaled.mean(axis=0), exponent))
        self.scale = check_finite("column scales", np.ldexp(scaled.std(axis=0), exponent))
        self._kept = np.zeros(X.shape[1], dtype=bool)  # listed columns, never changed
        if owner.passthrough is not None:
            self._kept[owner.passthrough] = True
        # Constant columns cannot be scaled; they and the listed columns keep their units.
        plain = self.scale <= 1e-12 * np.maximum(np.abs(X).max(axis=0, initial=0.0), 1e-300)
        plain |= self._kept
        self.center[plain], self.scale[plain] = 0.0, 1.0
        self.fit = owner.model.fit(self.transform(X), y, nominal_size)

    def transform(self, X):
        """Features as the inner model sees them; the passthrough columns are those of ``X``."""
        data = np.asarray(X, dtype=float)
        with np.errstate(over="ignore"):
            diff = data - self.center
        free = ~self._kept
        if not free.any():
            return data.copy()
        Z = data.copy()
        mantissa, power = np.frexp(diff[:, free])
        bad = ~np.isfinite(mantissa)
        if bad.any():
            rows, cols = np.nonzero(bad)
            half = data[:, free][rows, cols] / 2 - self.center[free][cols] / 2
            mantissa[bad], power[bad] = np.frexp(half)
            power[bad] += 1
        scale, exponent = np.frexp(self.scale[free])
        mantissa, shift = np.frexp(mantissa / scale)
        power += shift - exponent
        if self.clip is not None:
            limit, exp = np.frexp(self.clip)
            clipped = ((power > exp) | ((power == exp) & (abs(mantissa) > limit))
                       | (limit == 0))
            clipped &= mantissa != 0
            mantissa[clipped] = np.copysign(limit, mantissa[clipped])
            power[clipped] = exp
        if self.row_norm:
            # The free columns make up what the kept ones leave of the squared norm d.
            kept = np.minimum(abs(Z[:, self._kept]), Z.shape[1])
            room = Z.shape[1] - (kept ** 2).sum(axis=1, keepdims=True)
            if (room <= 0).any():
                raise ValueError(
                    "row_norm targets norm sqrt(d), but the passthrough columns alone "
                    "already exceed it; they must be indicators or of similar size"
                )
            floor = np.frexp(1e-8)[1]
            largest = np.where(mantissa != 0, power, floor).max(axis=1, keepdims=True)
            row_power = np.maximum(largest, floor)
            with np.errstate(under="ignore"):
                scaled = np.ldexp(mantissa, power - row_power)
                norm = np.linalg.norm(scaled, axis=1, keepdims=True)
                denom = np.maximum(norm, np.ldexp(1e-8, -row_power))
                Z[:, free] = scaled * (np.sqrt(room) / denom)
        else:
            Z[:, free] = np.ldexp(mantissa, power)
        return Z

    @property
    def extra_fits(self):
        return self.fit.extra_fits

    def losses(self, X, y):
        return self.fit.losses(self.transform(X), y)

    def _loss_units(self, X, y):
        return self.fit._loss_units(self.transform(X), y)

    def _delta_block(self, X, y, cols):
        return self.fit._delta_block(self.transform(X), y, cols)

    def delta(self, X, y, cols):
        return self.fit.delta(self.transform(X), y, cols)


class Standardized(Model):
    """Centre and scale the columns with the training fold's statistics, then fit ``model``.

    The deletion formula of ``model`` is applied to the transformed data, with the means and
    standard deviations of the training fold held fixed.  Their own dependence on a deleted
    point is of order ``1/L`` per column and is not part of ``delta``; ``method="refit"``
    and ``method="subsample"`` recompute them.  Summed over a column of the deletion table these
    terms do not vanish, so :meth:`~cvtrace.CVTraceResult.expected_risk_variance` refuses results
    of the analytic method and accepts those of ``method="refit"``. Conditional selection
    intervals and winner locks likewise require preprocessing-aware refits.

    Parameters
    ----------
    model
        Any model of this package.
    passthrough
        Indices of columns that reach the model exactly as given, such as indicators and an
        intercept: not centred, scaled, truncated or rescaled.  Other columns that are constant
        in the training fold are not centred or scaled either.
    clip
        Truncate the standardised values to ``[-clip, clip]``.
    row_norm
        Rescale free features to give the whole row norm ``sqrt(d)`` when the free
        norm exceeds ``1e-8``. The denominator is floored at ``1e-8``, so zero rows
        stay zero. All-passthrough rows are unchanged.
        Leave pool-standardised indicators out of ``passthrough``
        when their squared norm can reach d, so they participate in rescaling.
    """

    frozen_preprocessing = True

    def __init__(self, model: Model, passthrough=None, clip: float | None = None,
                 row_norm: bool = False):
        self.model, self.passthrough = model, passthrough
        if clip is not None:
            clip = check_scalar("clip", clip)
            if clip < 0:
                raise ValueError("clip must be non-negative")
        self.clip, self.row_norm = clip, check_bool("row_norm", row_norm)
        self.has_deletion, self.fit_units = model.has_deletion, model.fit_units
        self.deletion_kind = f"{model.deletion_kind}; fold standardisation held fixed"

    @property
    def loss_bounds(self):
        return self.model.loss_bounds

    @property
    def scores_classes(self):
        return self.model.scores_classes

    def loss_scale(self, y):
        return self.model.loss_scale(y)

    def _validate_response(self, y):
        self.model._validate_response(y)

    def fit(self, X, y, nominal_size=None):
        check_samples(X, y)
        self._validate_response(y)
        if nominal_size is not None:
            nominal_size = check_count("nominal_size", nominal_size)
        return StandardizedFit(self, X, y, nominal_size)

    def as_control(self):
        return Standardized(self.model.as_control(), self.passthrough, self.clip, self.row_norm)

    def diagnostics(self, fits):
        return self.model.diagnostics([fit.fit for fit in fits])
