r"""Bagged ensembles, and the refit-on-a-subsample estimator for arbitrary learners.

*Out-of-bag deletion.* With uniform fixed-size bootstrap draws and fixed fitting settings,
conditioning on omission samples from the remaining points at the original draw size. Averaging
the available trees estimates this infinite-forest predictor. A literal finite refit can differ
in draw size, weights, number of trees and randomness.  A point that every tree has drawn has no
such average; it is reported, never treated as a point without influence.

*Subsampled refits.*  For any other learner, delete ``m`` random points per fold and refit.  A
table that is available for free (the analytic deletion, or zero) serves as control variate, and
the sampled pairs are reweighted so that the trace is unbiased over the sampling.
"""

from __future__ import annotations

from fractions import Fraction

import numpy as np

from .._checks import (
    check_bool,
    check_count,
    check_finite,
    check_labels,
    check_response,
    check_samples,
    nominal_count,
)
from .._folds import FoldRun
from ..core import (
    CVTraceResult,
    _BlockSums,
    _centered_units,
    _Dyadic,
    _fold_table,
    _integer_array,
    _ratio_value,
    _trace_sums,
)
from .base import FoldFit, Model, _clone_estimator, class_loss, content_key, signed_labels

__all__ = ["BaggedEnsemble", "BaggedFit", "is_bootstrap_ensemble", "subsample_trace"]


def is_bootstrap_ensemble(estimator) -> bool:
    """True for scikit-learn forests and bagging estimators that draw bootstrap samples."""
    from sklearn.ensemble import BaggingClassifier, BaggingRegressor
    from sklearn.ensemble._forest import BaseForest

    return isinstance(estimator, BaseForest | BaggingClassifier | BaggingRegressor) and bool(
        getattr(estimator, "bootstrap", False)
    )


class BaggedFit(FoldFit):
    """Forest or bagging ensemble fitted to one training set."""

    def __init__(self, estimator, X, y, loss, oob_missing="raise"):
        from sklearn.base import is_classifier

        self.loss, self.classifier = loss, is_classifier(estimator)
        target = check_labels(y) if self.classifier else np.asarray(y, dtype=float)
        self.model = _clone_estimator(estimator).fit(X.copy(), target.copy())
        if self.classifier:  # one indicator column per class
            target = (target[:, None] == self.model.classes_).astype(float)
        members = self.model.estimators_
        self.omits = np.ones((len(members), len(target)))  # tree x training point
        for tree, sample in enumerate(self.model.estimators_samples_):
            self.omits[tree, sample] = 0.0
        self.oob_members = self.omits.sum(axis=0).astype(int)
        self.oob_missing = np.flatnonzero(self.oob_members == 0)
        if self.oob_missing.size and oob_missing == "raise":
            raise RuntimeError(
                f"{self.oob_missing.size} of {len(target)} training points are in the bootstrap "
                f"sample of all {len(members)} ensemble members, so their out-of-bag deletion is "
                "undefined; use more members, method='subsample', or oob_missing='mean'"
            )
        # Fallback without retraining: predict the training mean with the point left out.
        self._mean_without = None
        if len(target) > 1:
            values, unit = _integer_array(target)
            survivors = values.sum(axis=0) - values
            self._mean_without = np.asarray(survivors / (unit * (len(target) - 1)), dtype=float)
        self._cache = (None, None)

    def _member_scores(self, X):
        """``(member, point)`` predictions, with a trailing class axis for classifiers."""
        key = content_key(X)
        if key is not None and self._cache[0] == key:
            return self._cache[1]
        members = self.model.estimators_
        features = getattr(self.model, "estimators_features_", [slice(None)] * len(members))
        shape = (len(self.model.classes_),) if self.classifier else ()
        out = np.zeros((len(members), len(X)) + shape)
        for t, (member, cols) in enumerate(zip(members, features, strict=True)):
            features_t = X[:, cols].copy()
            if self.classifier:
                # Members see labels encoded as positions, and maybe not all of them.
                if hasattr(member, "predict_proba"):
                    seen = np.asarray(member.classes_, dtype=int)
                    probabilities = check_finite("member probabilities", member.predict_proba(
                        features_t
                    ))
                    if probabilities.shape != (len(X), len(seen)):
                        raise ValueError("member probability shape disagrees with its classes")
                    out[t][:, seen] = probabilities
                else:  # a member without probabilities casts one vote, as in scikit-learn
                    vote = check_finite("votes", member.predict(features_t)).astype(int)
                    out[t][np.arange(len(X)), vote] = 1.0
            else:
                out[t] = member.predict(features_t)
        self._cache = (key, out)
        return out

    def _loss(self, score, y):
        if self.classifier:
            if score.ndim == 3:
                # Score one row per (observation, deletion) pair.
                m, r, classes = score.shape
                return class_loss(self.loss, score.reshape(m * r, classes), self.model.classes_,
                                  np.repeat(y, r)).reshape(m, r)
            return class_loss(self.loss, score, self.model.classes_, np.asarray(y))
        y = np.asarray(y, dtype=float)
        y = y.reshape(y.shape + (1,) * (score.ndim - 1))
        if self.loss == "squared":
            return (score - y) ** 2
        check_finite("scores", score)
        return ((score > 0) != (check_labels(y) > 0)).astype(float)

    def losses(self, X, y):
        return self._loss(self._member_scores(X).mean(axis=0), y)

    def delta(self, X, y, cols):
        return self._delta_block(X, y, cols).rounded()

    def _delta_block(self, X, y, cols):
        scores = self._member_scores(X)
        omits = self.omits[:, cols]
        count = omits.sum(axis=0)
        # (point, deletion), with the class axis last for classifiers
        deleted = np.moveaxis(np.tensordot(omits, scores, (0, 0)), 0, 1)
        deleted = deleted / np.maximum(count, 1).reshape((-1,) + (1,) * (scores.ndim - 2))
        never_omitted = count == 0
        if never_omitted.any():
            if self._mean_without is None:
                raise ValueError("cannot delete the only training point")
            deleted[:, never_omitted] = self._mean_without[cols][never_omitted]
        return _Dyadic.difference(self.losses(X, y)[:, None], self._loss(deleted, y))


class BaggedEnsemble(Model):
    """Bootstrap ensemble with out-of-bag deletion.

    Parameters
    ----------
    estimator
        A scikit-learn random forest or bagging estimator with ``bootstrap=True``.  Classifiers
        may have any labels, two or more.  They are scored by the class probabilities averaged
        over the members; a member without ``predict_proba`` votes for its predicted label.
    loss
        ``"squared"`` or ``"zero_one"``.  For classifiers these are the losses of
        :func:`~cvtrace.models.base.class_loss`, the same as for any other wrapped classifier;
        ``"squared"`` is the Brier score and may be written ``"brier"``.  With ``"zero_one"`` a
        regression ensemble is scored by the sign of its average, for labels in ``{-1, 1}`` or
        ``{0, 1}``.
    oob_missing
        What to do with a training point that no tree leaves out, which happens to a fraction
        of about ``0.63 ** n_estimators`` of the points.  ``"raise"`` (default) stops with an
        error.  ``"mean"`` replaces the missing average by the training mean without the point.
        The number of such points is reported as ``result.info["oob_missing_count"]``.

    Notes
    -----
    The deletion averages about 37% of the trees, so a small ensemble adds Monte Carlo noise to
    the trace.  Use a few hundred trees, or ``method="subsample"``, which refits the ensemble.
    """

    deletion_kind = "out-of-bag"

    def __init__(self, estimator, loss: str = "squared", oob_missing: str = "raise"):
        if not is_bootstrap_ensemble(estimator):
            raise TypeError("estimator must be a forest or bagging estimator with bootstrap=True")
        from sklearn.base import is_classifier

        self.scores_classes = is_classifier(estimator)
        if loss not in ("squared", "zero_one") and not (loss == "brier" and self.scores_classes):
            raise ValueError("loss must be 'squared' or 'zero_one', or 'brier' for a classifier")
        if oob_missing not in ("raise", "mean"):
            raise ValueError("oob_missing must be 'raise' or 'mean'")
        self.estimator, self.loss, self.oob_missing = estimator, loss, oob_missing

    def _validate_response(self, y):
        check_response(y, scalar=True)
        if self.loss == "zero_one" and not self.scores_classes:
            signed_labels(y)

    def fit(self, X, y, nominal_size=None):
        # A refit after a deletion only needs its losses, so it must not demand out-of-bag trees.
        policy = self.oob_missing if nominal_count(nominal_size, X, y) == len(y) else "mean"
        y = np.asarray(y)
        if self.loss == "zero_one" and not self.scores_classes:
            y = signed_labels(y)
        return BaggedFit(self.estimator, np.asarray(X), y, self.loss, policy)

    def as_control(self):
        return BaggedEnsemble(self.estimator, self.loss, "mean")

    def diagnostics(self, fits):
        return {
            "oob_missing_count": int(sum(fit.oob_missing.size for fit in fits)),
            "min_oob_members": int(min(fit.oob_members.min() for fit in fits)),
        }


def subsample_trace(
    model: Model,
    X: np.ndarray,
    y: np.ndarray,
    folds: np.ndarray,
    m: int | None = None,
    rng: np.random.Generator | int | None = 0,
    control_variate: bool = True,
    keep_fits: bool = False,
) -> CVTraceResult:
    r"""Cross-fold trace from ``K (K-1) m`` deletion refits, all counted in ``n_extra_fits``.

    With ``C0`` the trace of the control table, the estimate is
    ``C0 + (b/m)^2 / n * sum (B_ij B_ji - B0_ij B0_ji)`` over sampled pairs.  It is unbiased for
    the exact-deletion trace given fixed deletion and control tables. Use reproducible learner
    randomness; otherwise the target can also average over fitting randomness.  ``m = b`` recovers
    the exact-deletion trace and is labelled ``"refit"``. The default is min(5, b).
    For ``m >= 2``, ``info["C_subsample_se"]`` estimates the sampling error of C by a
    delete-one jackknife within each fold, with a finite-population correction.
    """
    X, y = np.asarray(X), np.asarray(y)
    check_samples(X, y)
    n = len(y)
    folds = _fold_table(folds, n)
    K, b = folds.shape
    if m is None:
        m = min(5, b)
    m = check_count("m", m)
    if m > b:
        raise ValueError("m must lie between 1 and the fold size")
    rng = np.random.default_rng(rng)
    keep_fits = check_bool("keep_fits", keep_fits)
    use_control = check_bool("control_variate", control_variate) and model.has_deletion and m < b
    model = model.as_control()
    model._validate_response(y)
    run = FoldRun(model, X, y, folds)
    X, y, folds = run.X, run.y, run.folds
    if use_control:
        combined, _ = _trace_sums(run.delta, folds)
    else:
        combined = _BlockSums(n)
    C0 = combined.mean()

    picks = [np.sort(rng.choice(b, m, replace=False)) for _ in range(K)]
    pairs = [(t, s) for t in range(K) for s in range(K) if s != t]
    exact, proxy, sums = {}, {}, _BlockSums(n)
    for t, s in pairs:
        rows = run.positions(t, s)[picks[s]]
        table = _Dyadic(np.empty((b, m), dtype=object))
        for c, row in enumerate(rows):
            keep = np.delete(run.train[t], row)
            refit = model.fit(X[keep], y[keep], nominal_size=len(run.train[t]))
            table.data[:, c] = run.loss_units[folds[t]] - refit._loss_units(*run.held(t))
        exact[t, s] = _centered_units(table, picks[t])
        if m == b:
            sums.add_columns(folds[s][picks[s]], table)
        if use_control:
            control = run.fits[t]._delta_block(*run.held(t), rows)
            if not isinstance(control, _Dyadic):
                control = check_finite("sampled control", control)
            if control.shape != (b, m):
                raise ValueError(f"sampled control blocks must have shape ({b}, {m})")
            proxy[t, s] = _centered_units(control, picks[t])
    totals = _BlockSums(K * m)
    sampled = np.arange(K * m).reshape(K, m)
    for t, s in pairs:
        if t < s:
            totals.add_pair(sampled[t], sampled[s], exact[t, s], exact[s, t])
            if use_control:
                totals.add_pair(sampled[t], sampled[s], proxy[t, s], proxy[s, t], sign=-1)
    full = m == b
    info = {}
    weight = Fraction(b * b, m * m)
    spread = Fraction()
    for t in range(K):
        correction = [totals.values[i] * weight for i in sampled[t]]
        for row, value in zip(folds[t][picks[t]], correction, strict=True):
            combined.values[row] += value
        if m >= 2 and not full:
            # The fixed control cancels from the delete-one jackknife.
            mean = sum(correction) / m
            spread += sum((value - mean)**2 for value in correction) / (m - 1)
    if m >= 2:
        variance = Fraction(4 * m * (b - m), n * n * b) * spread
        info["C_subsample_se"] = float(_ratio_value(variance, root=True))
    return run.result(
        combined, sums if full else None,
        "refit" if full else "subsample",
        refits=len(pairs) * m, keep_fits=keep_fits, m=m, control_trace=C0,
        control_variate=model.deletion_kind if use_control else "none", **info,
    )
