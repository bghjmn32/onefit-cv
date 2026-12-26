"""High-level entry point."""

from __future__ import annotations

import warnings
from dataclasses import replace

import numpy as np

from ._checks import check_bool, check_count, check_response
from ._folds import FoldRun
from .core import CVTraceResult, _check_inference, _fold_table, _trace_sums, fold_indices
from .models.base import BlackBox, Model
from .models.ensembles import BaggedEnsemble, is_bootstrap_ensemble, subsample_trace

__all__ = ["as_model", "cv_trace"]

Methods = ("auto", "analytic", "subsample", "refit")


def as_model(learner, loss=None) -> Model:
    """Wrap ``learner`` in the interface used by :func:`cv_trace`.

    Models of this package pass through. Bootstrap ensembles use
    :class:`~cvtrace.models.BaggedEnsemble` for ``"squared"``, ``"zero_one"`` and
    classifier ``"brier"``. Other losses, estimators and functions use
    :class:`~cvtrace.models.BlackBox` with deletion refits.

    Both score classifiers in the same way.  ``"squared"`` or ``"brier"`` is the Brier score of
    the predicted class probabilities on the 0/1 indicator scale, whatever the coding of the
    labels, and ``"zero_one"`` the misclassification indicator; see
    :func:`~cvtrace.models.base.class_loss`.

    Examples
    --------
    >>> from sklearn.linear_model import Ridge
    >>> from cvtrace import as_model
    >>> type(as_model(Ridge(), loss="absolute")).__name__
    'BlackBox'
    """
    if isinstance(learner, Model):
        if loss is not None:
            raise ValueError("set the loss on the model itself")
        return learner
    if loss is None:
        loss = "squared"
    if callable(loss):
        return BlackBox(learner, loss)
    if not isinstance(loss, str):
        raise ValueError("loss must be a name or a callable")
    if is_bootstrap_ensemble(learner):
        from sklearn.base import is_classifier

        if loss in ("squared", "zero_one") or (loss == "brier" and is_classifier(learner)):
            return BaggedEnsemble(learner, loss)
    return BlackBox(learner, loss)


def cv_trace(
    learner,
    X: np.ndarray,
    y: np.ndarray,
    K: int = 5,
    *,
    loss=None,
    method: str = "auto",
    m: int | None = None,
    folds: np.ndarray | None = None,
    seed: int | np.random.Generator | None = None,
    keep_fits: bool = False,
    clip: bool | str = True,
    finite_holdout: int | None = None,
    holdout_losses=None,
    loss_bounds: tuple[float, float] | None = None,
) -> CVTraceResult:
    """Run K-fold cross-validation and estimate the variance of its error estimate.

    Parameters
    ----------
    learner
        A model of :mod:`cvtrace.models`, a scikit-learn estimator, or a function
        ``learner(X_train, y_train) -> predict``.
    X, y
        Data with matching nonempty sample axes. ``len(y)`` must be a multiple of ``K``.
        Scalar learners require a vector. Ridge, kernel ridge and nearest-neighbour
        regression also support response matrices with one or more columns.
    loss
        Loss for wrapped learners: ``"squared"`` (default), ``"absolute"``, ``"zero_one"``,
        ``"brier"``, classifier ``"log_loss"`` or a pointwise function ``loss(prediction, y)``. For
        classifiers ``"squared"`` is the Brier score, see :func:`as_model`.
    method
        ``"analytic"``
            The model's deletion formula. By default ``result.n_extra_fits == 0``. Explicit
            hybrid deletion policies and ``TrajectoryNet(check_refits=...)`` add counted refits.
        ``"subsample"``
            Refits after deleting ``m`` points per fold: ``K (K-1) m`` extra fits.
        ``"refit"``
            Refits after deleting every point: ``(K-1) n`` extra fits.
        ``"auto"``
            ``"analytic"`` when a deletion formula exists and ``"subsample"`` otherwise.
    m
        Number of deletions per fold. Applies only to ``method="subsample"``, including
        when selected by ``"auto"``. Defaults to min(5, fold size).
    folds
        Optional ``(K, b)`` index array.  By default folds are contiguous when ``seed`` is
        ``None``, which is only appropriate for data in random order, and a random partition
        otherwise.
    seed
        Seed for the partition and for the choice of deleted points.
    keep_fits
        Store the ``K`` fitted models in ``result.fits``.
    clip, finite_holdout, holdout_losses, loss_bounds
        Optional inference defaults, validated before fitting. See
        :meth:`CVTraceResult.interval_report`. A holdout argument supplied at evaluation
        replaces both holdout defaults. Observed loss bounds are checked after scoring.
        ``loss_bounds`` defaults to ``(0, 1)`` for ``"zero_one"`` and for a loss function that
        returns booleans, and is unknown otherwise.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import cv_trace
    >>> from cvtrace.models import Ridge
    >>> rng = np.random.default_rng(0)
    >>> X = rng.normal(size=(100, 5))
    >>> result = cv_trace(Ridge(0.1), X, X[:, 0] + rng.normal(size=100), K=5)
    >>> low, high = result.interval()
    >>> low < result.estimate < high, result.n_extra_fits
    (True, 0)
    """
    keep_fits = check_bool("keep_fits", keep_fits)
    if method not in Methods:
        raise ValueError(f"unknown method {method!r}; choose from {Methods}")
    model = as_model(learner, loss)
    X, y = np.asarray(X), check_response(y)
    if X.ndim < 1 or y.ndim < 1:
        raise ValueError("X and y must be arrays with one entry per observation")
    n = len(y)
    if len(X) != n:
        raise ValueError("X and y have different lengths")
    if n == 0:
        raise ValueError("X and y are empty")
    if m is not None:
        m = check_count("m", m)
    rng = np.random.default_rng(seed)
    if folds is None:
        if seed is None and _is_sorted(y):
            warnings.warn(
                "y is sorted and the folds are contiguous, so the folds are not exchangeable; "
                "pass seed=... for a random partition", UserWarning, stacklevel=2,
            )
        folds = fold_indices(n, K, None if seed is None else rng)
    else:
        folds = _fold_table(folds, n)
    b = folds.shape[1]
    model._validate_response(y)
    bounds = model.loss_bounds if loss_bounds is None else loss_bounds
    holdout = _check_inference(len(folds), clip, finite_holdout, holdout_losses, bounds)
    if holdout is not None:
        holdout = holdout.copy()
        holdout.flags.writeable = False
    if method == "auto":
        method = "analytic" if model.has_deletion else "subsample"
    if method in ("subsample", "refit"):
        full = method == "refit"
        result = subsample_trace(model, X, y, folds, b if full else m, rng, keep_fits=keep_fits)
    else:
        if not model.has_deletion:
            raise ValueError("this learner has no deletion formula; use 'subsample' or 'refit'")
        run = FoldRun(model, X, y, folds)
        totals, sums = _trace_sums(run.delta, run.folds)
        result = run.result(
            totals, sums, "analytic", keep_fits=keep_fits, deletion=model.deletion_kind
        )
    if clip is True and finite_holdout is None and holdout is None and loss_bounds is None:
        return result
    bounds = result.loss_bounds if loss_bounds is None else loss_bounds
    return replace(result, loss_bounds=bounds, _default_clip=clip,
                   _default_holdout=(finite_holdout, holdout))


def _is_sorted(y) -> bool:
    if y.ndim != 1 or y.size < 2 or y.dtype.kind not in "biuf" or y[0] == y[-1]:
        return False
    return bool((y[1:] >= y[:-1]).all() or (y[1:] <= y[:-1]).all())
