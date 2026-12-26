"""Leave-one-row-out predictions of fitted scikit-learn estimators, without fitting again.

Ridge, least squares, kernel ridge, nearest neighbours and bootstrap forests can say what they would
have predicted without a given training row. That is all :func:`cvtrace.cross_val_ci` needs, so it
trains no extra model for them. Any other learner, and any unusual option of these, raises
:class:`NoFormula`, and the caller trains two more models instead.
"""

from __future__ import annotations

import numpy as np
from scipy.linalg import LinAlgError, cho_factor, cho_solve

from .models.base import Model

__all__ = ["NoFormula", "find_formula", "most_rows"]

#: ``1 - leverage`` below this has too few correct digits to divide by
SLACK = 1e-9
#: with fewer trees that did not draw a row, their average is mostly noise
MIN_TREES = 10


class NoFormula(Exception):
    """This estimator, with these options, has no deletion formula here."""


def _plain(estimator, *options):
    """Refuse options that change the objective, unless they have the listed value."""
    for name, value in options:
        found = getattr(estimator, name, value)
        if not (found is value or (np.ndim(found) == 0 and found == value)):
            raise NoFormula(f"{name}={found!r}")


def _vector(y):
    y = np.asarray(y)
    if y.ndim != 1:
        raise NoFormula("several outputs")
    return y


class _Fitted:
    """A fitted fold model and its predictions with single training rows deleted.

    ``output(Z)`` has shape ``(m,)`` or ``(m, classes)``. ``deleted(Z, cols)`` has one more axis,
    second, for the training rows ``cols``, one at a time.
    """

    classes = None

    def __init__(self, fitted, needs):
        self.fitted, self.needs = fitted, needs

    def _labels(self, votes):
        """Most probable class; ties go to the first, as in scikit-learn."""
        return self.classes[np.argmax(votes, axis=-1)]

    def _wanted(self, raw):
        """From averages of targets or class shares to the output that the score needs."""
        if self.classes is None:
            return raw
        return self._labels(raw) if self.needs == "predict" else raw

    def output(self, Z):
        return self._wanted(self._raw(Z))

    def deleted(self, Z, cols):
        return self._wanted(self._raw_deleted(Z, cols))

    def check(self, Z):
        """Fall back to refitting if this module and the estimator disagree on new rows."""
        ours = self.output(Z)
        theirs = np.asarray(self.fitted.predict(Z) if self.needs == "predict"
                            else self.fitted.predict_proba(Z))
        if ours.shape != theirs.shape:
            raise NoFormula("unexpected shape of the predictions")
        if ours.dtype.kind in "fc" and theirs.dtype.kind in "fc":
            same = np.allclose(ours, theirs, rtol=1e-6, atol=1e-6 * max(1.0, abs(theirs).max()))
        else:
            same = np.array_equal(ours, theirs)
        if not same:
            raise NoFormula("the predictions differ from those of the estimator")


# ----------------------------------------------------------------- predictions linear in the labels
class _Linear(_Fitted):
    """Predictions ``H y`` with ``H`` free of the labels.

    Deleting row ``j`` subtracts ``H[:, j] * (y[j] - fit[j]) / (1 - h[j])`` with the leverage
    ``h[j]``. This is an identity, no approximation (leave-one-out formula of least squares).
    """

    def __init__(self, fitted, needs, targets, weights, slack, step):
        super().__init__(fitted, needs)
        if not np.all(slack > SLACK):
            raise NoFormula("a training row has leverage one")
        self._weights, self._targets = weights, targets
        self._step = step / slack[:, None]
        self._cache = None, None

    def _hat(self, Z):
        if self._cache[0] is not Z:
            self._cache = Z, self._weights(Z)
        return self._cache[1]

    def _raw(self, Z):
        out = self._hat(Z) @ self._targets
        return out[:, 0] if out.shape[1] == 1 else out

    def _raw_deleted(self, Z, cols):
        base = self._hat(Z) @ self._targets
        out = base[:, None, :] - self._hat(Z)[:, cols, None] * self._step[cols]
        return out[..., 0] if out.shape[2] == 1 else out

    def _labels(self, score):
        if len(self.classes) == 2:
            return self.classes[(score > 0).astype(int)]
        return super()._labels(score)


def _ridge_system(X, alpha, intercept, targets):
    """Weights of the training rows, ``1 - leverage`` and residuals of (penalised) least squares."""
    L, d = X.shape
    center = X.mean(axis=0) if intercept else np.zeros(d)
    A, share = X - center, 1 / L if intercept else 0.0
    if d >= L and alpha <= 0:
        raise NoFormula("least squares with at least as many features as rows")
    try:
        if d < L:
            half = cho_solve(cho_factor(A.T @ A + alpha * np.eye(d)), A.T)  # d x L
            slack = 1 - np.einsum("ij,ji->i", A, half) - share

            def weights(Z):
                return (Z - center) @ half + share

            fitted = A @ (half @ targets) + share * targets.sum(axis=0)
            return weights, slack, targets - fitted
        inverse = cho_solve(cho_factor(A @ A.T + alpha * np.eye(L)), np.eye(L))
    except (LinAlgError, ValueError) as exc:
        raise NoFormula("singular system") from exc

    def weights(Z):
        return ((Z - center) @ A.T) @ inverse + share

    # 1 - leverage and the residual are differences of nearly equal numbers if alpha is small.
    return weights, alpha * np.diag(inverse) - share, (
        alpha * inverse @ targets - share * targets.sum(axis=0))


def _linear_model(estimator, X, y, needs):
    from sklearn.base import clone
    from sklearn.linear_model import LinearRegression, Ridge, RidgeClassifier
    from sklearn.preprocessing import LabelBinarizer

    _plain(estimator, ("positive", False), ("class_weight", None))
    least_squares = type(estimator) is LinearRegression
    if not least_squares and type(estimator) not in (Ridge, RidgeClassifier):
        raise NoFormula("not one of the known linear models")
    alpha = 0.0 if least_squares else estimator.alpha
    if np.ndim(alpha) or alpha < 0:
        raise NoFormula("one penalty per target")
    y, classes = _vector(y), None
    fitted = clone(estimator).fit(X, y)
    if type(estimator) is RidgeClassifier:
        classes = fitted.classes_
        targets = LabelBinarizer(pos_label=1, neg_label=-1).fit_transform(y).astype(float)
    else:
        targets = np.asarray(y, dtype=float)[:, None]
    weights, slack, step = _ridge_system(X, float(alpha), estimator.fit_intercept, targets)
    model = _Linear(fitted, needs, targets, weights, slack, step)
    model.classes = classes
    return model


def _kernel_model(estimator, X, y, needs):
    from sklearn.base import clone

    if np.ndim(estimator.alpha) or estimator.alpha <= 0 or estimator.kernel == "precomputed":
        raise NoFormula("one penalty per target, or a precomputed kernel")
    targets = np.asarray(_vector(y), dtype=float)[:, None]
    fitted = clone(estimator).fit(X, y)
    gram = fitted._get_kernel(X)
    try:
        system = gram + float(estimator.alpha) * np.eye(len(X))
        inverse = cho_solve(cho_factor(system), np.eye(len(X)))
    except LinAlgError as exc:
        raise NoFormula("the kernel matrix is not positive definite") from exc

    def weights(Z):
        return fitted._get_kernel(Z, X) @ inverse

    # The penalty cancels between the residual and 1 - leverage.
    slack = np.diag(inverse)
    if not np.all(slack * float(estimator.alpha) > SLACK):
        raise NoFormula("a training row has leverage one")
    model = _Linear(fitted, needs, targets, weights, np.ones(len(X)), inverse @ targets
                    / slack[:, None])
    return model


# ------------------------------------------------------------------------------- nearest neighbours
class _Neighbors(_Fitted):
    """Without one of its ``k`` neighbours, a new row is predicted with the next one."""

    def __init__(self, estimator, X, y, needs):
        from sklearn.base import clone, is_classifier

        if estimator.weights not in ("uniform", "distance") or estimator.metric == "precomputed":
            raise NoFormula("custom weights or precomputed distances")
        y = _vector(y)
        super().__init__(clone(estimator).fit(X, y), needs)
        self.k = estimator.n_neighbors
        if self.k >= len(X):
            raise NoFormula("no neighbour to spare")
        if is_classifier(estimator):
            self.classes = self.fitted.classes_
            self._targets = (y[:, None] == self.classes).astype(float)
        else:
            self._targets = np.asarray(y, dtype=float)[:, None]
        self._size, self._cache = len(X), (None, None)

    def _near(self, Z):
        if self._cache[0] is not Z:
            self._cache = Z, self.fitted.kneighbors(Z, n_neighbors=self.k + 1)
        return self._cache[1]

    def _mean(self, distance, index):
        if self.fitted.weights == "uniform":
            return self._targets[index].mean(axis=1)
        with np.errstate(divide="ignore"):
            weight = 1 / distance
        same = np.isinf(weight)
        weight = np.where(same.any(axis=1, keepdims=True), same, weight)
        total = np.einsum("ij,ijc->ic", weight, self._targets[index])
        return total / weight.sum(axis=1, keepdims=True)

    def _shape(self, values):
        return values[..., 0] if self.classes is None else values

    def _raw(self, Z):
        distance, index = self._near(Z)
        return self._shape(self._mean(distance[:, : self.k], index[:, : self.k]))

    def _raw_deleted(self, Z, cols):
        distance, index = self._near(Z)
        base = self._mean(distance[:, : self.k], index[:, : self.k])
        out = np.repeat(base[:, None, :], len(cols), axis=1)
        place = np.full(self._size, -1)
        place[cols] = np.arange(len(cols))
        for slot in range(self.k):
            column = place[index[:, slot]]
            rows = np.flatnonzero(column >= 0)
            if len(rows):
                rest = np.delete(np.arange(self.k + 1), slot)
                out[rows, column[rows]] = self._mean(distance[np.ix_(rows, rest)],
                                                     index[np.ix_(rows, rest)])
        return self._shape(out)


# ------------------------------------------------------------------------------------------ forests
class _Forest(_Fitted):
    """The trees that did not draw a row are a forest grown without that row (forest theorem)."""

    def __init__(self, estimator, X, y, needs):
        from sklearn.base import clone, is_classifier

        super().__init__(clone(estimator).fit(X, _vector(y)), needs)
        members = self.fitted.estimators_
        self._omits = np.ones((len(members), len(X)))
        for tree, sample in enumerate(self.fitted.estimators_samples_):
            self._omits[tree, sample] = 0.0
        self._count = self._omits.sum(axis=0)
        if self._count.min() < MIN_TREES:
            raise NoFormula("too few trees")
        self.classes = self.fitted.classes_ if is_classifier(estimator) else None
        self._features = getattr(self.fitted, "estimators_features_", None)
        self._cache = None, None

    def _members(self, Z):
        """Predictions of every tree, shape ``(trees, rows)`` or ``(trees, rows, classes)``."""
        if self._cache[0] is Z:
            return self._cache[1]
        members, out = self.fitted.estimators_, []
        for tree, member in enumerate(members):
            part = Z if self._features is None else Z[:, self._features[tree]]
            if self.classes is None:
                out.append(np.asarray(member.predict(part), dtype=float))
                continue
            share = np.zeros((len(Z), len(self.classes)))
            if hasattr(member, "predict_proba"):
                share[:, np.asarray(member.classes_, dtype=int)] = member.predict_proba(part)
            else:
                share[np.arange(len(Z)), np.asarray(member.predict(part), dtype=int)] = 1.0
            out.append(share)
        self._cache = Z, np.stack(out)
        return self._cache[1]

    def _raw(self, Z):
        return self._members(Z).mean(axis=0)

    def _raw_deleted(self, Z, cols):
        total = np.tensordot(self._omits[:, cols], self._members(Z), (0, 0))
        out = np.moveaxis(total, 0, 1)
        return out / self._count[cols].reshape((1, -1) + (1,) * (out.ndim - 2))


# ----------------------------------------------------------------------------------------- dispatch
def most_rows(model) -> int:
    """Rows up to which the table of all deletions is worth its time.

    The time grows with the square of the rows. For linear learners two extra fits are as precise
    from about 2,000 rows on, and much faster. Forests change erratically when rows are left out, so
    that two extra fits seldom shorten the longest interval, and the table is worth a longer wait.
    """
    from sklearn.kernel_ridge import KernelRidge
    from sklearn.linear_model import LinearRegression, Ridge, RidgeClassifier

    from .models.ensembles import is_bootstrap_ensemble

    if type(model) in (Ridge, LinearRegression, RidgeClassifier, KernelRidge):
        return 2000
    return 10_000 if is_bootstrap_ensemble(model) else 5000


def find_formula(model, needs: str):
    """``fit(X, y) -> _Fitted`` for an estimator with a deletion formula, else ``None``.

    The answer is for the kind of estimator. Its options are checked when it is fitted, where
    :class:`NoFormula` may still be raised.
    """
    if isinstance(model, Model):
        raise TypeError("models of this package have their own path")
    if needs == "model" or not hasattr(model, "fit") or not hasattr(model, "get_params"):
        return None
    from sklearn.kernel_ridge import KernelRidge
    from sklearn.linear_model import LinearRegression, Ridge, RidgeClassifier
    from sklearn.neighbors import KNeighborsClassifier, KNeighborsRegressor

    from .models.ensembles import is_bootstrap_ensemble

    kind = type(model)
    if kind in (Ridge, LinearRegression) or (kind is RidgeClassifier and needs != "proba"):
        return lambda X, y: _linear_model(model, X, y, needs)
    if kind is KernelRidge:
        return lambda X, y: _kernel_model(model, X, y, needs)
    if kind in (KNeighborsClassifier, KNeighborsRegressor):
        return lambda X, y: _Neighbors(model, X, y, needs)
    if is_bootstrap_ensemble(model):
        return lambda X, y: _Forest(model, X, y, needs)
    return None
