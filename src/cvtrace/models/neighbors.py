"""k-nearest-neighbour prediction with exact deletion.

Deleting a training point matters only where it is among the ``k`` nearest neighbours; there the
``(k+1)``-th neighbour takes its place.  Equal distances are ranked by the position of the point in
the training set, so predictions and deletions are deterministic.
"""

from __future__ import annotations

import numpy as np
from scipy.spatial import cKDTree

from .._checks import check_count, check_finite, check_labels, check_response, check_samples
from ..core import _Dyadic, _dyadic, _integer_array
from .base import FoldFit, Model, content_key

__all__ = ["NearestNeighbors"]

_TIE = 1e-9  # relative gap of squared distances below which the exact ranking is redone


def _extreme(features):
    magnitude = abs(features)
    return ((magnitude > 1e150) | ((magnitude != 0) & (magnitude < 1e-150))).any(axis=1)


class _NeighborFit(FoldFit):
    def __init__(self, X, y, k, loss):
        self.X, y = check_finite("training features", X).copy(), np.asarray(y)
        if len(y) < k:
            raise ValueError("need at least k training points")
        self.k, self.loss = k, loss
        if loss == "zero_one":  # any two or more labels
            self.classes, codes = np.unique(check_labels(y), return_inverse=True)
            self.targets = np.eye(len(self.classes))[codes]
        else:
            self.targets = check_finite("targets", y).reshape(len(y), -1).copy()
        self._extreme = _extreme(self.X).any()
        if not self._extreme:
            self._sq = np.einsum("ij,ij->i", self.X, self.X)
            self._tree = cKDTree(self.X) if self.X.shape[1] <= 3 else None
        self._cache = (None, None)

    def _neighbors(self, X):
        """Indices of the ``k+1`` nearest points (``k`` if there are no more), ties by index."""
        Z = check_finite("query features", X)
        key = content_key(Z)
        if key is not None and self._cache[0] == key:
            return self._cache[1]
        L = len(self.X)
        keep, probe = min(self.k + 1, L), min(self.k + 2, L)
        ambiguous = _extreme(Z) | self._extreme
        index = np.empty((len(Z), keep), dtype=np.intp)
        fast = np.flatnonzero(~ambiguous)
        if len(fast):
            queries = Z[fast]
            with np.errstate(over="ignore", invalid="ignore", under="ignore"):
                if self._tree is not None:
                    d, candidates = self._tree.query(queries, k=np.arange(1, probe + 1))
                    dist, scale = d**2, 0.
                else:
                    squared = np.einsum("ij,ij->i", queries, queries)[:, None]
                    full = squared + self._sq - 2 * queries @ self.X.T
                    ambiguous[fast] |= ~np.isfinite(full).all(axis=1)
                    candidates = np.argpartition(full, probe - 1, axis=1)[:, :probe]
                    dist = np.take_along_axis(full, candidates, axis=1)
                    order = dist.argsort(axis=1, kind="stable")
                    candidates = np.take_along_axis(candidates, order, axis=1)
                    dist = np.take_along_axis(dist, order, axis=1)
                    scale = squared + self._sq.max()
                tolerance = max(_TIE, 16 * Z.shape[1] * np.finfo(float).eps)
                close = np.diff(dist, axis=1) <= tolerance * np.maximum(abs(dist[:, 1:]), scale)
                ambiguous[fast] |= (~np.isfinite(dist) | (dist < 2.**-918)).any(axis=1)
                ambiguous[fast] |= close.any(axis=1)
            index[fast] = candidates[:, :keep]
        if ambiguous.any():
            train = _dyadic(self.X)
            for i in np.flatnonzero(ambiguous):
                diff = train - _dyadic(Z[i])
                squared = (diff * diff).sum(axis=1)
                index[i] = squared.argsort(kind="stable")[:keep]
        self._cache = (key, index)
        return index

    def _pointwise(self, total, y):
        """Classification loss from the counts of neighbouring labels."""
        # majority vote; a tied vote goes to the smallest label, an unseen label is an error
        return (self.classes[total.argmax(axis=-1)] != y).astype(float)

    def _labels(self, y):
        return check_labels(y) if self.loss == "zero_one" else np.asarray(y, dtype=float)

    def losses(self, X, y):
        near = self._neighbors(X)[:, : self.k]
        if self.loss == "squared":
            votes, unit = _integer_array(self.targets[near])
            means = np.asarray(votes.sum(axis=1) / (unit * self.k), dtype=float)
            targets = self._labels(y).reshape(means.shape)
            return ((means - targets)**2).sum(axis=1)
        return self._pointwise(self.targets[near].sum(axis=1), self._labels(y))

    def delta(self, X, y, cols):
        return self._delta_block(X, y, cols).rounded()

    def _delta_block(self, X, y, cols):
        """Deleting one of the ``k`` neighbours moves the next one, ``spare``, into its place.

        Deleting any other training row changes nothing.
        """
        if len(self.X) <= self.k:
            raise ValueError("deletion needs more than k training points")
        y = self._labels(y)
        index = self._neighbors(X)
        near, spare = index[:, : self.k], index[:, self.k]
        if self.loss == "squared":
            values, unit = _integer_array(self.targets[index])
            votes = values[:, :-1]
            total = votes.sum(axis=1)
            after = total[:, None] - votes + values[:, -1:]
            before = np.asarray(total / (unit * self.k), dtype=float)
            deleted = np.asarray(after / (unit * self.k), dtype=float)
            y = y.reshape(before.shape)
            full = ((before - y)**2).sum(axis=1)
            loss = ((deleted - y[:, None])**2).sum(axis=2)
            change = _dyadic(full)[:, None] - _dyadic(loss)
        else:
            votes = self.targets[near]
            total = votes.sum(axis=1)
            after = total[:, None] - votes + self.targets[spare][:, None]
            change = _dyadic(
                self._pointwise(total, y)[:, None] - self._pointwise(after, y[:, None])
            )
        cols, inverse = np.unique(cols, return_inverse=True)
        position = np.full(len(self.X), -1)
        position[cols] = np.arange(len(cols))
        out = np.zeros((len(index), len(cols)), dtype=object)
        rows, slots = np.nonzero(position[near] >= 0)
        out[rows, position[near[rows, slots]]] = change[rows, slots]
        return _Dyadic(out[:, inverse])


class NearestNeighbors(Model):
    """k nearest neighbours in Euclidean distance.

    ``loss="squared"`` averages the neighbours' responses.  ``loss="zero_one"`` takes a majority
    vote over arbitrary labels, two or more classes, with ties going to the smallest label.
    """

    deletion_kind = "exact"

    def __init__(self, k: int = 1, loss: str = "squared"):
        k = check_count("k", k)
        if loss not in ("squared", "zero_one"):
            raise ValueError("loss must be 'squared' or 'zero_one'")
        self.k, self.loss = k, loss

    def _validate_response(self, y):
        check_response(y, scalar=self.loss == "zero_one")

    def fit(self, X, y, nominal_size=None):
        check_samples(X, y, scalar=self.loss == "zero_one")
        if nominal_size is not None:
            check_count("nominal_size", nominal_size)
        return _NeighborFit(X, check_response(y), self.k, self.loss)
