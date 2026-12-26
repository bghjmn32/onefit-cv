"""Inputs that are prepared from the training rows of a single model.

Every function takes the training rows first and returns the same transformation of all tables.
Nothing is learned from held-out rows or from the pool.
"""

from __future__ import annotations

import numpy as np


def scales(train):
    """Mean and inverse standard deviation; a column that is constant gets the value zero."""
    varies = np.ptp(train, axis=0) > 0
    inverse = np.divide(1.0, train.std(axis=0), out=np.zeros(train.shape[1]), where=varies)
    return train.mean(axis=0), inverse


def standardized(train, *tables):
    centre, inverse = scales(train)
    return [(t - centre) * inverse for t in tables]


def with_constant(*tables):
    return [np.c_[t, np.ones(len(t))] for t in tables]


def log_standardized(train, *tables):
    """Standardise, take ``log(1 + max(x, 0))``, and standardise again."""
    logged = [np.log1p(np.maximum(t, 0)) for t in standardized(train, train, *tables)]
    return standardized(logged[0], *logged[1:])


def step_size(train, largest: float = 1.0) -> float:
    """``min(largest, 4 / s)`` with ``s`` the largest eigenvalue of the second-moment matrix."""
    return min(largest, 4 * len(train) / float(np.linalg.eigvalsh(train.T @ train)[-1]))


def tf_idf(counts, train, tables, least: int = 10, clip: float = 4.0, width: int | None = None):
    """TF-IDF with the vocabulary, weights and scales of the training rows ``counts[train]``.

    A word needs ``least`` training documents.  The words found come first; the other columns,
    up to ``width``, are zero.
    """
    L = int(train.sum())
    documents = (counts[train] > 0).sum(axis=0)
    words = np.flatnonzero(documents >= least)
    weight = 1 + np.log((L + 1) / (documents[words] + 1))

    def rows(table):
        x = table[:, words] * weight
        norm = np.sqrt(np.einsum("ij,ij->i", x, x))
        return x / np.where(norm > 0, norm, 1)[:, None]

    out = []
    prepared = [rows(t) for t in (counts[train], *tables)]
    for x in standardized(*prepared) if len(words) else prepared[1:]:
        full = np.zeros((len(x), width or len(words)))
        full[:, : len(words)] = np.clip(x, -clip, clip)
        out.append(full)
    return out
