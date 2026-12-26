"""Leave rows out of a training set while every other row stays in its batch.

``cross_val_ci`` compares two fits that differ in a few training rows.  The comparison only means
something if nothing else differs.  ``DataLoader(Subset(data, train_idx), shuffle=True)`` breaks
this: with one row less the shuffle is another one, and every batch gets new rows.  The two tools
here keep the batches of the complete training set and leave holes where rows were taken out.
"""

from __future__ import annotations

from collections.abc import Callable
from contextlib import contextmanager
from contextvars import ContextVar

import numpy as np
import torch
from torch.utils.data import Dataset, Sampler

from .._checks import check_bool, check_count


class TrainRows(np.ndarray):
    """The row numbers that ``train_fn`` gets: an integer array that remembers what was left out.

    ``full`` holds all training rows of the fold in increasing order, and ``kept`` marks those that
    are still there.  Both are ``None`` for arrays derived from this one, such as a slice.
    """

    @classmethod
    def of(cls, full: np.ndarray, kept: np.ndarray) -> TrainRows:
        """The rows of ``full`` that the mask ``kept`` selects."""
        rows = full[kept].view(cls)
        rows.full, rows.kept = full, kept
        return rows

    def __array_finalize__(self, parent):
        self.full = self.kept = None


class _Call:
    """One call of ``train_fn``: its rows, and how it used the tools below."""

    def __init__(self, rows: TrainRows):
        self.rows, self.asked, self.even = rows, False, False


_CALL: ContextVar[_Call | None] = ContextVar("cvtrace_call", default=None)


@contextmanager
def _calling(rows: TrainRows):
    call = _Call(rows)
    token = _CALL.set(call)
    try:
        yield call
    finally:
        _CALL.reset(token)


def _complete(train_idx) -> tuple[np.ndarray, np.ndarray]:
    """All training rows of the fold, and which of them are kept."""
    call = _CALL.get()
    if call is not None:
        call.asked = True
    if getattr(train_idx, "full", None) is not None:
        return train_idx.full, train_idx.kept
    rows = train_idx.cpu().numpy() if isinstance(train_idx, torch.Tensor) else np.asarray(train_idx)
    if rows.ndim != 1 or len(rows) == 0 or not np.issubdtype(rows.dtype, np.integer):
        raise ValueError("train_idx must be a nonempty vector of row numbers")
    if call is None:  # used outside of cross_val_ci: no row was left out
        return rows, np.ones(len(rows), dtype=bool)
    if np.array_equal(rows, call.rows):  # a copy, for instance a tensor or a list
        return call.rows.full, call.rows.kept
    raise ValueError(
        "pass train_idx as train_fn received it. To set rows aside for validation, split the data "
        "set and not the row numbers: random_split(DropRows(dataset, train_idx), [0.8, 0.2], "
        "generator=...). A split of train_idx changes completely when one row is left out"
    )


class _Places:
    """The places of a training set, some of them empty."""

    def __init__(self, train_idx, even):
        self.rows, self.kept = _complete(train_idx)
        if (call := _CALL.get()) is not None:
            call.even |= even
        there = np.flatnonzero(self.kept)
        if len(there) == 0:
            raise ValueError("no training row is left")
        # Every place points to the next one with a row, and to itself if it has one.
        after = np.searchsorted(there, np.arange(len(self.rows)))
        self.next = there[after % len(there)]

    def filled(self, places) -> np.ndarray:
        """The places with a row.  If there is none, the next row that is left serves instead."""
        places = np.asarray(places, dtype=np.intp)
        filled = places[self.kept[places]]
        return filled if len(filled) else self.next[places[:1]]


class DropRows(Dataset):
    """``Subset(dataset, train_idx)`` whose batches stay in place when rows are left out.

    Its length is that of the complete training set of the fold.  Shuffling, the number of steps
    and learning-rate schedules therefore do not depend on the rows left out.  A ``DataLoader`` gets
    each batch without them, so the batch is shorter and nothing else moves.  They are never read,
    and they cannot reach the loss or the statistics of batch normalisation.

    Wrap it as you would wrap a ``Subset``, for instance with ``random_split`` for early stopping.

    Parameters
    ----------
    dataset
        The complete data set, row ``i`` at index ``i``.
    train_idx
        What ``train_fn`` received.
    weights
        ``True`` returns pairs ``(item, weight)``, and every batch keeps its size.  A row left out
        has weight 0 and shows a copy of another training row.  Train on ``(weight * loss).mean()``
        with one loss per row.
    blank
        Another way to keep the size: ``blank(item)`` turns the copy into an item that the loss
        ignores, for instance ``lambda item: {**item, "labels": -100}`` for the cross-entropy.

    Batches of one size matter for dropout and random augmentation.  They draw the same random
    numbers in both fits, so that nothing but the rows left out differs, and compiled models may
    need them as well.  With batch normalisation the default is better, because copies enter the
    statistics of the batch.

    If a batch loses all its rows, or if the items are read one by one, a row left out is replaced
    by the next training row that is still there.

    Examples
    --------
    >>> import torch
    >>> from torch.utils.data import TensorDataset
    >>> from cvtrace.torch import DropRows
    >>> rows = DropRows(TensorDataset(torch.arange(6)), [0, 1, 3, 4])
    >>> len(rows), rows[2]  # called outside of cross_val_ci: nothing is left out
    (4, (tensor(3),))
    """

    def __init__(self, dataset, train_idx, weights: bool = False, blank: Callable | None = None):
        self.dataset, self.weights = dataset, check_bool("weights", weights)
        self.blank = blank
        if blank is not None and (weights or not callable(blank)):
            raise ValueError("blank must be a function of one item, and it excludes weights=True")
        self._places = _Places(train_idx, even=weights or blank is not None)
        self._weight = torch.as_tensor(self._places.kept, dtype=torch.float32)

    def __len__(self) -> int:
        return len(self._places.rows)

    def __getitem__(self, place):
        item = self.dataset[int(self._places.rows[self._places.next[place]])]
        if self.weights:
            return item, self._weight[place]
        return item if self.blank is None or self._places.kept[place] else self.blank(item)

    def __getitems__(self, places):
        # The mean over a batch of blanks does not exist, so such a batch gets a row of its own.
        if self.weights or (self.blank is not None and self._places.kept[places].any()):
            return [self[place] for place in places]
        rows = self._places.rows[self._places.filled(places)].tolist()
        fetch = getattr(self.dataset, "__getitems__", None)
        return fetch(rows) if callable(fetch) else [self.dataset[row] for row in rows]


class _Batches(Sampler):
    def __init__(self, train_idx, batch_size, seed, shuffle, drop_last, weights):
        self.weights = check_bool("weights", weights)
        self._places = _Places(train_idx, even=weights)
        self.batch_size = check_count("batch_size", batch_size)
        self.shuffle = check_bool("shuffle", shuffle)
        self.drop_last = check_bool("drop_last", drop_last)
        self._generator = torch.Generator().manual_seed(check_count("seed", seed, 0))

    def __len__(self):
        size = len(self._places.rows)
        return size // self.batch_size if self.drop_last else -(-size // self.batch_size)

    def __iter__(self):
        size = len(self._places.rows)
        order = np.arange(size)
        if self.shuffle:
            order = torch.randperm(size, generator=self._generator).numpy()
        for step in range(len(self)):
            places = order[step * self.batch_size : (step + 1) * self.batch_size]
            if self.weights:
                kept = torch.as_tensor(self._places.kept[places], dtype=torch.float32)
                yield self._places.rows[self._places.next[places]].tolist(), kept
            else:
                yield self._places.rows[self._places.filled(places)].tolist()


def masked_sampler(
    train_idx, batch_size: int, seed: int = 0, shuffle: bool = True, drop_last: bool = False,
    weights: bool = False,
) -> Sampler:
    """Batches of row numbers that keep their place when rows are left out.

    Every pass over the result is one epoch, in a new order drawn from ``seed``.  Index tensors with
    the batches, or pass the result to ``DataLoader(dataset, batch_sampler=...)``::

        batches = masked_sampler(train_idx, batch_size=32, seed=seed)
        for epoch in range(10):
            for rows in batches:
                loss = cross_entropy(model(X[rows]), y[rows])

    A batch without its removed rows is shorter.  If none is left, the next training row that is
    still there serves instead.  ``weights=True`` yields pairs ``(rows, weight)`` of constant size,
    as :class:`DropRows` does: train on ``(weight * loss).mean()``, best for models with dropout.

    Examples
    --------
    >>> from cvtrace.torch import masked_sampler
    >>> [len(rows) for rows in masked_sampler(range(10), batch_size=4)]
    [4, 4, 2]
    """
    return _Batches(train_idx, batch_size, seed, shuffle, drop_last, weights)
