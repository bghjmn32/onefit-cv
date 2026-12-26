"""The files with the stored runs: a list of settings, and one row of numbers for every run.

A file ``.npz`` holds one array for each word that describes a setting (``part``, ``data``,
``learner``, ``detail``, ``folds`` and ``rows``), the array ``setting`` with the number of the
setting of every run, and one array for each number that was stored for a run.
"""

from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path

import numpy as np

WORDS = ("part", "data", "learner", "detail", "folds", "rows")
Setting = tuple[dict, dict[str, np.ndarray]]


def save(path: Path, settings: Iterable[Setting]) -> None:
    """Write settings, each a description and its runs.  Numbers that some lack become NaN."""
    settings = list(settings)
    sizes = [len(runs["estimate"]) for _, runs in settings]
    names = dict.fromkeys(name for _, runs in settings for name in runs)
    columns = {word: np.array([setting[word] for setting, _ in settings]) for word in WORDS}
    columns["setting"] = np.repeat(np.arange(len(settings)), sizes).astype(np.int16)
    for name in names:
        columns[name] = np.concatenate([
            np.asarray(runs.get(name, np.full(size, np.nan)), dtype=float)
            for (_, runs), size in zip(settings, sizes, strict=True)])
    with open(path, "wb") as file:
        np.savez_compressed(file, **columns)


def load(path: Path) -> list[Setting]:
    """The settings of a file, in the order in which they were written."""
    with np.load(path) as stored:
        columns = {name: stored[name] for name in stored.files}
    words = {word: columns.pop(word).tolist() for word in WORDS}
    ends = np.searchsorted(columns.pop("setting"), np.arange(len(words["part"]) + 1))
    return [({word: words[word][i] for word in WORDS},
             {name: values[ends[i]:ends[i + 1]] for name, values in columns.items()})
            for i in range(len(words["part"]))]
