"""Command line, parallel replicates and tables shared by the scripts of this directory."""

from __future__ import annotations

import os

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_name, "1")  # one thread per process; use --jobs for more processes

import argparse  # noqa: E402
import multiprocessing  # noqa: E402
import time  # noqa: E402
from collections.abc import Callable, Sequence  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402

Z = 1.959963984540054


def arguments(description: str, argv=None, configure: Callable | None = None):
    """``--smoke`` (default) or ``--full``, ``--jobs``, ``--seed``, ``--replicates``, ``--out``."""
    parser = argparse.ArgumentParser(
        description=description, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    size = parser.add_mutually_exclusive_group()
    size.add_argument("--smoke", action="store_true",
                      help="a few cells and replicates, below 30 seconds (default)")
    size.add_argument("--full", action="store_true", help="every cell of the experiment")
    parser.add_argument("--replicates", type=int, help="data sets per cell")
    parser.add_argument("--jobs", type=int, default=1, help="worker processes")
    parser.add_argument("--seed", type=int, default=2027)
    parser.add_argument("--out", type=Path, default=Path("results"))
    if configure:
        configure(parser)
    args = parser.parse_args(argv)
    if args.jobs < 1 or (args.replicates is not None and args.replicates < 2):
        parser.error("--jobs must be at least 1 and --replicates at least 2")
    args.smoke = not args.full
    return args


def _one(task):
    function, setting, seed, start, stop = task
    return [function(setting, np.random.default_rng([seed, r])) for r in range(start, stop)]


def replicate(function: Callable, setting, seed: int, count: int, jobs: int = 1) -> np.ndarray:
    """``function(setting, generator)`` for ``count`` data sets, stacked along the first axis.

    Replicate ``r`` uses the generator ``default_rng([seed, r])``, so the result does not depend
    on ``jobs``, and a longer run starts with the replicates of a shorter one.
    """
    step = max(1, min(50, count // jobs))
    tasks = [(function, setting, seed, r, min(r + step, count)) for r in range(0, count, step)]
    if jobs == 1:
        parts = map(_one, tasks)
    else:
        with multiprocessing.get_context("spawn").Pool(jobs) as pool:
            parts = pool.map(_one, tasks, chunksize=1)
    return np.array([row for part in parts for row in part], dtype=float)


def coverage(estimate, target, half_width) -> tuple[float, float]:
    """Share of intervals that contain the target, and its Monte Carlo standard error."""
    inside = np.abs(np.asarray(estimate) - np.asarray(target)) <= np.asarray(half_width)
    p = inside.mean()
    return float(p), float(np.sqrt(p * (1 - p) / len(inside)))


def show(rows: Sequence[dict], columns: dict[str, str]) -> None:
    """Print ``rows``; ``columns`` maps a key to a format such as ``"8.3f"`` or ``"<12s"``."""
    widths = {k: max(len(k), int("".join(c for c in f.split(".")[0] if c.isdigit()) or 0))
              for k, f in columns.items()}
    print("  ".join(f"{k:{'<' if f.endswith('s') else '>'}{widths[k]}s}"
                    for k, f in columns.items()))
    for row in rows:
        cells = []
        for key, form in columns.items():
            value = row.get(key)
            text = "-" if value is None or value != value else format(value, form.lstrip("<"))
            cells.append(f"{text:{'<' if form.endswith('s') else '>'}{widths[key]}s}")
        print("  ".join(cells))


def finish(path: Path, rows: list[dict], start: float) -> None:
    """Write the rows and say where they are."""
    from reproduce.simulation import write_csv

    write_csv(path, rows)
    print(f"wrote {path} ({len(rows)} rows, {time.time() - start:.0f} s)")
