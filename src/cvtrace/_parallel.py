"""One helper for the places where models are trained in several processes."""

from __future__ import annotations

from collections.abc import Callable, Iterable


def run_all(function: Callable, jobs: Iterable[tuple], n_jobs: int | None = None) -> list:
    """``[function(*job) for job in jobs]``, with joblib if ``n_jobs`` asks for more than one."""
    if n_jobs in (None, 1):
        return [function(*job) for job in jobs]
    from joblib import Parallel, delayed

    return Parallel(n_jobs=n_jobs)(delayed(function)(*job) for job in jobs)
