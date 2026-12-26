"""``selfcheck``: a small simulation that shows both error bars at work on this machine."""

from __future__ import annotations

import sys
import time
from dataclasses import dataclass

import numpy as np

from ._checks import check_count, check_scalar

__all__ = ["SelfCheck", "selfcheck"]

ROWS, FEATURES, FOLDS, PENALTY = 200, 200, 5, 6.0


@dataclass(frozen=True, repr=False)
class SelfCheck:
    """Result of :func:`selfcheck`.

    Attributes
    ----------
    usual, corrected
        Share of the simulated runs in which the usual interval and that of this package contain the
        true score of the fold models.
    runs, seconds
        Number of simulated runs and time used.
    formula_error
        Largest relative difference between the covariance from the formula and from refits.
    versions
        Versions of Python and of the libraries.
    ok
        True if the formula agrees with refits and the corrected interval covers clearly more often
        than the usual one.
    """

    usual: float
    corrected: float
    runs: int
    seconds: float
    formula_error: float
    versions: dict
    ok: bool

    def to_dict(self) -> dict:
        """Plain numbers and strings, ready for JSON."""
        return {name: getattr(self, name) for name in self.__dataclass_fields__}

    def __repr__(self) -> str:
        return (f"SelfCheck(ok={self.ok}, usual={self.usual:.3f}, corrected={self.corrected:.3f}, "
                f"runs={self.runs})")

    def __str__(self) -> str:
        used = ", ".join(f"{name} {version}" for name, version in self.versions.items())
        noise = 2 * np.sqrt(0.05 * 0.95 / self.runs)
        return "\n".join([
            f"{'cvtrace works on this machine' if self.ok else 'SOMETHING IS WRONG'}  ({used})",
            f"  formula against {FOLDS * (FOLDS - 1) * 4} refits: relative difference "
            f"{self.formula_error:.0e}",
            f"  {self.runs} simulated cross-validation runs in {self.seconds:.0f} s: ridge "
            f"regression, {ROWS} rows, {FEATURES} features, pure noise, {FOLDS} folds",
            f"  usual 95% interval contains the true error in   {self.usual:.1%}",
            f"  cvtrace 95% interval contains the true error in {self.corrected:.1%}  "
            f"(simulation noise +/- {noise:.1%})",
        ])


def _formula_error() -> float:
    """Covariance between folds of a small ridge problem, from the formula and from refits."""
    from sklearn.linear_model import Ridge

    from .api import cv_trace
    from .models.base import BlackBox

    rng = np.random.default_rng(1)
    X, y = rng.normal(size=(20, 3)), rng.normal(size=20)
    from ._ci import cross_val_ci

    result = cross_val_ci(Ridge(), X, y, scoring="mean_squared_error")
    folds = np.argsort(result.folds, kind="stable").reshape(FOLDS, 4)
    refits = cv_trace(BlackBox(Ridge()), X, y, folds=folds, method="refit")
    return abs(result.ratio * refits.D / refits.C - 1)


def selfcheck(seconds: float = 20, runs: int = 2000, verbose: bool = True) -> SelfCheck:
    """Check the installation with a simulation of about 20 seconds.

    Ridge regression is cross-validated on data sets of pure noise, for which the true error of
    every fitted model is known in closed form. The result says how often each interval contains it.

    Parameters
    ----------
    seconds
        Time limit. The simulation stops early if it is reached.
    runs
        Largest number of data sets.
    verbose
        Print the result.

    Returns
    -------
    SelfCheck
        With ``ok``, ``usual``, ``corrected`` and ``runs``.

    Examples
    --------
    >>> from cvtrace import selfcheck
    >>> result = selfcheck(seconds=600, runs=100, verbose=False)
    >>> result.runs, result.usual < result.corrected
    (100, True)
    """
    import platform

    import scipy
    import sklearn
    from sklearn.linear_model import Ridge

    from . import __version__
    from ._ci import cross_val_ci

    seconds, runs = check_scalar("seconds", seconds), check_count("runs", runs)
    start = time.perf_counter()
    difference = _formula_error()
    rng, hits, done = np.random.default_rng(0), np.zeros(2), 0
    model = Ridge(alpha=PENALTY, fit_intercept=False)
    while done < runs and (done < 20 or time.perf_counter() - start < seconds):
        X, y = rng.normal(size=(ROWS, FEATURES)), rng.normal(size=ROWS)
        result = cross_val_ci(model, X, y, cv=FOLDS, scoring="mean_squared_error",
                              random_state=done)
        # the error of a linear prediction x'w of independent noise is 1 + |w|^2
        truth = np.mean([1 + np.sum(model.fit(X[train], y[train]).coef_ ** 2)
                         for train, _ in result.splits()])
        for i, (low, high) in enumerate((result.usual_interval, result.interval)):
            hits[i] += low <= truth <= high
        done += 1
    usual, corrected = (hits / done).tolist()
    ok = bool(difference < 1e-6 and corrected > 0.88 and corrected > usual + 0.02)
    versions = {"cvtrace": __version__, "Python": platform.python_version(),
                "numpy": np.__version__, "scipy": scipy.__version__,
                "scikit-learn": sklearn.__version__}
    out = SelfCheck(usual, corrected, done, time.perf_counter() - start, float(difference),
                    versions, ok)
    if verbose:
        print(out, file=sys.stdout)
    return out
