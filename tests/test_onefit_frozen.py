"""The rule of ``onefit_bar`` is fixed: the same data and seeds give the numbers recorded here.

The learners are a few products and a solve, so another processor changes the last digits only.  To
compare two versions bit by bit on one machine, name the ``src`` directory of the other one:

    CVTRACE_OTHER_SRC=/path/to/other/src python -m pytest tests/test_onefit_frozen.py
"""

import os
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

from cvtrace import planned_fold
from cvtrace.onefit import onefit_bar

#: rows, folds, seed, options -> estimate, D, K G, half the length
RECORDED = {
    ("ridge", 400, 5, 0): (-0.00010270778230627525, 0.07199179116577514,
                          0.006446396637021186, 0.02870698888081313),
    ("ridge", 203, 3, 1): (0.021469204955227222, 0.8130779729130135,
                          0.11954777100810247, 0.1396399009397747),
    ("soft", 1000, 10, 2): (-0.0017688175270330734, 0.002785988344037637,
                           0.004865006961754091, 0.005670388679146231),
    ("soft", 442, 5, 3): (-0.004132802180754662, 0.018963986860034466,
                         0.021724525895828486, 0.018848015967622013),
}
OPTIONS = {3: {"shuffle_train_rows": False, "critical": 1.96}}


def learner(kind, penalty):
    """Ridge regression, or least squares with every coefficient moved towards zero."""
    def fit(X, y):
        ridge = penalty if kind == "ridge" else 0.0
        beta = np.linalg.solve(X.T @ X + ridge * np.eye(X.shape[1]), X.T @ y)
        if kind == "soft":
            beta = np.sign(beta) * np.maximum(np.abs(beta) - penalty / len(y), 0)
        return lambda new: new @ beta
    return fit


def result(kind, rows, K, seed):
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(rows, 6))
    y = X @ np.array([3.0, 1, -5, 0, 0, 0]) + 10 * rng.normal(size=rows)
    bar = onefit_bar(learner(kind, 30.0), learner(kind, 31.0), X, y, cv=K, random_state=seed,
                     scoring="neg_mean_squared_error", **OPTIONS.get(seed, {}))
    return tuple(bar[name] for name in ("estimate", "within", "reading", "half"))


@pytest.mark.parametrize("case", RECORDED)
def test_the_recorded_numbers(case):
    assert result(*case) == pytest.approx(RECORDED[case], rel=1e-8)


def test_the_recorded_rows_of_the_new_fold():
    rows = planned_fold(np.arange(30) % 3, seed=1)
    assert rows.tolist() == [3, 6, 9, 10, 11, 14, 17, 21, 22, 25]


@pytest.mark.skipif("CVTRACE_OTHER_SRC" not in os.environ, reason="needs CVTRACE_OTHER_SRC")
def test_bit_for_bit_like_the_other_version():
    here = Path(__file__).resolve().parents[1] / "src"
    found = [subprocess.run([sys.executable, __file__], env={**os.environ, "PYTHONPATH": str(src)},
                            capture_output=True, text=True, check=True).stdout
             for src in (here, os.environ["CVTRACE_OTHER_SRC"])]
    assert len(found[0].splitlines()) == 80 and found[0] == found[1]


if __name__ == "__main__":
    for kind in ("ridge", "soft"):
        for rows, K in ((400, 5), (1000, 10), (203, 3), (90, 2)):
            for seed in range(10):
                print(kind, rows, K, seed, *(x.hex() for x in result(kind, rows, K, seed)))
