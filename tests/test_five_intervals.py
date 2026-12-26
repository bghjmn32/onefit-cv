"""``reproduce.five_intervals``: the formulas, and the default run against two earlier programs."""

import numpy as np
import pytest
from scipy.stats import norm
from sklearn.linear_model import Lasso, Ridge

from reproduce import five_intervals as study

METHODS = ("conventional", "two intervals", "10 x 10, corrected t", "nested", "one more fit")

#: Coverage in percent, its standard error and the relative length, in the order of ``METHODS``.
#: Two programs that were written apart: 100,002 data sets (nested 10,002), then 50,000 (20,000).
RECORDED = {
    "soft threshold": (
        ((84.85, 0.11, 0.736), (100, 0, 3482), (90.72, 0.09, 0.828), (96.14, 0.19, 1.098),
         (96.00, 0.06, 1.168)),
        ((85.2, 0.2, 0.74), (100, 0, 3501), (91.0, 0.1, 0.83), (96.0, 0.1, 1.10),
         (95.8, 0.1, 1.17))),
    "lasso": (
        ((84.83, 0.11, 0.733), (100, 0, 3405), (90.66, 0.09, 0.825), (96.20, 0.19, 1.103),
         (96.01, 0.06, 1.166)),
        ((84.7, 0.2, 0.73), (100, 0, 3398), (90.6, 0.1, 0.82), (96.2, 0.1, 1.10),
         (96.0, 0.1, 1.16))),
    "ridge": (
        ((94.46, 0.07, 0.978), (100, 0, 2241), (97.26, 0.05, 1.146), (96.82, 0.18, 1.130),
         (95.92, 0.06, 1.048)),
        ((94.4, 0.1, 0.98), (100, 0, 2239), (97.4, 0.1, 1.14), (97.4, 0.1, 1.13),
         (96.0, 0.1, 1.05))),
}


@pytest.mark.slow
@pytest.mark.parametrize("name", study.LEARNERS)
def test_the_default_run_agrees_with_two_earlier_programs(name):
    rows = study.compare(name, 2000, seed=2027)
    assert [row["interval"] for row in rows] == list(METHODS)
    for program in RECORDED[name]:
        for row, (share, error, length) in zip(rows, program, strict=True):
            assert abs(row["coverage"] - share) <= 4 * np.hypot(row["error"], error), row
            # The recorded lengths are rounded to 1% or less.
            assert abs(row["length"] / length - 1) <= 4 * row["length_error"] / row["length"] + 0.01


def slowly(name, rows, penalty):
    """The same learner from rows instead of from ``X'X`` and ``X'y``."""
    X, y = rows
    if name == "soft threshold":
        beta = np.linalg.lstsq(X, y, rcond=None)[0]
        return np.array([np.sign(b) * max(abs(b) - penalty / len(y), 0) for b in beta])
    model = (Ridge(penalty, fit_intercept=False) if name == "ridge" else
             Lasso(penalty / len(y), fit_intercept=False, tol=1e-14, max_iter=10**6))
    return model.fit(X, y).coef_


@pytest.mark.parametrize("name", study.LEARNERS)
def test_nested_follows_the_published_procedure(name):
    """The loops of ``nested_cv_helper`` and ``nested_cv`` in ``core.R``, one fit after another."""
    splits, rng = 5, np.random.default_rng(3)
    X, y = study.draw(rng)
    orders = [np.arange(1000), *(rng.permutation(1000) for _ in range(splits))]
    folds = [order.reshape(10, 100) for order in orders]

    def losses(train, test):
        root = np.sqrt(len(train))
        a, b = (slowly(name, (X[train], y[train]), root + more) for more in (0, 1))
        return (y[test] - X[test] @ a) ** 2 - (y[test] - X[test] @ b) ** 2

    gaps, errors = [], []
    for fold in folds[:splits]:
        inner = {}
        for i in range(9):
            for j in range(i + 1, 10):
                train = np.delete(fold, [i, j], axis=0).ravel()
                inner[i, j], inner[j, i] = losses(train, fold[i]), losses(train, fold[j])
        for i in range(10):  # inner[k, i]: tested on fold k, trained without the folds k and i
            outer = losses(np.delete(fold, i, axis=0).ravel(), fold[i])
            gap = np.concatenate([inner[k, i] for k in range(10) if k != i]).mean() - outer.mean()
            gaps.append(gap**2 - outer.var(ddof=1) / 100)
        errors += inner.values()
    errors = np.concatenate(errors)
    ratio = np.sqrt(max(0, np.mean(gaps))) / (errors.std(ddof=1) / np.sqrt(900))
    ordinary = np.mean([losses(np.delete(folds[-1], i, axis=0).ravel(), folds[-1][i])
                        for i in range(10)])
    centre = errors.mean() - (errors.mean() - ordinary) * (1 + 0.8**1.5)
    half = norm.ppf(0.975) * errors.std(ddof=1) / np.sqrt(1000) * np.clip(ratio, 1, np.sqrt(10))
    found = study.nested(name, np.random.default_rng(3), splits)
    assert (found[0], found[2]) == pytest.approx((centre, half), rel=1e-7)


def test_the_true_difference_is_that_on_new_rows():
    rng = np.random.default_rng(0)
    beta = study.BETA + rng.normal(size=(2, 10))
    X, y = (np.concatenate(part) for part in zip(*(study.draw(rng) for _ in range(400)),
                                                 strict=True))
    loss = (y - beta @ X.T) ** 2
    d = loss[0] - loss[1]
    assert abs(d.mean() - study.true_difference(beta)) < 4 * d.std() / np.sqrt(len(d))
