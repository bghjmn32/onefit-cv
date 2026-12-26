"""Does one more feature help?  Two nested models scored on the same folds.

The added feature is pure noise.  Both models change together from fold to fold, so the usual
paired error bar is too short and the useless feature is often declared harmful or helpful.
"""

import numpy as np

import cvtrace as cv

n, d, K, repeats = 100, 20, 10, 60


def first(p):
    """Nearly unpenalised least squares on the first ``p`` columns."""
    return cv.KernelRidge(lambda a, b: a[:, :p] @ b[:, :p].T, lam=1e-5)


def risk_difference(result, X, y, folds, beta):
    """Exact average risk of the K larger models minus that of the K smaller ones."""
    total = 0.0
    for test in folds:
        train = np.setdiff1d(np.arange(n), test)
        for p, sign in ((d + 1, 1), (d, -1)):
            w = np.zeros(d + 1)
            w[:p] = np.linalg.lstsq(X[train, :p], y[train], rcond=None)[0]
            total += sign * ((w - beta) ** 2).sum() / K
    return total


rng = np.random.default_rng(0)
folds = np.arange(n).reshape(K, -1)
beta = np.r_[rng.normal(size=d) / np.sqrt(d), 0.0]  # the last feature does nothing
misses, claims, width = np.zeros(2), np.zeros(2), np.zeros(2)
for _ in range(repeats):
    X = rng.normal(size=(n, d + 1))
    y = X @ beta + rng.normal(size=n)
    test = cv.paired_cv_test(first(d + 1), first(d), X, y, K=K)
    truth = risk_difference(test, X, y, folds, beta)
    usual = 1.96 * np.sqrt(test.trace.D / n)
    bounds = ((test.difference - usual, test.difference + usual), test.interval)
    for i, (low, high) in enumerate(bounds):
        misses[i] += not low <= truth <= high
        claims[i] += not low <= 0 <= high
        width[i] += (high - low) / repeats

print(f"{repeats} data sets, n={n}, {d} features plus a useless one, K={K}; no extra fits")
print(f"{'95% interval':14s} {'coverage':>9s} {'claims a difference':>20s} {'width':>8s}")
for i, name in enumerate(("usual paired", "paired_cv_test")):
    print(f"{name:14s} {1 - misses[i] / repeats:9.1%} {claims[i] / repeats:20.1%} {width[i]:8.4f}")
