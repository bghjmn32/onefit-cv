"""Ridge regression: the usual error bar, the one-number correction and the full trace.

One quantity computed from the K fitted models, their average squared prediction weight, says how
much of the variance the usual standard error misses.  No model is fitted again.
"""

import numpy as np

import cvtrace as cv

n, d, K, lam, repeats = 120, 80, 10, 0.01, 80
L = n - n // K


def one_number(X, folds):
    """u = v / (K - 1 + v), with v the average sum of squared prediction weights."""
    weights = []
    for test in folds:
        train = np.setdiff1d(np.arange(len(X)), test)
        A = X[train]
        H = np.linalg.solve(A.T @ A + lam * L * np.eye(X.shape[1]), X[test].T).T @ A.T
        weights.append((H**2).sum(axis=1))
    v = np.mean(weights)
    return v / (K - 1 + v)


rng = np.random.default_rng(0)
beta = 3 * rng.normal(size=d) / np.sqrt(d)
folds = np.arange(n).reshape(K, -1)
names = ("within-fold (usual)", "one number", "full trace")
error, width = [], {name: [] for name in names}
for _ in range(repeats):  # new data every time, to see which bar is right
    X = rng.normal(size=(n, d))
    y = X @ beta + rng.normal(size=n)
    r = cv.cv_trace(cv.Ridge(lam), X, y, K=K, keep_fits=True)
    risks = [1 + ((fit.coef.ravel() - beta) ** 2).sum() for fit in r.fits]  # exact risks
    error.append(r.estimate - np.mean(risks))
    u = one_number(X, folds)
    extra = 4 * (K - 1) * r.estimate**2 * u * (1 - u) ** 2
    for name, V in zip(names, (r.D, r.D + extra, r.variance()), strict=True):
        width[name].append(1.96 * np.sqrt(V / n))

error = np.array(error)
print(f"{repeats} data sets, n={n}, d={d}, K={K}; extra fits per data set: {r.n_extra_fits}")
print("standard error of each coverage: 3 to 5 points")
print(f"{'interval':22s} {'coverage':>9s} {'half-width':>11s}   (nominal 95%)")
for name in names:
    w = np.array(width[name])
    print(f"{name:22s} {np.mean(abs(error) <= w):9.1%} {w.mean():11.3f}")
print(f"{'needed (1.96 sd)':22s} {'':9s} {1.96 * np.sqrt(np.mean(error**2)):11.3f}")
