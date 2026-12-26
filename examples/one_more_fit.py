# %% [markdown]
# # Two learners, and one more fit of each
#
# You compare two learners by cross-validation. `onefit_bar` trains each of them on the `K` usual
# training sets and once more without a new fold, `K + 1` times in all, and puts an interval around
# the difference of their scores.
#
# Real data, 400 patients, a second, no download.

# %%
from math import sqrt

import numpy as np
from sklearn.datasets import load_diabetes
from sklearn.linear_model import Lasso, Ridge

from cvtrace import onefit_bar, planned_fold

X, y = load_diabetes(return_X_y=True)
X, y = X[:400], y[:400]  # 5**2 divides 400: the new fold can take 16 rows from every old one
a, b = Ridge(alpha=0.1), Lasso(alpha=0.1)

# %% [markdown]
# One call. The score is the negative squared error, and the estimate is the score of the first
# learner minus that of the second.

# %%
bar = onefit_bar(a, b, X, y, cv=5, random_state=0)
print(bar)
print({name: bar[name] for name in ("critical", "extra_fits", "balanced")})

# %% [markdown]
# The same by hand, for training code of your own. The folds and the new fold are fixed before any
# loss is known.

# %%
K, N = 5, len(y)
fold = np.empty(N, dtype=int)
fold[np.random.default_rng(0).permutation(N)] = np.arange(N) % K
new = np.isin(np.arange(N), planned_fold(fold, seed=0))


def difference(held_out):
    """Score of A minus that of B on the rows held out, after training on all the others."""
    loss = [(y[held_out] - model.fit(X[~held_out], y[~held_out]).predict(X[held_out])) ** 2
            for model in (a, b)]
    return loss[1] - loss[0]


d, again = np.zeros(N), np.zeros(N)
for k in range(K):  # the usual cross-validation
    d[fold == k] = difference(fold == k)
again[new] = difference(new)  # the one more fit

# %% [markdown]
# `D` is the variance within the folds. `G` compares, on the rows that an old and the new fold
# share, two models of which neither was trained on the row.

# %%
D = np.mean([d[fold == k].var(ddof=1) for k in range(K)])
G = np.mean([(d - again)[(fold == k) & new].var(ddof=1) / 2 for k in range(K)])
half = 2.05 * sqrt((D + K * G) / N)
print(f"{d.mean():+.1f}, nominal 95% interval [{d.mean() - half:+.1f}, {d.mean() + half:+.1f}]")
print("same as the call:", np.allclose([d.mean(), D, K * G, half], [
    bar[name] for name in ("estimate", "within", "reading", "half")], rtol=1e-6))
