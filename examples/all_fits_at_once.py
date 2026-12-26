# %% [markdown]
# # All fits at the same time
#
# Two extra fits measure the error bar, but the second one is chosen after the first. If you train
# on a cluster and do not want to wait, train one more model that holds out a new fold: six jobs for
# five folds, in any order. The interval then errs on the long side.
#
# Real data, 442 patients, a few seconds, no download.

# %%
import numpy as np
from sklearn.base import clone
from sklearn.datasets import load_diabetes
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.svm import SVR

from cvtrace import cross_val_ci, planned_fold, swap_bar

X, y = load_diabetes(return_X_y=True)
model = make_pipeline(StandardScaler(), SVR(C=30))

# %% [markdown]
# For a scikit-learn model this is one argument. With `n_jobs=6` all six models are trained at once.

# %%
print(cross_val_ci(model, X, y, scoring="mean_absolute_error", extra_fits=1, n_jobs=2))

# %% [markdown]
# For jobs of your own, write down first which rows each job holds out. The new fold takes about
# equally many rows from each of the five. Folds need one size, so two rows are set aside.

# %%
rows = np.random.default_rng(0).permutation(len(y))[:440]
X, y = X[rows], y[rows]
fold = np.arange(440) % 5
held_out = [np.flatnonzero(fold == k) for k in range(5)] + [planned_fold(fold)]
print("rows held out per job:", [len(test) for test in held_out])
print("rows of each fold in job 6:", np.bincount(fold[held_out[5]]).tolist())


# %%
def job(test):
    """Train on all rows except ``test`` and return the absolute error of these."""
    train = np.setdiff1d(np.arange(440), test)
    return abs(y[test] - clone(model).fit(X[train], y[train]).predict(X[test]))


found = [job(test) for test in held_out]  # on six machines, in any order

# %% [markdown]
# Two lines per row of the data: its loss in the five folds, and in the new fold if it was in there.

# %%
losses, folds = np.zeros((2, 440)), np.full((2, 440), -1)  # -1: not held out
for k in range(5):
    losses[0, held_out[k]], folds[0, held_out[k]] = found[k], k
losses[1, held_out[5]], folds[1, held_out[5]] = found[5], 0

bar = swap_bar(losses, folds)
print(f"mean absolute error {bar['estimate']:.1f}, "
      f"95% interval [{bar['low']:.1f}, {bar['high']:.1f}]")
print(f"{bar['half'] / bar['conventional_half']:.2f} times as long as the usual error bar")
