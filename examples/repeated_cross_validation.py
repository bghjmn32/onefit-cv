# %% [markdown]
# # You repeated the cross-validation: the error bar is already in your results
#
# Ten rounds of five folds give fifty models. Two rows that share a fold in one round do not train
# each other's models there. In another round they are in different folds, and then they do. What
# this changes in their losses is what the usual error bar leaves out. No model has to be trained
# again.
#
# Real data, 442 patients, a few seconds, no download.

# %%
import numpy as np
from sklearn.datasets import load_diabetes
from sklearn.model_selection import RepeatedKFold, ShuffleSplit
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.svm import SVR

from cvtrace import cross_val_ci, swap_bar

X, y = load_diabetes(return_X_y=True)
model = make_pipeline(StandardScaler(), SVR(C=30))
splits = RepeatedKFold(n_splits=5, n_repeats=10, random_state=0)

# %% [markdown]
# For a scikit-learn model, pass the splitter.

# %%
print(cross_val_ci(model, X, y, cv=splits, scoring="mean_absolute_error"))

# %% [markdown]
# If the run is over, two tables are enough: the loss of every row in every round, and its fold.
# Here they are filled by hand. Yours may come from a file.

# %%
losses, folds = np.zeros((10, len(y))), np.zeros((10, len(y)), dtype=int)
for i, (train, test) in enumerate(splits.split(X)):
    predicted = model.fit(X[train], y[train]).predict(X[test])
    losses[i // 5, test], folds[i // 5, test] = abs(y[test] - predicted), i % 5

bar = swap_bar(losses, folds)
print(f"mean absolute error {bar['estimate']:.1f}, "
      f"95% interval [{bar['low']:.1f}, {bar['high']:.1f}]")
print(f"{bar['half'] / bar['conventional_half']:.2f} times as long as the usual error bar")
print(bar["why"])

# %% [markdown]
# Random splits instead of folds? Then a line of the tables stands for one model, and the second
# table says which rows it was trained on.

# %%
split_losses, trained = np.full((25, len(y)), np.nan), np.zeros((25, len(y)), dtype=bool)
for t, (train, test) in enumerate(ShuffleSplit(25, test_size=0.2, random_state=0).split(X)):
    trained[t, train] = True
    split_losses[t, test] = abs(y[test] - model.fit(X[train], y[train]).predict(X[test]))

split = swap_bar(split_losses, trained)
print(f"mean absolute error {split['estimate']:.1f}, "
      f"95% interval [{split['low']:.1f}, {split['high']:.1f}]")
print(split["why"])

# %% [markdown]
# A common mistake is to report the spread of the ten averages. It shows how much the choice of the
# folds matters, not how far the score is from the truth. All ten rounds use the same 442 patients.

# %%
print(f"spread of the ten averages  +/- {1.96 * losses.mean(axis=1).std(ddof=1):.1f}")
print(f"error bar for new patients  +/- {bar['half']:.1f}")
