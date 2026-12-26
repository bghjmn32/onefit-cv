# %% [markdown]
# # Several rows per patient
#
# Rows of one patient are alike. If they are split between training and test folds, the score is too
# good, and an error bar that counts rows is too short. Pass `groups=` and both are repaired: every
# patient stays in one fold, and patients are the independent observations.
#
# Simulated data with a known answer, a few seconds.

# %%
import numpy as np
from sklearn.linear_model import LogisticRegression
from sklearn.neighbors import KNeighborsClassifier

from cvtrace import compare, cross_val_ci


def visits(patients, rng):
    """Four visits per patient. Features and diagnosis belong mostly to the patient."""
    patient = np.repeat(np.arange(patients), 4)
    person = rng.normal(size=(patients, 8))
    X = person[patient] + 0.3 * rng.normal(size=(len(patient), 8))
    ill = person[:, 0] + person[:, 1] + 1.5 * rng.normal(size=patients) > 0
    return X, ill[patient].astype(int), patient


X, y, patient = visits(80, np.random.default_rng(0))
model = KNeighborsClassifier(5)

# %% [markdown]
# First the mistake: rows are shuffled, so each patient is in the training set of its own test rows.

# %%
print(cross_val_ci(model, X, y))

# %% [markdown]
# Now with patients kept together. The score drops and the interval gets longer. Both changes are
# corrections, not losses.

# %%
result = cross_val_ci(model, X, y, groups=patient)
print(result)

# %% [markdown]
# The data are simulated, so we can look up the truth: the accuracy of the five fold models on new
# patients.

# %%
X_new, y_new, _ = visits(20_000, np.random.default_rng(1))
truth = np.mean([model.fit(X[train], y[train]).score(X_new, y_new)
                 for train, _ in result.splits()])
print(f"accuracy on new patients {truth:.3f}")
print(f"interval by patients     {result.low:.3f} to {result.high:.3f}")

# %% [markdown]
# Comparing two models works in the same way.

# %%
print(compare(LogisticRegression(), model, X, y, groups=patient))
