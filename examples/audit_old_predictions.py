# %% [markdown]
# # All you have is a file with old predictions
#
# A finished run left one line per row: its fold, the true value and the prediction of the model
# that did not see it. That is enough to say how long the error bar must be at most. With two more
# fits it can be measured.
#
# The same is available on the command line: `cvtrace audit predictions.csv`.

# %%
import csv
import tempfile
from pathlib import Path

import numpy as np
from sklearn.datasets import load_breast_cancer
from sklearn.model_selection import StratifiedKFold
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.svm import SVC

from cvtrace import audit

folder = Path(tempfile.mkdtemp())
X, y = load_breast_cancer(return_X_y=True)
X = X[:, :10]
model = make_pipeline(StandardScaler(), SVC())

# %% [markdown]
# The old run. In real life this file already exists.

# %%
with open(folder / "predictions.csv", "w", newline="") as file:
    writer = csv.writer(file)
    writer.writerow(["fold", "y_true", "y_pred"])
    lines = [None] * len(y)
    folds = StratifiedKFold(5, shuffle=True, random_state=0)
    for fold, (train, test) in enumerate(folds.split(X, y)):
        predicted = model.fit(X[train], y[train]).predict(X[test])
        for row, label in zip(test, predicted, strict=True):
            lines[row] = [fold, y[row], label]
    writer.writerows(lines)

# %% [markdown]
# The audit finds the columns by their names. It reports the usual interval, the longest one that
# can be needed, and the rows to leave out of a further fit.

# %%
report = audit(folder / "predictions.csv")
print(report)

# %% [markdown]
# If the model can still be trained, follow the plan twice. The rows of the second fit depend on the
# predictions of the first.

# %%
extra = []
while report.next_fit is not None:
    fit = report.next_fit
    predicted = model.fit(X[fit.train], y[fit.train]).predict(X[fit.predict])
    extra.append({"row": fit.predict, "y_pred": predicted})
    report = audit(folder / "predictions.csv", extra=extra)
print(report)

# %% [markdown]
# With files instead of Python the three steps are
#
#     cvtrace audit predictions.csv --plan next.csv
#     cvtrace audit predictions.csv --extra first.csv --plan next.csv
#     cvtrace audit predictions.csv --extra first.csv second.csv
#
# where `next.csv` marks every row with `train` or `predict`, and `first.csv` and `second.csv` hold
# the columns `row` and `y_pred` for the rows marked `predict`.

# %%
print(f"interval to report: {np.round(report.interval, 3)}")
