# %% [markdown]
# # Seven candidates against one baseline, in one table
#
# **You have** a baseline and a list of candidates. **You ask** for a table that can go into a
# report: who is ahead, how sure that is, and what the answer cost in fits.
#
# The baseline is trained once and shared. A candidate gets one more fit only if that can change its
# verdict. Run `python 05_pandas_summary_report.py`: seconds, no download. It needs pandas, which
# `cvtrace` itself does not. Without pandas it says so in one line and stops.

# %%
import sys

import numpy as np
from scipy.stats import norm
from sklearn.base import clone
from sklearn.datasets import load_digits
from sklearn.discriminant_analysis import LinearDiscriminantAnalysis
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression, RidgeClassifier
from sklearn.naive_bayes import GaussianNB
from sklearn.neighbors import KNeighborsClassifier
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.svm import SVC
from sklearn.tree import DecisionTreeClassifier
from threadpoolctl import threadpool_limits

from cvtrace import mu_bound, onefit_from_losses, planned_fold

try:
    import pandas as pd
except ModuleNotFoundError:
    print("skipped: this workflow needs pandas, install it with: pip install pandas")
    sys.exit()

threadpool_limits(1)  # small matrices: more threads only wait for each other


def wrong(model, X, y, rows):
    """1.0 for each of these rows that the model gets wrong after training on all the others."""
    fitted = clone(model).fit(np.delete(X, rows, axis=0), np.delete(y, rows))
    return (fitted.predict(X[rows]) != y[rows]) * 1.0, fitted


def summary(baseline, candidates, X, y, K=10, seed=0):
    """A line for every candidate, and all fold models. The error bars allow for all candidates."""
    rows, z = len(y), norm.isf(0.025 / len(candidates))  # 1.96 if there is one candidate
    fold = np.random.default_rng(seed).permutation(rows) % K
    new, loss, again, models, lines = planned_fold(fold, seed=seed), {}, {}, {}, []
    for name, model in {"baseline": baseline, **candidates}.items():
        loss[name], models[name] = np.empty(rows), [None] * K
        for k in range(K):
            test = np.flatnonzero(fold == k)
            loss[name][test], models[name][k] = wrong(model, X, y, test)
    for name, model in candidates.items():
        d, extra = loss["baseline"] - loss[name], 0
        lead, within = d.mean(), np.mean([d[fold == k].var(ddof=1) for k in range(K)])
        usual = z * np.sqrt(within / rows)
        half = usual * np.sqrt(1 + mu_bound(K, rows // K))  # the longest that any learner can need
        if usual * 2.05 / 1.96 < abs(lead) <= half:  # in between: one more fit can settle it
            if not again:
                again["baseline"], _ = wrong(baseline, X, y, new)
            again[name], _ = wrong(model, X, y, new)
            bar = onefit_from_losses(loss["baseline"], loss[name], fold, again["baseline"],
                                     again[name], new, critical=2.05 / 1.96 * z)
            half, extra = min(half, bar["half"]), 1  # a reading above the maximum is cut to it
        lines.append({"candidate": name, "accuracy": 1 - loss[name].mean(), "lead": lead,
                      "raw": "ahead" if lead > 0 else "behind", "low": lead - half,
                      "high": lead + half, "fits": K + extra,
                      "verdict": "undecided" if abs(lead) <= half else
                      "better" if lead > 0 else "worse"})
    return pd.DataFrame(lines).set_index("candidate").sort_values("lead", ascending=False), models


# %%
X, y = load_digits(return_X_y=True)
order = np.random.default_rng(0).permutation(len(y))  # the file is sorted by writer
X, y = X[order], y[order]
candidates = {
    "support vectors": SVC(), "5 nearest neighbours": KNeighborsClassifier(),
    "random forest": RandomForestClassifier(random_state=0),
    "linear discriminant": LinearDiscriminantAnalysis(), "ridge classifier": RidgeClassifier(),
    "naive Bayes": GaussianNB(), "decision tree": DecisionTreeClassifier(random_state=0)}
baseline = make_pipeline(StandardScaler(), LogisticRegression())
table, models = summary(baseline, candidates, X[:500], y[:500])
signed = dict.fromkeys(("lead", "low", "high"), "{:+.3f}".format)
print(table.to_string(formatters=signed | {"accuracy": "{:.3f}".format}))
more = int(table["fits"].sum() - 10 * len(table))
extra = more + 1 if more else 0  # and one of the baseline
print(f"\n{10 * len(models)} fits for the folds of {len(models)} models, "
      f"{extra} more where they could change a verdict")

# %% [markdown]
# ## Is the table right?
#
# Here we can tell: 1297 digits were kept aside. In your own report every row is in the table.

# %%
score = pd.Series({name: np.mean([model.score(X[500:], y[500:]) for model in fold_models])
                   for name, fold_models in models.items()})
gain = (score - score["baseline"])[table.index]
right = np.sign(gain) == np.sign(table["lead"])
inside = (table["low"] < gain) & (gain < table["high"])
print(f"on {len(y) - 500} other digits: raw direction right for {right.sum()} of {len(table)}, "
      f"interval contains the lead for {inside.sum()}")

# %%
if "--test" in sys.argv:
    named = table["verdict"] != "undecided"
    assert list(table["fits"].unique()) in ([10, 11], [11, 10]) and extra <= len(candidates) + 1
    assert named.any() and not named.all() and right[named].all() and inside.sum() >= 6
    assert (table["verdict"][named] == np.where(table["lead"][named] > 0, "better", "worse")).all()
    print("all checks passed")
