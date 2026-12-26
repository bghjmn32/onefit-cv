# %% [markdown]
# # Do I need the extra fit at all?
#
# **You have** a finished K-fold comparison. **You ask** whether both models have to be trained once
# more. Often not, and the losses that you already have can tell. The lead can be
#
# - larger than the longest error bar that any learner can need: decided;
# - smaller than the shortest one: too close, and only more rows can decide it;
# - due to a handful of rows: count these rows;
# - in between: one more fit of each may pay. Run `python 03_when_zero_extra_fit_suffices.py`.

# %%
import sys

import numpy as np
from sklearn.base import clone, is_classifier
from sklearn.datasets import load_breast_cancer, load_iris
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.model_selection import KFold
from sklearn.naive_bayes import GaussianNB
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.svm import SVC
from sklearn.tree import DecisionTreeClassifier

from cvtrace import compare, onefit_from_losses, planned_fold, swap_bar

K, DATASETS = 10, 80  # more data sets give firmer rates


def advice(d, fold):
    """What K folds settle, the usual bar, and the longest one. `d`: loss of B minus loss of A."""
    # A run handed over twice is a run whose repetition changed nothing: the worst case.
    bar = swap_bar([d, d], [fold, fold], loss_bounds=(-1, 1) if set(d) <= {-1, 0, 1} else None)
    usual, longest, lead = bar["conventional_half"], bar["half"], abs(d.mean())
    if bar["branch"] == "zero_bridge":  # nearly all values are 0: a bar that ignores their spread
        return "count the rows", usual, longest
    word = "too close" if lead <= usual * 2.05 / 1.96 else "one more fit"
    return "decided" if lead > longest else word, usual, longest


def lead_on(rows, models, X, y):
    """Loss of B minus loss of A on these rows, both trained on all the others; and both models."""
    pair = [clone(m).fit(np.delete(X, rows, axis=0), np.delete(y, rows)) for m in models]
    errors = [m.predict(X[rows]) - y[rows] for m in pair]
    loss_a, loss_b = [(e != 0) * 1.0 if is_classifier(pair[0]) else e**2 for e in errors]
    return loss_b - loss_a, pair


def train_all(models, X, y, seed=0):
    """Lead and fold of every row, the K pairs of models, and the bar after one more fit of each."""
    d, fold, pairs = np.empty(len(y)), np.empty(len(y), dtype=int), [None] * K
    for k, (_, rows) in enumerate(KFold(K, shuffle=True, random_state=seed).split(X)):
        fold[rows] = k
        d[rows], pairs[k] = lead_on(rows, models, X, y)
    new = planned_fold(fold, seed=seed)  # some rows from every fold
    again, _ = lead_on(new, models, X, y)  # only differences count, so the other loss can be zero
    return d, fold, pairs, onefit_from_losses(d, 0 * d, fold, again, 0 * again, new)["half"]


# %%
linear, vectors = (make_pipeline(StandardScaler(), m) for m in (LogisticRegression(), SVC()))
tree, bayes, iris = DecisionTreeClassifier(random_state=0), GaussianNB(), load_iris(return_X_y=True)
cancer, words = [part[:500] for part in load_breast_cancer(return_X_y=True)], []
print("accuracy                       lead     usual   longest   one more fit   rows   advice")
for name, models, table in (("cancer, logistic over tree", (linear, tree), cancer),
                            ("cancer, Bayes over tree", (bayes, tree), cancer),
                            ("cancer, logistic over Bayes", (linear, bayes), cancer),
                            ("iris, SVM over tree", (vectors, tree), iris)):
    d, fold, _, onefit = train_all(models, *table)
    word, usual, longest = advice(d, fold)
    words.append(word)
    print(f"{name:28s} {d.mean():+.3f}  +/-{usual:.3f}  +/-{longest:.3f}     +/-{onefit:.3f}   "
          f"{sum(d > 0):3d}:{sum(d < 0):<3d}  {word}")
print(flowers := compare(vectors, tree, *iris, cv=fold, extra_fits=0))  # it counts: 4 against 0

# %% [markdown]
# ## Two worlds with a known truth: in one the extra fit is wasted, in the other it pays

# %%
def ordinary(rng):
    """500 rows, 10 columns, accuracy of a logistic regression and a tree"""
    X = rng.normal(size=(5500, 10))
    y = (0.5 * X.sum(axis=1) + rng.logistic(size=5500) > 0).astype(int)
    return X[:500], y[:500], lambda model: np.mean(model.predict(X[500:]) != y[500:])


def wide(rng):
    """200 rows, 300 columns, squared error of a weak and a strong ridge penalty"""
    X, slopes = rng.normal(size=(200, 300)), rng.normal(size=300) * np.sqrt(20 / 300)

    def risk(model):  # exact, for independent columns
        found = model[-1].coef_ / model[0].scale_
        return np.sum((found - slopes) ** 2) + (model[-1].intercept_ - found @ model[0].mean_) ** 2
    return X, X @ slopes + rng.normal(size=200), risk


rates, ridges = {}, [make_pipeline(StandardScaler(), Ridge(penalty)) for penalty in (10, 300)]
for world, models in {ordinary: (linear, tree), wide: ridges}.items():
    lines = []
    for seed in range(DATASETS):
        X, y, risk = world(np.random.default_rng(seed))
        d, fold, pairs, onefit = train_all(models, X, y, seed)
        word, *bars = advice(d, fold)
        truth = np.mean([risk(b) - risk(a) for a, b in pairs])
        lines.append((truth, word != "one more fit", d.mean(), *bars, onefit))
    truth, settled, lead, *bars = np.array(lines).T
    print(f"\n{world.__doc__}: no extra fit needed in {settled.mean():.0%}")
    for name, half in zip(("usual", "longest", "one more fit"), bars, strict=True):
        hit, named = np.mean(abs(lead - truth) < half), np.mean(lead * np.sign(truth) > half)
        rates[world.__name__, name] = hit, named
        print(f"  {name:12s}  contains the truth {hit:4.0%},  names the better model {named:4.0%}")
if "--test" in sys.argv:
    assert words == ["decided", "too close", "one more fit", "count the rows"]
    assert flowers.better is None and flowers.extra_fits == 0 and flowers.usual_p_value < 0.05
    assert rates["ordinary", "longest"][1] > rates["ordinary", "one more fit"][1] + 0.2
    assert rates["wide", "usual"][0] < 0.9 < rates["wide", "one more fit"][0]
    assert rates["wide", "one more fit"][1] > rates["wide", "longest"][1] + 0.2
    print("all checks passed")
