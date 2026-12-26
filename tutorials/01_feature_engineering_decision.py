# %% [markdown]
# # Do the new features earn their place?
#
# **You have** a scikit-learn pipeline, an idea for new columns, and a cross-validated error that
# went down a little when you added them. **You ask** whether the columns help, or whether the folds
# were kind to them.
#
# First real data. Then simulated projects whose true gain is known, so that every error bar can be
# marked right or wrong. Run `python 01_feature_engineering_decision.py`: seconds, no download.

# %%
import sys

import numpy as np
from sklearn.base import clone
from sklearn.compose import make_column_transformer
from sklearn.datasets import load_diabetes
from sklearn.linear_model import Ridge
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import PolynomialFeatures, StandardScaler
from threadpoolctl import threadpool_limits

from cvtrace import mu_bound, onefit_bar

K, PROJECTS = 10, 80  # more projects give firmer rates
threadpool_limits(1)  # small matrices: more threads only wait for each other


def gain_and_bars(new, old, X, y, seed=0):
    """How much better the new pipeline scores, and half the length of three bars around that."""
    bar = onefit_bar(new, old, X, y, cv=K, random_state=seed)  # 10 fits of each, and one more
    usual = 1.96 * np.sqrt(bar["within"] / len(y))  # as if the ten folds were independent
    longest = usual * np.sqrt(1 + mu_bound(K, len(y) // K))  # enough for any learner
    return bar["estimate"], usual, longest, bar["half"]


# %% [markdown]
# ## Real data: one block of columns that helps, and one without evidence
#
# The target is the progression of diabetes after a year. The score is the negative squared error: a
# gain above zero means that the new pipeline predicts better. Neither question needs an extra fit:
# the first gain is larger than the longest bar, the second change is smaller than the usual one.

# %%
X, y = (part[:400] for part in load_diabetes(return_X_y=True))  # 400 is a multiple of K**2
products = PolynomialFeatures(2, interaction_only=True, include_bias=False)
four = make_pipeline(make_column_transformer((StandardScaler(), [0, 1, 2, 3])), Ridge(10))
plain = make_pipeline(StandardScaler(), Ridge(10))
crossed = make_pipeline(products, StandardScaler(), Ridge(10))

real = {"six blood values, added to four columns": gain_and_bars(plain, four, X, y),
        "45 products, added to all ten columns": gain_and_bars(crossed, plain, X, y)}
print("diabetes, 400 patients                     gain     usual   longest   one more fit")
for name, (gain, usual, longest, onefit) in real.items():
    verdict = "keep them" if gain > onefit else "drop them" if gain < -onefit else "undecided"
    print(f"{name:39s} {gain:+7.0f}   +/-{usual:4.0f}   +/-{longest:4.0f}   +/-{onefit:4.0f}   "
          + verdict)

# %% [markdown]
# ## Projects with a known answer
#
# Every project has 400 rows, 20 columns, and the idea to add all 190 products of two columns. The
# products carry signal, and they have a price: 190 more coefficients from the same rows. In the
# first world the two cancel, and the true gain is about zero. In the second the signal is stronger.

# %%
def project(seed, signal):
    """Data, and the true coefficients of the 20 columns and their 190 products."""
    rng = np.random.default_rng(seed)
    X, truth = rng.normal(size=(400, 20)), np.r_[np.full(20, 0.22), rng.normal(size=190)]
    truth[20:] *= np.sqrt(signal / np.sum(truth[20:] ** 2))
    return X, products.fit_transform(X) @ truth + rng.normal(size=400), truth


def noted(pipeline, truth, errors):
    """The pipeline as a function that also notes the exact error of every fit on new rows."""
    def fit(X, y):
        fitted = clone(pipeline).fit(X, y)
        scaler, ridge = fitted[-2], fitted[-1]
        slopes = np.pad(ridge.coef_ / scaler.scale_, (0, 210 - len(ridge.coef_)))
        offset = ridge.intercept_ - slopes[:len(scaler.mean_)] @ scaler.mean_
        errors.append(1 + offset**2 + np.sum((slopes - truth) ** 2))
        return fitted
    return fit


rates = {}
for signal, worth in ((1.1, "just what they cost"), (2.6, "more than they cost")):
    lines = []
    for seed in range(PROJECTS):
        X, y, truth = project(seed, signal)
        new, old = [], []
        line = gain_and_bars(noted(crossed, truth, new), noted(plain, truth, old), X, y, seed)
        lines.append((np.mean(old[:K]) - np.mean(new[:K]), *line))  # without the eleventh fits
    true, gain, *bars = np.array(lines).T
    print(f"\n{PROJECTS} projects, products worth {worth}: true gain {true.mean():+.2f} on average")
    print("                              contains the    says that   length")
    print("                                true gain     they help")
    for name, half in zip(("usual", "longest", "one more fit"), bars, strict=True):
        rates[worth[:4], name] = hit, help_ = np.mean(abs(gain - true) < half), np.mean(gain > half)
        print(f"{name:26s}{hit:12.0%}{help_:14.0%}{np.mean(half / bars[0]):12.2f}")

# %% [markdown]
# ## What to take home
#
# - The usual bar promises 95%. In the first world it misses the true gain of every fifth project.
# - One more fit of each pipeline, two on top of twenty, repairs this and finds nearly every gain in
#   the second world.
# - The longest bar is free. If the gain is larger, stop there, without an extra fit.

# %%
if "--test" in sys.argv:
    (blood, usual, longest, _), (cross, usual_cross, *_) = real.values()
    assert blood > longest and abs(cross) < usual_cross
    assert rates["just", "usual"][0] < 0.9 <= rates["just", "one more fit"][0]
    assert rates["just", "usual"][1] > rates["just", "one more fit"][1]
    assert rates["more", "one more fit"][1] > 0.9 > rates["more", "longest"][1]
    print("all checks passed")
