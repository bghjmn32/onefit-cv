# %% [markdown]
# # Twenty settings, one winner. Is it better than the baseline?
#
# **You have** a baseline, a random search over twenty settings, and a winner that is a little ahead
# in cross-validation. **You ask** whether the winner is an improvement or the luckiest of twenty.
#
# An error bar is made for one pair of models that was named beforehand. The best of twenty was not.
# Below are searches whose true gain is known, and three ways to read them. Run
# `python 04_hyperparameter_tuning_winners_curse.py`: seconds, no download.

# %%
import sys

import numpy as np
from scipy.stats import norm
from sklearn.base import clone
from sklearn.dummy import DummyRegressor
from sklearn.kernel_approximation import RBFSampler
from sklearn.linear_model import Ridge

from cvtrace import onefit_from_losses, planned_fold

K, ROWS, SETTINGS = 5, 200, 20
fresh = np.random.default_rng(10**6).normal(size=(5000, 10))  # new rows, to know the truth

# %% [markdown]
# ## One search
#
# The baseline forecasts the mean. The candidates are small networks with a random first layer, and
# the search draws its width and scale and the penalty of the last layer. That costs 105 fits. One
# more of the winner and one of the baseline make 107.

# %%
def losses(model, X, y, rows):
    """Squared error on each of these rows after training on all the others, and the model."""
    fitted = clone(model).fit(np.delete(X, rows, axis=0), np.delete(y, rows))
    return (fitted.predict(X[rows]) - y[rows]) ** 2, fitted


def cross_validate(model, X, y, fold):
    loss, fitted = np.empty(ROWS), [None] * K
    for k in range(K):
        loss[fold == k], fitted[k] = losses(model, X, y, np.flatnonzero(fold == k))
    return loss, fitted


def random_setting(rng, number):
    layer = RBFSampler(gamma=10 ** rng.uniform(-1, 0), n_components=int(rng.integers(10, 60)),
                       random_state=number)
    return layer, Ridge(10 ** rng.uniform(1.5, 3))


def search(seed, signal):
    """Lead of the winner, the same in other folds, its true gain, and half of the three bars."""
    rng = np.random.default_rng(seed)
    X, fold = rng.normal(size=(ROWS, 10)), rng.permutation(ROWS) % K
    y = signal * np.sin(X[:, 0] + X[:, 1]) + rng.normal(size=ROWS)
    baseline, settings = DummyRegressor(), [random_setting(rng, i) for i in range(SETTINGS)]
    base, base_models = cross_validate(baseline, X, y, fold)
    results = [cross_validate(ridge, layer.fit_transform(X), y, fold) for layer, ridge in settings]
    best = int(np.argmin([loss.mean() for loss, _ in results]))
    (loss, models), (layer, ridge) = results[best], settings[best]
    hidden = layer.transform(X)  # random numbers: the first layer never looks at a row

    new = planned_fold(fold, seed=seed)
    bar = onefit_from_losses(base, loss, fold, losses(baseline, X, y, new)[0],
                             losses(ridge, hidden, y, new)[0], new)
    usual, onefit = 1.96 * np.sqrt(bar["within"] / ROWS), bar["half"]
    of_twenty = onefit * norm.isf(0.025 / SETTINGS) / norm.isf(0.025)

    other = rng.permutation(ROWS) % K
    again = cross_validate(baseline, X, y, other)[0] - cross_validate(ridge, hidden, y, other)[0]
    target, seen = signal * np.sin(fresh[:, 0] + fresh[:, 1]), layer.transform(fresh)
    gain = (np.mean([(m.predict(fresh) - target) ** 2 for m in base_models])
            - np.mean([(m.predict(seen) - target) ** 2 for m in models]))
    return bar["estimate"], again.mean(), gain, usual, onefit, of_twenty


# %% [markdown]
# ## Searches where nothing can be learned, and searches with something to find

# %%
table = {}
for world, signal, searches in (("nothing to find", 0, 100), ("a real signal", 2, 25)):
    lead, again, true, *bars = np.array([search(seed, signal) for seed in range(searches)]).T
    table[world] = lead.mean(), again.mean(), true.mean(), *(np.mean(lead > bar) for bar in bars)
print("searches over twenty settings            nothing to find   a real signal")
for line, (text, form) in enumerate({
        "lead of the winner": "+17.3f", "its lead in other folds of the same rows": "+17.3f",
        "its true gain, on new rows": "+17.3f", "called better by the usual bar": "17.0%",
        "... by the bar from one more fit": "17.0%",
        "... by that bar for the best of twenty": "17.0%"}.items()):
    print(f"{text:40s}" + "".join(f"{column[line]:{form}}" for column in table.values()))

# %% [markdown]
# ## What to take home
#
# - With nothing to find the winner is still ahead, and it stays ahead in other folds. The luck sits
#   in the rows, so new folds do not remove it. New rows do.
# - One more fit repairs the length of the bar, but not the choice of the best of twenty. For that,
#   pass the critical value of twenty comparisons, `critical=2.05 / 1.96 * norm.isf(0.025 / 20)`.
# - A real improvement still gets through. If you can afford new rows, test the winner on them. This
#   is the best check, and it needs no correction.

# %%
if "--test" in sys.argv:
    lead, again, true, usual, onefit, of_twenty = table["nothing to find"]
    assert lead > again > 0 > true
    assert usual > 0.2 and usual > 2 * onefit and of_twenty <= 0.025
    assert table["a real signal"][2] > 0 and table["a real signal"][-1] > 0.75
    print("all checks passed")
