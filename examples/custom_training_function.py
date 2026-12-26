# %% [markdown]
# # Your own training code
#
# Any function `fit(X_train, y_train)` that returns a function `predict(X)` works: a network, a call
# to another program, a pipeline with its own preprocessing. Two extra fits measure the error bar.
# No gradients or checkpoints are needed.
#
# Two rules. Everything learned from data must happen inside `fit`, scaling included. And training
# must be repeatable: fix the seed.

# %%
import numpy as np
from sklearn.datasets import load_breast_cancer

from cvtrace import cross_val_ci

X, y = load_breast_cancer(return_X_y=True)


def train_network(X_train, y_train, hidden=16, epochs=40, rate=0.5):
    """A small network in plain numpy, trained by gradient descent with momentum."""
    centre, scale = X_train.mean(axis=0), X_train.std(axis=0)
    rng = np.random.default_rng(0)  # the same starting value in every fit
    W, v = rng.normal(size=(X_train.shape[1], hidden)) / np.sqrt(X_train.shape[1]), np.zeros(hidden)
    step_W, step_v = np.zeros_like(W), np.zeros_like(v)
    A = (X_train - centre) / scale
    for _ in range(epochs):
        H = np.tanh(A @ W)
        gap = (1 / (1 + np.exp(-H @ v)) - y_train) / len(y_train)
        step_v = 0.9 * step_v + H.T @ gap
        step_W = 0.9 * step_W + A.T @ ((1 - H**2) * np.outer(gap, v))
        W, v = W - rate * step_W, v - rate * step_v

    def predict(X_new):
        return 1 / (1 + np.exp(-np.tanh((X_new - centre) / scale @ W) @ v))

    return predict


# %% [markdown]
# The function returns the probability of the second class. Named scores work as usual.

# %%
print(cross_val_ci(train_network, X, y, scoring="log_loss"))

# %% [markdown]
# A score of your own is a function that returns one value per row. Here a missed tumour (label 0)
# costs five times as much as a false alarm.


# %%
def cost(predict, X_test, y_test):
    alarm = predict(X_test) < 0.8  # probability of a benign tumour below 80%
    return np.where(y_test == 0, 5.0 * ~alarm, 1.0 * alarm)


result = cross_val_ci(train_network, X, y, scoring=cost)
print(result)

# %% [markdown]
# If training is expensive, start with `extra_fits=0`. The answer is then the longest interval that
# any learner can need. Two extra fits often shorten it.

# %%
free = cross_val_ci(train_network, X, y, scoring=cost, extra_fits=0)
print(f"no extra fit    {free.low:.3f} to {free.high:.3f}")
print(f"two extra fits  {result.low:.3f} to {result.high:.3f}")
