# %% [markdown]
# # Which of two boosted-tree settings is better?
#
# You tuned a gradient boosting model and one setting looks better in cross-validation. Is the
# difference real? The usual paired test says yes too often, because all folds share training rows.
# `compare` uses the same folds for both models and an error bar that is long enough.
#
# Real data, 442 patients, about ten seconds, no download.

# %%
from sklearn.datasets import load_diabetes
from sklearn.ensemble import GradientBoostingRegressor

from cvtrace import compare, cross_val_ci

X, y = load_diabetes(return_X_y=True)
default = GradientBoostingRegressor()
slower = GradientBoostingRegressor(n_estimators=300, learning_rate=0.03, max_depth=2)

# %% [markdown]
# One line replaces `cross_val_score`. The score is the mean absolute error, so lower is better.

# %%
print(cross_val_ci(default, X, y, scoring="mean_absolute_error"))

# %% [markdown]
# Now both models on the same folds. `A - B` is the difference of the errors.

# %%
result = compare(default, slower, X, y, scoring="mean_absolute_error")
print(result)

# %% [markdown]
# The usual error bar calls the slower setting better. The longer one leaves the question open. How
# many rows would settle a difference of this size? The error bar shrinks like one over the square
# root of the number of rows.

# %%
half = (result.high - result.low) / 2
rows = result.n_scored * (half / abs(result.difference)) ** 2
print(f"difference {result.difference:+.2f}, interval {result.low:+.2f} to {result.high:+.2f}")
print(f"usual p-value {result.usual_p_value:.3f}, p-value {result.p_value:.3f}")
print(f"about {rows:,.0f} rows would settle a difference of this size; there are {result.n_scored}")

# %% [markdown]
# Results are objects with plain attributes. `to_dict()` is ready for JSON or a table.

# %%
print({name: result.to_dict()[name] for name in ("metric", "better", "p_value", "extra_fits")})
