# %% [markdown]
# # Your own training loop wrote log files. Which recipe is better?
#
# **You have** recipes for a network, and a training script that `cvtrace` knows nothing about: a
# PyTorch loop, a fine-tuned language model, jobs on a cluster. Every run writes the validation loss
# of each example to a file. **You ask** which recipe is better. The answer is one call on the logs.
# Run `python 02_external_pytorch_or_llm_logs.py`: seconds, no download, PyTorch is not needed.

# %%
import sys
import tempfile
from pathlib import Path

import numpy as np
from sklearn.datasets import load_digits

from cvtrace import mu_bound, onefit_from_losses, planned_fold

K, N = 5, 1000

# %% [markdown]
# ## Before the launch: which examples does each run hold out?
#
# Runs 0 to 4 are ordinary cross-validation. Run 5 holds out a new fold, with examples from all the
# old ones. Write the list down before you look at a loss.

# %%
fold = np.random.default_rng(0).permutation(N) % K
held_out = [np.flatnonzero(fold == k) for k in range(K)] + [planned_fold(fold, seed=0)]

# %% [markdown]
# ## Your training script
#
# A small network in NumPy stands in for it. In PyTorch the line that matters is
# `F.cross_entropy(logits, labels, reduction="none")`: a loss for every example, no mean over the
# batch. For a language model, average over the tokens of an example first. Give all runs of a
# recipe the same seed, and never pick a checkpoint by the examples that the run holds out.

# %%
images, labels = load_digits(return_X_y=True)
order = np.random.default_rng(0).permutation(len(labels))  # the file is sorted by writer
images, labels = images[order] / 16, labels[order]
folder, unseen = tempfile.TemporaryDirectory(), np.arange(N, len(labels))
logs = Path(folder.name)


def training_script(recipe, run, width=64, decay=0.0):
    """One run, one file. Returns the mean loss on 797 examples that take no part in any run."""
    rng = np.random.default_rng(0)
    first, last = rng.normal(0, 0.1, (64, width)), np.zeros((width, 10))

    def forward(rows):
        hidden = np.maximum(images[rows] @ first, 0)
        scores = np.exp(hidden @ last)
        p = scores / scores.sum(axis=1, keepdims=True)
        return hidden, p, -np.log(p[np.arange(len(rows)), labels[rows]])

    for _ in range(30):
        for batch in np.array_split(rng.permutation(np.delete(np.arange(N), held_out[run])), 40):
            hidden, p, _ = forward(batch)
            slope = (p - np.eye(10)[labels[batch]]) / len(batch)
            back = images[batch].T @ (slope @ last.T * (hidden > 0))
            last -= 0.2 * (hidden.T @ slope + decay * last)
            first -= 0.2 * (back + decay * first)

    # As a data loader hands them over: shuffled, and three examples twice to fill the last batch.
    seen = rng.permutation(np.r_[held_out[run], held_out[run][:3]])
    table = np.c_[seen, forward(seen)[2]]
    if recipe == "wide":  # any format will do
        np.save(logs / f"{recipe}_{run}.npy", table)
    else:
        np.savetxt(logs / f"{recipe}_{run}.csv", table, delimiter=",", header="example,loss")
    return forward(unseen)[2].mean()


recipes = {"base": {}, "decay": {"decay": 3e-3}, "wide": {"width": 128}}
later = {name: np.mean([training_script(name, run, **options) for run in range(K + 1)][:K])
         for name, options in recipes.items()}

# %% [markdown]
# ## Read the logs, and make the call
#
# Sort every file by the number of the example, and drop what the loader repeated.

# %%
def read(recipe):
    """The losses of runs 0 to 4, one for every example, and those of run 5."""
    losses = np.full(N, np.nan)
    for run, planned in enumerate(held_out):
        file, = logs.glob(f"{recipe}_{run}.*")
        table = np.load(file) if file.suffix == ".npy" else np.loadtxt(file, delimiter=",")
        rows, first = np.unique(table[:, 0].astype(int), return_index=True)
        assert np.array_equal(rows, planned), f"{file.name} holds other examples than planned"
        if run < K:
            losses[rows] = table[first, 1]
    return losses, table[first, 1]


(base, base_new), bars = read("base"), {}
print("        loss minus base   usual bar   longest bar   with run 5   on 797 new examples")
for name in ("decay", "wide"):
    losses, new = read(name)
    bar = bars[name] = onefit_from_losses(losses, base, fold, new, base_new, held_out[K])
    usual = 1.96 * np.sqrt(bar["within"] / N)
    longest = usual * np.sqrt(1 + mu_bound(K, N // K))  # known without run 5, for any network
    verdict = {"A": f"{name} is better", "B": "base is better", None: "undecided"}[bar["better"]]
    print(f"{name:7s} {bar['estimate']:+12.3f}      +/-{usual:.3f}     +/-{longest:.3f}      "
          f"+/-{bar['half']:.3f} {later[name] - later['base']:+13.3f}         {verdict}")
folder.cleanup()

# %% [markdown]
# Read the first three columns before you launch run 5. The lead over `decay` lies between the usual
# and the longest bar: run 5 is worth it, and settles the question. The lead over `wide` is smaller
# than the usual bar: no further run can settle it, so run 5 could have been saved. And if you have
# a separate test set, score both recipes on it. Then you need none of this.

# %%
if "--test" in sys.argv:
    assert bars["decay"]["better"] == "B" and bars["wide"]["better"] is None
    for name, bar in bars.items():
        assert np.isfinite(base).all() and bar["low"] < later[name] - later["base"] < bar["high"]
    print("all checks passed")
