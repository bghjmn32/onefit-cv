"""How often the error bars of ``cvtrace.torch`` contain the truth, for small networks.

200 rows, 100 features, five folds, batches of 32, Brier score, a hidden layer of 16 units:

``adamw``  five epochs of AdamW
``norm``   five epochs of momentum with batch normalisation
``stop``   batch normalisation, and early stopping on a fifth of the training rows
``drop``   eight epochs of AdamW with dropout 0.5

The intervals of a recipe belong to the same fold models. ``streaming`` is read while two of the
five models train and does not exist with early stopping. ``equal batches`` are two extra fits in
which a row left out keeps its place with weight zero, so that dropout draws the same masks. The
truth is the average risk of the five fold models, measured on 4,000 new rows.

    python -m reproduce.torch_coverage --smoke
    python -m reproduce.torch_coverage --full --jobs 2        # 200 data sets, five minutes
"""

from __future__ import annotations

import sys
import time
import warnings
from functools import partial
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, coverage, finish, replicate, show  # isort: skip

import numpy as np
import torch
from torch import nn
from torch.nn.functional import cross_entropy
from torch.utils.data import TensorDataset, random_split

import cvtrace.torch as cvt

N, D, K, BATCH, NEW = 200, 100, 5, 32, 4000


def sample(m, g):
    X = torch.randn(m, D, generator=g)
    chance = torch.sigmoid(2 * torch.tanh(1.5 * X[:, 0]) + torch.sin(X[:, 1]))
    return X, (torch.rand(m, generator=g) < chance).long()


def loss(model, x, y):
    return cross_entropy(model(x), y, reduction="none")


def brier(model, x, y):
    return (model(x).softmax(-1)[:, 1] - y) ** 2


def risk(model, new):
    model.eval()
    with torch.no_grad():
        return float(brier(model, *new).mean())


def both(X, y, new, seed, build, epochs=5):
    """Both routes on the same folds, starting values and batches."""
    risks, seeds = [], []

    def train_fn(train_idx, seed):
        torch.manual_seed(seed)
        model, optimizer = build()
        batches = cvt.masked_sampler(train_idx, BATCH, seed=seed)
        for _ in range(epochs):
            for rows in batches:
                optimizer.zero_grad()
                loss(model, X[rows], y[rows]).mean().backward()
                optimizer.step()
        risks.append(risk(model, new))
        seeds.append(seed)
        return lambda idx: brier(model, X[idx], y[idx])

    black_box = cvt.cross_val_ci(train_fn, N, cv=K, seed=seed)
    probe = cvt.StreamingProbe(loss, brier, N, steps=epochs * 5, cv=K, seed=seed)
    for k in range(K):
        torch.manual_seed(seeds[k])
        model, optimizer = build()
        train, test = probe.start(k, model, optimizer)
        batches = cvt.masked_sampler(train, BATCH, seed=seeds[k])
        for _ in range(epochs):
            for rows in batches:
                optimizer.zero_grad()
                loss(model, X[rows], y[rows]).mean().backward()
                probe.step(rows, X[rows], y[rows])
                optimizer.step()
        probe.finish(X[test], y[test])
    streamed = probe.result()
    if not np.allclose(streamed.values, black_box.values, atol=1e-6):
        raise AssertionError("the two routes must score the same fold models")
    return np.mean(risks[:K]), {"two extra fits": black_box, "streaming": streamed}


def adamw(*data):
    def build():
        model = nn.Sequential(nn.Linear(D, 16), nn.Tanh(), nn.Linear(16, 2))
        return model, torch.optim.AdamW(model.parameters(), lr=0.01)

    return both(*data, build)


def normalised():
    layers = nn.Linear(D, 16, bias=False), nn.BatchNorm1d(16), nn.ReLU(), nn.Linear(16, 2)
    model = nn.Sequential(*layers)
    return model, torch.optim.SGD(model.parameters(), lr=0.05, momentum=0.9)


def norm(*data):
    return both(*data, normalised)


def stop(X, y, new, seed):
    """Early stopping belongs to the training, so it is inside of ``train_fn``."""
    risks = []

    def train_fn(train_idx, seed):
        model, optimizer = normalised()
        rows = cvt.DropRows(TensorDataset(X, y), train_idx)
        train, validation = random_split(rows, [0.8, 0.2])
        best, waited = float("inf"), 0
        a, b = (torch.stack(x) for x in zip(*validation.__getitems__(range(len(validation))),
                                            strict=True))
        for _ in range(20):
            model.train()
            for order in torch.randperm(len(train)).split(BATCH):
                items = train.__getitems__(order.tolist())
                optimizer.zero_grad()
                loss(model, *(torch.stack(x) for x in zip(*items, strict=True))).mean().backward()
                optimizer.step()
            model.eval()
            with torch.no_grad():
                error = float(loss(model, a, b).mean())
            if error < best:
                best, waited = error, 0
                kept = {name: v.clone() for name, v in model.state_dict().items()}
            else:
                waited += 1
            if waited == 2:
                break
        model.load_state_dict(kept)
        risks.append(risk(model, new))
        return lambda idx: brier(model, X[idx], y[idx])

    black_box = cvt.cross_val_ci(train_fn, N, cv=K, seed=seed)
    return np.mean(risks[:K]), {"two extra fits": black_box}


def drop(X, y, new, seed):
    """Dropout, with batches that lose a row and with batches that keep its place."""
    risks = []

    def train_fn(train_idx, seed, weights=False):
        model = nn.Sequential(nn.Linear(D, 16), nn.ReLU(), nn.Dropout(0.5), nn.Linear(16, 2))
        optimizer = torch.optim.AdamW(model.parameters(), lr=0.01)
        batches = cvt.masked_sampler(train_idx, BATCH, seed=seed, weights=weights)
        for _ in range(8):
            for batch in batches:
                rows, weight = batch if weights else (batch, 1.0)
                optimizer.zero_grad()
                (weight * loss(model, X[rows], y[rows])).mean().backward()
                optimizer.step()
        risks.append(risk(model, new))
        return lambda idx: brier(model, X[idx], y[idx])

    short = cvt.cross_val_ci(train_fn, N, cv=K, seed=seed)
    equal = cvt.cross_val_ci(partial(train_fn, weights=True), N, cv=K, seed=seed)
    if not np.array_equal(short.values, equal.values):
        raise AssertionError("both must score the same fold models")
    return np.mean(risks[:K]), {"two extra fits": short, "equal batches": equal}


RECIPES = {
    "adamw": (adamw, ("two extra fits", "streaming")),
    "norm": (norm, ("two extra fits", "streaming")),
    "stop": (stop, ("two extra fits",)),
    "drop": (drop, ("two extra fits", "equal batches")),
}


def one(recipe, rng):
    torch.set_num_threads(1)
    warnings.filterwarnings("ignore")
    g = torch.Generator().manual_seed(int(rng.integers(2**62)))
    X, y = sample(N, g)
    function, names = RECIPES[recipe]
    truth, found = function(X, y, sample(NEW, g), int(rng.integers(2**31)))
    first = found[names[0]]
    row = [first.score, truth, np.ptp(first.usual_interval) / 2, np.nan]
    for name in names:
        row += [found[name].half, found[name].noise_sd]
    return row


def main(argv=None):
    args, start = arguments(__doc__, argv), time.time()
    count = args.replicates or (200 if args.full else 10)
    rows = []
    for recipe, (_, names) in RECIPES.items():
        table = replicate(one, recipe, args.seed, count, args.jobs).T
        estimate, truth = table[:2]
        ideal = 1.959964 * np.std(estimate - truth, ddof=1)
        for i, name in enumerate(("usual", *names)):
            half, noise = table[2 + 2 * i : 4 + 2 * i]
            covered, error = coverage(estimate, truth, half)
            rows.append({
                "recipe": recipe, "interval": name, "coverage": covered, "mc_error": error,
                "half_width": np.mean(half), "of_ideal": np.mean(half) / ideal,
                "noise_sd": np.median(noise) if i else None, "data_sets": count,
            })
    show(rows, {"recipe": "<6s", "interval": "<14s", "coverage": "8.3f", "mc_error": "8.3f",
                "half_width": "10.4f", "of_ideal": "8.2f", "noise_sd": "8.2f", "data_sets": "9d"})
    finish(args.out / "torch_coverage.csv", rows, start)


if __name__ == "__main__":
    main()
