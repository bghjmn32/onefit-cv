"""Networks on public tables whose inputs are prepared by every fold from its own training rows.

One probe holds the K versions of the features, an array of shape ``(n, K, d)``: row ``i`` as
model ``k`` sees it.  The loss picks the version of the model that is trained, the score the
version of the model that did not train on the row.  The preparation is held fixed in the
derivatives.
"""

from __future__ import annotations

import warnings
from dataclasses import dataclass
from functools import lru_cache

import numpy as np
import torch

from cvtrace.cvprobe import CVProbe, sgd, zero_one
from reproduce._inputs import (
    log_standardized,
    scales,
    standardized,
    step_size,
    with_constant,
)

warnings.filterwarnings("ignore", message=".*torch.jit.script.*")
NEW_CASES = 20_000


@dataclass(frozen=True)
class Entry:
    """A training recipe; ``lr`` multiplies the largest stable step size, at most 1."""

    layers: tuple[int, ...] = (16,)
    steps: int = 100
    activation: str = "tanh"
    lr: float = 1.0
    decay: float = 0.0
    init: int = 1


@lru_cache(maxsize=1)
def pool(name: str, download: bool):
    """Features, responses (labels 0/1) and whether the task is regression."""
    if name == "simulated":
        rng = np.random.default_rng(921)
        X = rng.standard_normal((20_000, 20))
        chance = 1 / (1 + np.exp(-2 * np.tanh(1.5 * X[:, 0]) - np.sin(X[:, 1])))
        return X, (rng.random(len(X)) < chance).astype(float), False
    from reproduce.datasets import load

    data = load(name, download=download)
    X = data.rows(np.arange(len(data)))
    regression = data.task == "regression"
    return X, data.y if regression else (data.y > 0).astype(float), regression


def network(entry: Entry):
    """``output(parameters, x)`` of a fully connected network with one output."""
    act = {"tanh": torch.tanh, "gelu": torch.nn.functional.gelu}[entry.activation]

    def output(p, x):
        for i in range(len(entry.layers)):
            x = act(x @ p[f"W{i}"].T)
        return x @ p["out"]

    return output


class FoldedTable:
    """A sample of ``n`` rows, the new cases, and both as each of the K models sees them."""

    def __init__(self, name: str, n: int, K: int, rng, download: bool = False):
        X, y, self.regression = pool(name, download)
        prepare = log_standardized if name == "spambase" else standardized
        sample = rng.choice(len(y), n, replace=False)
        keep = np.ones(len(y), bool)
        keep[sample] = False
        rest = np.flatnonzero(keep)
        if len(rest) > NEW_CASES:
            rest = rng.choice(rest, NEW_CASES, replace=False)
        self.n, self.K = n, K
        fold = np.arange(n) // (n // K)
        inputs, targets, self.rate, self.new = [], [], [], []
        for k in range(K):
            train = sample[fold != k]
            fitted, own, new = prepare(X[train], X[train], X[sample], X[rest])
            center, unit = 0.0, 1.0
            if self.regression:
                mean, inverse = scales(y[train][:, None])
                center, unit = mean[0], 1 / inverse[0]
            stable = step_size(fitted, np.inf)  # logistic loss; the squared loss is steeper
            self.rate.append(min(1.0, stable / 4 if self.regression else stable))
            own, new = with_constant(own, new)
            inputs.append(_tensor(own))
            targets.append(_tensor((y[sample] - center) / unit))
            self.new.append((_tensor(new), _tensor((y[rest] - center) / unit)))
        self.X = torch.stack(inputs, dim=1)
        own = torch.nn.functional.one_hot(torch.tensor(fold), K).float()
        self.y = torch.cat([torch.stack(targets, dim=1), own], dim=1)

    def start(self, entry: Entry, seed: int) -> dict:
        g, size, start = torch.Generator().manual_seed(seed), self.X.shape[2], {}
        for i, width in enumerate(entry.layers):
            start[f"W{i}"] = torch.randn(width, size, generator=g) / size**0.5
            size = width
        start["out"] = torch.randn(size, generator=g) / size**0.5
        return start

    def probe(self, entry: Entry, start: dict, score: str, seed: int = 0) -> CVProbe:
        """``score`` is ``"error"`` (Brier score or half the squared error) or ``"zero_one"``."""
        net, K, rate = network(entry), self.K, self.rate

        def loss(p, x, y, fold, t, rows):
            out, target = net(p, x[:, fold]), y[:, fold]
            if self.regression:
                return rate[fold] * (out - target) ** 2 / 2
            return rate[fold] * torch.nn.functional.binary_cross_entropy_with_logits(
                out, target, reduction="none")

        def own(p, x, y):
            mine = y[:, K:]
            return net(p, (x * mine[:, :, None]).sum(dim=1)), (y[:, :K] * mine).sum(dim=1)

        def evaluation(p, x, y):
            return self.error(*own(p, x, y))

        def margin(p, x, y):
            out, target = own(p, x, y)
            return (2 * target - 1) * out

        # The step size of a fold is a factor of its loss.  The K models share one optimizer, so
        # the shrinkage per step uses the average step size of the folds.
        chosen = evaluation if score == "error" else zero_one(margin)
        decay = entry.decay * float(np.mean(rate))
        return CVProbe(start, loss, chosen, sgd(entry.lr, weight_decay=decay), self.X, self.y,
                       entry.steps, K, stochastic=True, exchangeable=True, seed=seed)

    def error(self, out, target):
        """Half the squared error, or the Brier score."""
        if self.regression:
            return (out - target) ** 2 / 2
        return (torch.sigmoid(out) - target) ** 2

    @torch.no_grad()
    def risks(self, entry: Entry, models: list[dict]) -> tuple[float, float]:
        """Mean evaluation loss and error rate of the K models on the new cases."""
        net, error, wrong = network(entry), [], []
        for p, (x, y) in zip(models, self.new, strict=True):
            out = net(p, x)
            error.append(self.error(out, y).double().mean().item())
            wrong.append(((2 * y - 1) * out <= 0).double().mean().item())
        return float(np.mean(error)), float(np.mean(wrong))


def _tensor(x) -> torch.Tensor:
    return torch.tensor(np.asarray(x), dtype=torch.float32)
