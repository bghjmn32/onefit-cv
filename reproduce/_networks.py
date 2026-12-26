"""Two-layer tanh networks trained by full-batch gradient descent, for the network experiments."""

from __future__ import annotations

import warnings
from dataclasses import dataclass

import numpy as np
import torch

warnings.filterwarnings("ignore", message=".*torch.jit.script.*")


@dataclass(frozen=True)
class Net:
    """Training recipe. The loss is the mean logistic loss of the training rows."""

    n: int = 200
    width: int = 16
    steps: int = 3
    lr: float = 4.0
    K: int = 5
    d: int = 200
    init: int = 0  # separates the initial weights of procedures that share their data


def probability(X: torch.Tensor) -> torch.Tensor:
    """P(y = 1 | x) of the simulated task."""
    return torch.sigmoid(2 * torch.tanh(1.5 * X[:, 0]) + torch.sin(X[:, 1]))


def simulated(net: Net, g: torch.Generator):
    X = torch.randn(net.n, net.d, generator=g)
    return X, (torch.rand(net.n, generator=g) < probability(X)).float()


def start(net: Net, g: torch.Generator, d: int | None = None) -> dict:
    d = d or net.d
    return {"W": torch.randn(net.width, d, generator=g) / d**0.5,
            "v": torch.randn(net.width, generator=g) / net.width**0.5}


def forward(p: dict, x: torch.Tensor) -> torch.Tensor:
    return torch.tanh(x @ p["W"].T) @ p["v"]


def logistic(p, x, y):
    return torch.nn.functional.binary_cross_entropy_with_logits(forward(p, x), y, reduction="none")


def brier(p, x, y):
    return (torch.sigmoid(forward(p, x)) - y) ** 2


def probe(net: Net, X, y, init: dict, seed: int):
    """The K fold models with everything needed to read the covariance between folds."""
    from cvtrace.cvprobe import CVProbe, sgd

    return CVProbe(init, logistic, brier, sgd(net.lr), X, y, net.steps, net.K, seed=seed)


def train(net: Net, X, y, init: dict, members: torch.Tensor, size=None, lr=None):
    """Train one network per row of ``members`` (boolean, rows of ``X``), all from ``init``.

    ``X`` has shape ``(n, d)``, or ``(networks, n, d)`` if every network has inputs of its own.
    ``size`` is the divisor of the mean loss, by default the number of members: a deleted row keeps
    its place in it.  ``lr`` is one step size per network, by default that of ``net``.
    """
    P = len(members)
    size = members.sum(dim=1, keepdim=True) if size is None else size
    rate = torch.full((P,), net.lr) if lr is None else lr
    weight = members.float() / size * rate[:, None]
    W, v = init["W"].expand(P, -1, -1).clone(), init["v"].expand(P, -1).clone()
    for _ in range(net.steps):
        hidden = torch.tanh(W @ X.mT)
        error = (torch.sigmoid((v[:, :, None] * hidden).sum(dim=1)) - y) * weight
        back = (1 - hidden**2) * v[:, :, None] * error[:, None]
        v = v - (hidden @ error[:, :, None])[:, :, 0]
        W = W - back @ X
    return W, v


def scores(models, X, y) -> np.ndarray:
    """Brier losses, one row per network; ``X`` as in :func:`train`."""
    out = []
    for i, (a, b) in enumerate(zip(*models, strict=True)):
        hidden = torch.tanh(a @ (X[i] if X.ndim == 3 else X).T)
        out.append((torch.sigmoid(b @ hidden) - y) ** 2)
    return torch.stack(out).double().numpy()


def risks(models, X, chance) -> np.ndarray:
    """Average Brier score of every network when y has probability ``chance`` given x."""
    W, v = models
    out = []
    for a, b in zip(W, v, strict=True):
        p = torch.sigmoid((b[:, None] * torch.tanh(a @ X.T)).sum(dim=0))
        out.append(((p - chance) ** 2 + chance * (1 - chance)).double().mean())
    return torch.stack(out).numpy()


def gaussian_points(net: Net, g: torch.Generator, count: int = 4096) -> torch.Tensor:
    """Scrambled Sobol points with a Gaussian distribution, for :func:`gaussian_risks`."""
    seed = int(torch.randint(0, 2**31 - 1, (1,), generator=g))
    u = torch.quasirandom.SobolEngine(net.width + 2, scramble=True, seed=seed).draw(count)
    return torch.erfinv(2 * u.clamp(1e-6, 1 - 1e-6) - 1) * 2**0.5


def gaussian_risks(models, points) -> np.ndarray:
    """Brier risk of every network on the simulated task.

    The label depends on two inputs only.  Given these, the hidden units are Gaussian with
    covariance ``W2 W2'``, where ``W2`` holds the weights of the other inputs, so the integral has
    ``width + 2`` dimensions instead of ``d``.
    """
    chance, out = probability(points), []
    for a, b in zip(*models, strict=True):
        cov = (a[:, 2:] @ a[:, 2:].T).double()
        cov += 1e-9 * cov.diagonal().mean() * torch.eye(len(cov), dtype=torch.double)
        hidden = torch.cat([a[:, :2], torch.linalg.cholesky(cov).float()], dim=1) @ points.T
        p = torch.sigmoid(b @ torch.tanh(hidden))
        out.append(((p - chance) ** 2 + chance * (1 - chance)).double().mean())
    return torch.stack(out).numpy()


def fold_probe(net: Net, X, y, init: dict, lr, seed: int):
    """Like :func:`probe`, for inputs that every fold prepares from its own training rows.

    ``X`` has shape ``(n, K, d)``: row ``i`` as model ``k`` sees it.  ``lr`` has one step size per
    fold.  The preparation is held fixed in the derivatives.
    """
    from cvtrace.cvprobe import CVProbe, sgd

    own = torch.nn.functional.one_hot(torch.arange(net.n) // (net.n // net.K), net.K).float()

    def loss(p, x, target, fold, t, rows):
        return lr[fold] * logistic(p, x[:, fold], target[:, 0])

    def score(p, x, target):
        return brier(p, (x * target[:, 1:, None]).sum(dim=1), target[:, 0])

    return CVProbe(init, loss, score, sgd(1.0), X, torch.cat([y[:, None], own], dim=1), net.steps,
                   net.K, stochastic=True, exchangeable=True, seed=seed)


def pair_reading(probe, k, l, h, g):  # noqa: E741
    """``C`` from one forward pass through model ``k`` and one backward pass through ``l``."""
    n, K, b = probe.n, probe.K, probe.b
    in_k, in_l = ((f * b + torch.randperm(b, generator=g)[:h]).to(probe.device) for f in (k, l))
    removed_k, removed_l = torch.zeros(2, n, dtype=torch.bool, device=probe.device)
    removed_k[in_k], removed_l[in_l] = True, True
    signs = torch.zeros(n, device=probe.device)
    signs[in_l] = (torch.randint(0, 2, (h,), generator=g).float() * 2 - 1).to(probe.device)
    change = probe.forward(k, signs, removed_l)[0].double()
    change = (change - change.mean()) * b / (b - 1)
    weights = signs[l * b : (l + 1) * b]
    effect = probe.reverse(l, (weights - weights.mean()) * b / (b - 1), removed_k)
    return K * (K - 1) * (b / h) ** 2 / n * float(effect[in_k].double() @ change[in_k - k * b])
