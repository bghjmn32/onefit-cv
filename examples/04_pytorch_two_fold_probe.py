"""A two-layer network in PyTorch: read the missing covariance from one pair of folds.

Five models give the estimate and the within-fold variance.  One forward pass through one of them
and one backward pass through another give one reading of the covariance between folds.
"""

import warnings

import numpy as np
import torch

from cvtrace.cvprobe import CVProbe, sgd

warnings.filterwarnings("ignore", category=FutureWarning, module="torch")
n, d, K, h, rounds = 200, 100, 5, 16, 2
b = n // K
torch.manual_seed(0)
X = torch.randn(n, d)
chance = torch.sigmoid(2 * torch.tanh(1.5 * X[:, 0]) + torch.sin(X[:, 1]))
y = (torch.rand(n) < chance).float()
start = {"W": torch.randn(16, d) / d**0.5, "v": torch.randn(16) / 4}


def net(p, x):
    return torch.tanh(x @ p["W"].T) @ p["v"]


def loss(p, x, y):  # training loss of every row
    return torch.nn.functional.binary_cross_entropy_with_logits(net(p, x), y, reduction="none")


def brier(p, x, y):  # evaluation loss of every row
    return (torch.sigmoid(net(p, x)) - y) ** 2


def one_pair(probe, k, l, rng):  # noqa: E741
    """An estimate of C from fold ``k`` read forward and fold ``l`` read backward."""
    rows = np.arange(n).reshape(K, b)
    in_k, in_l = (torch.tensor(rng.choice(rows[f], h, replace=False)) for f in (k, l))
    removed_k, removed_l = torch.zeros(2, n, dtype=torch.bool)
    removed_k[in_k], removed_l[in_l] = True, True
    signs = torch.zeros(n)
    signs[in_l] = torch.tensor(rng.choice([-1.0, 1.0], h), dtype=signs.dtype)
    centre = lambda x: (x - x.mean()) * b / (b - 1)  # noqa: E731
    change = centre(probe.forward(k, signs, removed_l)[0])  # losses of k, sources in l
    effect = probe.reverse(l, centre(signs[l * b : (l + 1) * b]), removed_k)
    product = effect[in_k] @ change[in_k - k * b].double()
    return float(K * (K - 1) * (b / h) ** 2 / n * product)


probe = CVProbe(start, loss, brier, sgd(2.0), X, y, steps=10, K=K, seed=1)
full = probe.run(h=h, rounds=rounds, check=0)  # all ten pairs of folds, no refit
rng = np.random.default_rng(1)
C = np.mean([one_pair(probe, 0, 1, rng) for _ in range(rounds)])
print(f"Brier score {full.estimate:.3f} from {full.n_base_fits} fits, {full.n_extra_fits} refits")
print(f"{'error bar':28s} {'C / D':>7s} {'half-width':>11s}")
cap = full.C_max
for name, c in (("within-fold (usual)", 0.0), ("one pair of folds", min(max(C, 0.0), cap)),
                ("all ten pairs", full.C)):
    print(f"{name:28s} {c / full.D:7.2f} {1.96 * np.sqrt((full.D + c) / n):11.4f}")
