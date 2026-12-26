"""A two-layer network trained with momentum on mini-batches: Brier score and error rate."""

import torch
from torch.nn.functional import binary_cross_entropy_with_logits as bce

from cvtrace.cvprobe import CVProbe, sgd, zero_one

torch.manual_seed(0)
n, d, K, epochs, batch = 400, 100, 5, 5, 40
X = torch.randn(n, d)  # rows in random order
y = (torch.rand(n) < torch.sigmoid(2 * torch.tanh(1.5 * X[:, 0]) + torch.sin(X[:, 1]))).float()
start = {"W": torch.randn(16, d) / d**0.5, "c": torch.zeros(16), "v": torch.randn(16) / 4}


def net(p, x):
    return torch.tanh(x @ p["W"].T + p["c"]) @ p["v"]


def loss(p, x, y):  # training loss of every row
    return bce(net(p, x), y, reduction="none")


def brier(p, x, y):  # evaluation loss of every row
    return (torch.sigmoid(net(p, x)) - y) ** 2


L = n - n // K
train = [torch.arange(n)[torch.arange(n) // (n // K) != k] for k in range(K)]
order = [torch.cat([train[k][torch.randperm(L)] for _ in range(epochs)]) for k in range(K)]


def batches(k, t):  # rows used at step t by the model of fold k, and their weights
    # The order was shuffled afresh for every fold, so `exchangeable=True` is right below.
    return order[k][t * batch : (t + 1) * batch], torch.full((batch,), 1 / batch)


error = zero_one(lambda p, x, y: (2 * y - 1) * net(p, x))  # positive margin: correct
for name, score in (("Brier score", brier), ("error rate", error)):
    steps = epochs * L // batch
    opt = sgd(0.1, momentum=0.9)
    probe = CVProbe(start, loss, score, opt, X, y, steps, K, batches=batches, exchangeable=True,
                    seed=2027)  # not the seed of the data
    r = probe.run()  # no refits, except three for the self-check
    low, high = r.interval()
    print(f"{name} {r.estimate:.3f}, nominal 95% interval [{low:.3f}, {high:.3f}]")
    print(f"   |C|/D {r.instability:.2f}, within-fold s.e. {r.se_within:.4f}, this s.e. {r.se:.4f}")
    print(f"   warnings {r.warnings}")
