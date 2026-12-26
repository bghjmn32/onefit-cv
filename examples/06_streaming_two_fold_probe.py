"""Error bars for a network with no checkpoint on disk and no extra fit.

Example 04 runs one fold model backward and needs its parameters at every step. The same number can
be read while the models train. A tangent follows fold model k: the first-order effect of h random
rows of fold l, each with a random sign. What it does to the losses of fold k drives a second
tangent, which follows fold model l. A tangent is one vector of the size of the parameters. It stays
in memory next to them and costs four to five gradients per step. Nothing is written to disk.

Many simulated data sets are trained side by side, so the intervals can be compared with the truth.
"""

import warnings

import torch
from torch.func import grad, jvp

from cvtrace import mu_bound

warnings.filterwarnings("ignore", category=FutureWarning, module="torch")
n, d, K, width, steps, lr = 200, 100, 5, 16, 10, 2.0
h, rounds, Z = 16, 2, 1.96
b = n // K
fold = torch.arange(n) // b
torch.manual_seed(0)
start = torch.cat([torch.randn(width * d) / d**0.5, torch.randn(width) / 4])


def sample(*shape):
    X = torch.randn(*shape, d)
    chance = torch.sigmoid(2 * torch.tanh(1.5 * X[..., 0]) + torch.sin(X[..., 1]))
    return X, (torch.rand(shape) < chance).to(X.dtype)


def net(theta, X):  # two layers, all parameters in one vector for each data set
    W, v = theta[..., :-width].unflatten(-1, (width, d)), theta[..., -width:]
    return (torch.tanh(torch.einsum("...nd,...wd->...nw", X, W)) @ v[..., None])[..., 0]


def brier(theta, X, y):  # evaluation loss of every row
    return (torch.sigmoid(net(theta, X)) - y) ** 2


def slope(theta, X, y, weight):  # gradient of the weighted training loss
    loss = torch.nn.functional.binary_cross_entropy_with_logits
    return grad(lambda q: (weight * loss(net(q, X), y, reduction="none")).sum())(theta)


def train(k, X, y, sources=()):
    """Fold model ``k`` by gradient descent, with one tangent for every round of ``sources``."""
    weight = (fold != k).to(X.dtype) / (n - b)
    theta = start.to(X.dtype).repeat(len(X), 1)
    tangents = [torch.zeros_like(theta) for _ in sources]
    for _ in range(steps):
        for r, s in enumerate(sources):
            # The curvature leaves the source rows out; their own gradients push the tangent.
            at, along = (theta, weight * (s == 0)), (tangents[r], weight * s)
            tangents[r] = tangents[r] - lr * jvp(lambda q, w: slope(q, X, y, w), at, along)[1]
        theta = theta - lr * slope(theta, X, y, weight)
    return theta, tangents


def changes(theta, tangents, X, y, k):
    """First-order change of the losses on fold ``k`` along every tangent, centred."""
    X, y = X[:, fold == k], y[:, fold == k]
    c = torch.stack([jvp(lambda q: brier(q, X, y), (theta,), (u,))[1] for u in tangents])
    return (c - c.mean(-1, keepdim=True)) * b / (b - 1)


def stream(X, y, signs, chosen, k=0, l=1):  # noqa: E741
    """Fold models ``k`` and ``l``, trained once, and the covariance ``C`` read on the way."""
    model_k, tangents = train(k, X, y, signs)  # signs: +-1 at h rows of fold l, 0 elsewhere
    forcing = torch.zeros_like(signs)
    forcing[..., fold == k] = changes(model_k, tangents, X, y, k)
    model_l, tangents = train(l, X, y, forcing * chosen)  # chosen: 1 at h rows of fold k
    product = (signs[..., fold == l] * changes(model_l, tangents, X, y, l)).sum(-1)
    return model_k, model_l, K * (K - 1) * (b / h) ** 2 / n * product.mean(0)


def draw(k, data_sets):  # marks h random rows of fold k, anew in every round and data set
    marked = torch.zeros(rounds, data_sets, n)
    marked[..., fold == k] = (torch.rand(rounds, data_sets, b).argsort(-1) < h).float()
    return marked


def experiment(data_sets=100, tests=5):
    """Error of the cross-validation estimate, ``D`` and ``C`` of every data set."""
    X, y = sample(data_sets, n)
    signs = draw(1, data_sets) * (2 * torch.randint(0, 2, (rounds, data_sets, n)) - 1)
    *models, C = stream(X, y, signs, draw(0, data_sets))
    models += [train(k, X, y)[0] for k in range(2, K)]
    held_out = [brier(m, X[:, fold == k], y[:, fold == k]) for k, m in enumerate(models)]
    losses = torch.stack(held_out, dim=1)  # data set, fold, row
    fresh = [sample(1000) for _ in range(tests)]
    risk = torch.stack([brier(m, *rows).mean(-1) for m in models for rows in fresh]).mean(0)
    return losses.mean((1, 2)) - risk, losses.var(-1).mean(-1), C


def main(batches=4):
    error, D, C = map(torch.cat, zip(*(experiment() for _ in range(batches)), strict=True))
    truth = error.std().expand(len(error))
    kept = D + C.clamp(min=0).minimum(mu_bound(K, b) * D)  # C lies between 0 and its largest value
    print(f"{K} folds of {b} rows, {len(start):,} parameters, {steps} steps, {len(D)} data sets")
    print(f"{'95% interval':29s} {'half-width':>10s} {'of truth':>9s} {'coverage':>9s}")
    for name, se in (("naive, within folds", (D / n).sqrt()),
                     ("streaming, one pair of folds", (kept / n).sqrt()),
                     ("Monte Carlo truth", truth)):
        cover = 100 * (error.abs() <= Z * se).float().mean()
        print(f"{name:29s} {Z * se.mean():10.4f} {se.mean() / truth[0]:9.2f} {cover:8.1f}%")
    vector = 4 * len(start)
    print(f"on disk: 0 bytes. In memory: {rounds} tangents, {rounds * vector:,} bytes for any\n"
          f"number of steps. A stored trajectory: {steps * vector:,} bytes per fold model.")


if __name__ == "__main__":
    main()
