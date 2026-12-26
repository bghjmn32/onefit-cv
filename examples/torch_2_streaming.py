"""The same network with no extra fit: the error bar is read while two of the five models train.

``StreamingProbe`` is called once per step. It follows the first-order effect of a few training rows
through the optimizer and through batch normalisation. The number of steps has to be fixed. With
early stopping it raises an error, and ``torch_1_black_box.py`` shows the way.
"""

import time

import torch
from sklearn.datasets import load_digits
from torch import nn
from torch.nn.functional import cross_entropy, one_hot

from cvtrace.torch import StreamingProbe, masked_sampler

torch.set_num_threads(1)
digits = load_digits()
X = torch.tensor(digits.images[:400], dtype=torch.float32)[:, None] / 16
X += 0.3 * torch.randn(X.shape, generator=torch.Generator().manual_seed(0))
y = torch.tensor(digits.target[:400])
epochs, size, K = 10, 32, 5


def network():
    return nn.Sequential(
        nn.Conv2d(1, 8, 3, padding=1, bias=False), nn.BatchNorm2d(8), nn.ReLU(), nn.MaxPool2d(2),
        nn.Conv2d(8, 16, 3, padding=1, bias=False), nn.BatchNorm2d(16), nn.ReLU(), nn.MaxPool2d(2),
        nn.Flatten(), nn.Linear(64, 10),
    )  # fmt: skip


def loss(model, images, labels):  # training loss of every row
    return cross_entropy(model(images), labels, reduction="none")


def brier(model, images, labels):  # evaluation loss of every row
    return ((model(images).softmax(-1) - one_hot(labels, 10)) ** 2).sum(-1)


def main():
    n = len(X)
    steps = epochs * len(range(0, n - n // K, size))
    probe = StreamingProbe(loss, brier, n, steps=steps, cv=K)
    seconds = []
    for k in range(K):
        start = time.perf_counter()
        torch.manual_seed(k)
        model = network()
        optimizer = torch.optim.AdamW(model.parameters(), lr=0.003)
        train, test = probe.start(k, model, optimizer)
        batches = masked_sampler(train, size, seed=k)
        for _ in range(epochs):
            for rows in batches:
                optimizer.zero_grad()
                loss(model, X[rows], y[rows]).mean().backward()
                probe.step(rows, X[rows], y[rows])  # after backward, before clipping
                optimizer.step()
        probe.finish(X[test], y[test])
        seconds.append(time.perf_counter() - start)
    result = probe.result()
    print(result)
    plain = sum(seconds[2:]) / (K - 2)
    print(f"  time              {sum(seconds):.1f} s, about {K * plain:.1f} s without the probe")


if __name__ == "__main__":
    main()
