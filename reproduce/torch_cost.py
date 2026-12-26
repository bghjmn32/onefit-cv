"""Time and memory of ``cvtrace.torch.StreamingProbe`` on one CPU core, against plain training.

One fold model is trained with AdamW and batches of 16: without the probe, with one round and with
two. ``extra`` is the extra time per step in units of a plain step, the three trainings taking four
steps each in turns. In K-fold cross-validation two of the K models are followed, so five folds take
``1 + 0.4 extra`` times as long. Two extra fits take 1.4 times as long for any network. The memory
is the peak of a process of its own, beyond what it had before the network was built.

    python -m reproduce.torch_cost --smoke      # two tiny networks
    python -m reproduce.torch_cost --full       # up to 3.4 million parameters, some minutes
"""

from __future__ import annotations

import multiprocessing
import resource
import sys
import time
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, finish, show  # isort: skip

import numpy as np
import torch
from torch import nn
from torch.nn.functional import cross_entropy

from cvtrace.torch import StreamingProbe


class Transformer(nn.Module):
    def __init__(self, width, layers):
        super().__init__()
        self.embed = nn.Embedding(1000, width)
        block = nn.TransformerEncoderLayer(width, 4, 4 * width, dropout=0.0, batch_first=True)
        self.blocks = nn.TransformerEncoder(block, layers, enable_nested_tensor=False)
        self.head = nn.Linear(width, 10)

    def forward(self, tokens):
        return self.head(self.blocks(self.embed(tokens)).mean(1))


def convolutions(width):
    layers, before = [], 3
    for channels in (width, 2 * width, 4 * width):
        layers += [nn.Conv2d(before, channels, 3, padding=1, bias=False),
                   nn.BatchNorm2d(channels), nn.ReLU(), nn.MaxPool2d(2)]
        before = channels
    return nn.Sequential(*layers, nn.AdaptiveAvgPool2d(1), nn.Flatten(), nn.Linear(before, 10))


NETWORKS = {  # model, rows
    "two layers": (lambda: nn.Sequential(nn.Linear(100, 16), nn.Tanh(), nn.Linear(16, 10)),
                   lambda n: torch.randn(n, 100)),
    "convolutions, 8 x 8": (lambda: convolutions(8), lambda n: torch.randn(n, 3, 8, 8)),
    "convolutions, 32 x 32": (lambda: convolutions(32), lambda n: torch.randn(n, 3, 32, 32)),
    "transformer, 32 tokens": (lambda: Transformer(128, 2),
                               lambda n: torch.randint(0, 1000, (n, 32))),
    "transformer, 64 tokens": (lambda: Transformer(256, 4),
                               lambda n: torch.randint(0, 1000, (n, 64))),
}


def loss(model, x, y):
    return cross_entropy(model(x), y, reduction="none")


def training(name, rounds, steps, n=160):
    """Train one fold model, and yield the processor time of every step in seconds."""
    torch.manual_seed(0)
    build, rows = NETWORKS[name]
    model, X, y = build(), rows(n), torch.randint(0, 10, (n,))
    optimizer = torch.optim.AdamW(model.parameters(), lr=1e-3)
    probe = StreamingProbe(loss, loss, n, steps, rounds=max(rounds, 1), h=16)
    train = torch.arange(n // 5, n)
    if rounds:
        train, _ = probe.start(0, model, optimizer)
    for _ in range(steps):
        batch = train[torch.randperm(len(train))[:16]]
        start = time.process_time()
        optimizer.zero_grad()
        loss(model, X[batch], y[batch]).mean().backward()
        if rounds:
            probe.step(batch, X[batch], y[batch])
        optimizer.step()
        yield time.process_time() - start


def measure(task):
    """The time of a step for 0, 1 and 2 rounds in turns, or the memory for one of them."""
    name, rounds = task
    torch.set_num_threads(1)
    if rounds is None:  # in turns, so that other work on the machine slows all three alike
        runs = [training(name, r, 12) for r in (0, 1, 2)]
        seconds = np.array([[[next(run) for _ in range(4)] for run in runs] for _ in range(3)])
        return np.median(seconds[1:, :, 1:], axis=(0, 2))  # the caches are warm again
    before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    list(training(name, rounds, 4))
    return (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss - before) / 1024


def main(argv=None):
    args, start = arguments(__doc__, argv), time.time()
    names = list(NETWORKS) if args.full else list(NETWORKS)[:2]
    tasks = [(name, rounds) for name in names for rounds in (None, 0, 1, 2)]
    with multiprocessing.get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        found = dict(zip(tasks, pool.map(measure, tasks, chunksize=1), strict=True))
    rows = []
    for name in names:
        seconds = found[name, None]
        for rounds in (1, 2):
            extra = seconds[rounds] / seconds[0] - 1
            rows.append({"network": name, "step_ms": 1000 * seconds[0],
                         "parameters": sum(p.numel() for p in NETWORKS[name][0]().parameters()),
                         "rounds": rounds, "extra": extra, "five_folds": 1 + 0.4 * extra,
                         "plain_mb": found[name, 0], "probe_mb": found[name, rounds]})
    show(rows, {"network": "<22s", "parameters": "10d", "step_ms": "8.1f", "rounds": "6d",
                "extra": "6.1f", "five_folds": "10.1f", "plain_mb": "8.0f", "probe_mb": "8.0f"})
    finish(args.out / "torch_cost.csv", rows, start)


if __name__ == "__main__":
    main()
