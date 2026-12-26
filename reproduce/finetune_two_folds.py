"""Fine-tuning a small BERT on a few hundred sentences: error bars from one pair of folds.

Three epochs of Adam with batches of 16 and a warm-up, five folds, Brier score. The covariance
between folds is read from folds 1 and 2 with two rounds, or from all ten pairs. Every model starts
from the raw text; nothing is fitted to the pool.

The interval is about the average risk of the five fold models. Two columns report how often it
also covers the risk of one model trained on all rows. ``same_steps`` trains it for the number of
steps of a fold model, ``same_epochs`` for the same number of passes over its larger data.

    python -m reproduce.finetune_two_folds --smoke
    python -m reproduce.finetune_two_folds --full --replicates 200

``--full`` is meant for a GPU. It needs ``pip install transformers datasets`` and downloads the
model and both corpora. ``--smoke`` trains a very small transformer from random weights on
simulated tokens, so it tests the code and not the claim.
"""

from __future__ import annotations

import hashlib
import math
import sys
import time
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import Z, arguments, coverage, finish, show  # isort: skip

import numpy as np
import torch
from torch.func import functional_call

import cvtrace as cv
from cvtrace.cvprobe import CVProbe, adam
from reproduce._networks import pair_reading
from reproduce.suite_96cells_and_probes import t_interval

MODEL = "google/bert_uncased_L-4_H-512_A-8"
REVISION = "606e4d55252882ac25ba1f1d1a182075830f5a90"
WEIGHTS_SHA256 = "a8c37082c47a788354dffd42a26fd83f81bde8bb3010b68b30b4d9506e3b7c28"
K, EPOCHS, BATCH, LENGTH, NEW = 5, 3, 16, 64, 5000


@dataclass(frozen=True)
class Setting:
    data: str
    n: int
    lr: float
    trained: str = "all"  # "last": last layer, pooler and classifier only


SETTINGS = (Setting("sst2", 200, 1e-4), Setting("sst2", 200, 2e-5), Setting("ag_news", 200, 5e-5),
            Setting("sst2", 500, 1e-4), Setting("sst2", 200, 1e-4, "last"))


class Small(torch.nn.Module):
    """One attention layer, for the smoke test."""

    def __init__(self, tokens=50, d=16, classes=2):
        super().__init__()
        self.embed = torch.nn.Embedding(tokens, d)
        self.query, self.key, self.value = (torch.nn.Linear(d, d) for _ in range(3))
        self.norm = torch.nn.LayerNorm(d)
        self.classifier = torch.nn.Linear(d, classes)

    def forward(self, x):
        e = self.embed(x)
        weight = torch.softmax(self.query(e) @ self.key(e).mT / e.shape[-1] ** 0.5, dim=-1)
        return self.classifier(self.norm(e + weight @ self.value(e)).mean(dim=-2))


@lru_cache(maxsize=1)
def _weights():
    """Pretrained weights. The published file is a pickle, so it is read only if its hash agrees."""
    from huggingface_hub import hf_hub_download

    path = hf_hub_download(MODEL, "pytorch_model.bin", revision=REVISION)
    if hashlib.sha256(Path(path).read_bytes()).hexdigest() != WEIGHTS_SHA256:
        raise RuntimeError(f"{path} does not have the registered SHA-256")
    state = torch.load(path, map_location="cpu", weights_only=False)
    names = {k: k.replace("LayerNorm.gamma", "LayerNorm.weight").replace(
        "LayerNorm.beta", "LayerNorm.bias") for k in state}
    return {names[k]: v for k, v in state.items() if k.startswith("bert.")}


class Bert(torch.nn.Module):
    def __init__(self, classes):
        super().__init__()
        from transformers import BertConfig, BertForSequenceClassification

        config = BertConfig.from_pretrained(MODEL, revision=REVISION, num_labels=classes,
                                            attn_implementation="eager")
        self.model = BertForSequenceClassification(config)
        missing = self.model.load_state_dict(_weights(), strict=False).missing_keys
        if any(not k.startswith("classifier.") for k in missing):
            raise RuntimeError(f"weights missing from {MODEL}: {missing}")

    def forward(self, x):  # token 0 is padding
        return self.model(input_ids=x, attention_mask=(x > 0).long()).logits


@lru_cache(maxsize=2)
def corpus(name):
    """Token table, labels and number of classes; the training split is the population."""
    if name == "simulated":
        g = torch.Generator().manual_seed(921)
        x = torch.randint(1, 50, (4000, 8), generator=g)
        score = (x < 10).sum(dim=1) - 1.5
        return x, (torch.rand(4000, generator=g) < torch.sigmoid(2 * score)).long(), 2
    from datasets import load_dataset
    from transformers import AutoTokenizer

    source = ("nyu-mll/glue", "sst2") if name == "sst2" else ("fancyzhx/ag_news",)
    data = load_dataset(*source)
    column = "sentence" if name == "sst2" else "text"
    encode = AutoTokenizer.from_pretrained(MODEL, revision=REVISION)
    x = encode(list(data["train"][column]), padding="max_length", truncation=True,
               max_length=LENGTH, return_tensors="pt")["input_ids"]
    y = torch.tensor(data["train"]["label"])
    return x, y, int(y.max()) + 1


def rate(peak, steps):
    """Linear warm-up over a tenth of the steps, then linear decay."""
    warm = max(1, round(0.1 * steps))
    return lambda t: peak * min((t + 1) / warm, (steps - t) / max(1, steps - warm))


def refit_on_all(params, loss, X, y, peak, steps, g) -> dict:
    """One model trained on every row, with batches drawn as for the fold models."""
    optimizer = adam(rate(peak, steps))
    params, state = dict(params), optimizer.init(params)
    batches = []
    while len(batches) < steps:
        batches += torch.randperm(len(y), generator=g).split(BATCH)
    for t, rows in enumerate(batches[:steps]):
        rows = rows.to(X.device)
        leaves = {k: v.clone().requires_grad_() for k, v in params.items()}
        value = loss(leaves, X[rows], y[rows]).mean()
        grads = dict(zip(leaves, torch.autograd.grad(value, list(leaves.values())), strict=True))
        params, state = optimizer.update(params, state, grads, t)
    return params


def one(s: Setting, seed: int, device) -> list[float]:
    """Estimate, risk, D, evaluation noise, two readings of one pair, two of all pairs, and the
    risk of the model on all rows with its noise, for the same steps and for the same epochs."""
    tokens, labels, classes = corpus(s.data)
    g = torch.Generator().manual_seed(seed)
    order = torch.randperm(len(labels), generator=g)
    sample, new = order[: s.n], order[s.n : s.n + NEW]
    X, y = tokens[sample].to(device), labels[sample].to(device)
    torch.manual_seed(seed)  # initial values of the classification head
    net = (Small(classes=classes) if s.data == "simulated" else Bert(classes)).to(device).eval()
    everything = {k: v.detach() for k, v in net.named_parameters()}
    last = ("layer.3.", "pooler", "classifier")
    chosen = {k: v for k, v in everything.items()
              if s.trained == "all" or any(part in k for part in last)}
    fixed = {k: v for k, v in everything.items() if k not in chosen}

    def logits(p, x):
        return functional_call(net, {**fixed, **p}, (x,))

    def loss(p, x, y):
        return torch.nn.functional.cross_entropy(logits(p, x), y, reduction="none")

    def brier(p, x, y):
        target = torch.nn.functional.one_hot(y, classes)
        return ((torch.softmax(logits(p, x), dim=-1) - target) ** 2).sum(dim=-1) / 2

    b, L = s.n // K, s.n - s.n // K
    per_epoch = math.ceil(L / BATCH)
    steps = EPOCHS * per_epoch
    rows = torch.arange(s.n)
    schedule = [torch.stack([rows[rows // b != k][torch.randperm(L, generator=g)]
                             for _ in range(EPOCHS)]) for k in range(K)]

    def batches(k, t):
        epoch, part = divmod(t, per_epoch)
        chosen = schedule[k][epoch, part * BATCH : (part + 1) * BATCH].to(device)
        return chosen, torch.full((len(chosen),), 1 / len(chosen), device=device)

    probe = CVProbe(chosen, loss, brier, adam(rate(s.lr, steps)), X, y, steps, K, batches=batches,
                    exchangeable=True, chunk=128, store_every=6, seed=seed)
    h = probe.default_h()
    pair = [pair_reading(probe, *folds, h, g) for folds in ((0, 1), (1, 0))]
    every = [float(sum(probe.cross_term(h=h, rounds=1))) for _ in range(2)]

    @torch.no_grad()
    def evaluate(p):
        return torch.cat([brier(p, tokens[part].to(device), labels[part].to(device))
                          for part in new.split(256)]).double()

    table = torch.stack([evaluate(probe.refit(k)) for k in range(K)])
    losses = probe.losses.double()
    noise = s.n * float(table.mean(dim=0).var()) / len(new)
    whole = []
    for length in (steps, EPOCHS * math.ceil(s.n / BATCH)):
        risk = evaluate(refit_on_all(chosen, loss, X, y, s.lr, length, g))
        whole += [float(risk.mean()), s.n * float(risk.var()) / len(new)]
    return [float(losses.mean()), float(table.mean()), float(losses.var(dim=1).mean()), noise,
            *pair, *every, *whole]


def main(argv=None) -> int:
    args, start = arguments(__doc__, argv), time.time()
    torch.set_num_threads(1)
    device = torch.device("cuda" if args.full and torch.cuda.is_available() else "cpu")
    settings = [Setting("simulated", 100, 0.01)] if args.smoke else SETTINGS
    count, rows = args.replicates or (2 if args.smoke else 400), []
    for s in settings:
        x = np.array([one(s, args.seed + r, device) for r in range(count)])
        estimate, risk, D, noise = x.T[:4]
        cap = cv.mu_bound(K, s.n // K)
        halves = {"usual": Z * np.sqrt(D / s.n)}
        for name, columns in (("pair", x[:, 4:6]), ("all", x[:, 6:8])):
            halves[name] = np.array([t_interval(d, r, cap, s.n)
                                     for d, r in zip(D, columns, strict=True)])
        row = {"data": s.data, "n": s.n, "lr": s.lr, "trained": s.trained, "replicates": count,
               "brier": estimate.mean(), "noise_share": (noise / D).mean()}
        for name, half in halves.items():
            row[f"coverage_{name}"], row[f"mcse_{name}"] = coverage(estimate, risk, half)
            row[f"width_{name}"] = 2 * half.mean()
        for name, (target, extra) in (("same_steps", x[:, 8:10].T), ("same_epochs", x[:, 10:].T)):
            half = np.sqrt(halves["pair"] ** 2 + Z**2 * extra / s.n)
            row[f"refit_{name}"], row[f"mcse_refit_{name}"] = coverage(estimate, target, half)
        rows.append(row)
    show(rows, {"data": "<9s", "n": "4d", "lr": "7.0e", "trained": "<4s", "replicates": "4d",
                "brier": "6.3f", "coverage_usual": "6.3f", "coverage_pair": "6.3f",
                "coverage_all": "6.3f", "refit_same_steps": "6.3f",
                "refit_same_epochs": "6.3f", "width_usual": "6.3f", "width_pair": "6.3f",
                "width_all": "6.3f"})
    finish(args.out / "finetune_two_folds.csv", rows, start)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
