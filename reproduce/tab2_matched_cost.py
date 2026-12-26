"""Supplementary table: coverage and training cost of eleven intervals, and of two for black boxes.

Seven settings: two tanh networks on simulated data, ridge, least squares, a one-step network on
text, a network on spam, and a low-dimensional logistic regression where the usual interval is
already right. All preprocessing of text and spam is learned from the training rows of each model.
Every method is judged against its own target, and also against the risk of the model that is
trained on all rows (column ``refit``).

    python -m reproduce.tab2_matched_cost --smoke
    python -m reproduce.tab2_matched_cost --full --jobs 16 --download

``runs`` is the training cost in units of one complete five-fold cross-validation, the ordinary
one included. A round of the cross-fold reading costs two fold models in a linear setting. For a
network it costs two passes of about one training run each, and one more run to replay the stored
trajectories, whatever the number of rounds. Outer folds are reused by nested cross-validation.
"""

from __future__ import annotations

import sys
import time
import zlib
from dataclasses import dataclass, replace
from functools import lru_cache
from itertools import combinations
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import Z, arguments, finish, replicate, show  # isort: skip

import numpy as np

from cvtrace import Logistic, baselines, cv_trace, echo_bar, mu_bound
from reproduce._linear import clipped, components, deletion_table, linear_cv

K, DELETIONS = 5, 5
METHODS = (
    "conventional", "between-fold t", "Nadeau-Bengio t", "conventional x worst factor",
    "cross-fold, closed form", "cross-fold, one round", "cross-fold, two rounds",
    "five deletions per fold", "ten repeats, conventional", "nested, 1 repeat",
    "nested, 10 repeats", "echo_bar, 2 extra models", "echo_bar, 4 extra models",
)


@dataclass(frozen=True)
class Setting:
    name: str
    kind: str  # "net", "spam", "text", "linear" or "logistic"
    n: int
    d: int = 0
    width: int = 0
    steps: int = 0
    lr: float = 0.0
    penalty: float = 0.0  # per training row
    replicates: int = 0
    download: bool = False


SETTINGS = (
    Setting("network, 3 steps", "net", 200, 200, 16, 3, 4.0, replicates=5000),
    Setting("network, 20 steps", "net", 200, 200, 16, 20, 1.0, replicates=3000),
    Setting("ridge", "linear", 200, 200, penalty=0.03, replicates=3000),
    Setting("least squares", "linear", 200, 80, replicates=5000),
    Setting("text, 1 step", "text", 80, 800, 1, 1, 2.0, replicates=3000),
    Setting("spam, 100 steps", "spam", 200, 58, 32, 100, replicates=1925),
    Setting("logistic", "logistic", 400, 3, replicates=5000),
)


class Task:
    """Trains models on subsets of one data set and knows (or measures) their risks."""

    measured_on = np.inf  # number of new cases behind the risks, if they are not exact
    pass_cost = (2, 0)  # fold models per round of the reading, and once

    def losses(self, members: np.ndarray, size=None, risk=False):
        """Losses of all rows under one model per row of ``members``; the risks if asked for.

        ``size`` is the divisor of the mean training loss, by default the number of members.
        """
        raise NotImplementedError

    def reading(self, k, l) -> float:  # noqa: E741
        """The covariance between folds from one pass through each of the models ``k``, ``l``."""
        raise NotImplementedError


class LinearTask(Task):
    """Squared loss without signal, so the risk is ``1 + |w|^2``."""

    ridge = 0.0

    def __init__(self, s, rng):
        self.X = rng.standard_normal((s.n, s.d))
        self.y = rng.standard_normal(s.n)
        self.rng, self.penalty = rng, s.penalty

    def fit(self, rows, size):
        A, L = self.X[rows], rows.sum()
        if self.penalty and A.shape[1] >= L:
            system = A @ A.T + self.penalty * size * np.eye(L)
            return A.T @ np.linalg.solve(system, self.y[rows])
        system = A.T @ A + self.penalty * size * np.eye(A.shape[1])
        return np.linalg.solve(system, A.T @ self.y[rows])

    def score(self, w):
        return (self.y - self.X @ w) ** 2

    def risk(self, w):
        return 1 + w @ w

    def derivatives(self, w):
        """In the margin: two derivatives of the training loss, one of the evaluation loss."""
        error = self.X @ w - self.y
        return error, np.ones_like(error), 2 * error

    def losses(self, members, size=None, risk=False):
        fits = [self.fit(rows, rows.sum() if size is None else size) for rows in members]
        risks = np.array([self.risk(w) for w in fits]) if risk else None
        return np.array([self.score(w) for w in fits]), risks

    def reading(self, k, l):  # noqa: E741
        n = len(self.y)
        b, fold = n // K, np.arange(n) // (n // K)
        h = min(int(np.ceil(1.5 * np.sqrt(b))), b // 2)
        in_k, in_l = (f * b + self.rng.choice(b, h, replace=False) for f in (k, l))
        signs = np.zeros(n)
        signs[in_l] = self.rng.choice([-1.0, 1.0], h)

        def centre(x):
            return (x - x.mean()) * b / (b - 1)

        def solve(model, removed, right):
            keep = fold != model
            keep[removed] = False
            A = self.X[keep]
            system = (A * second[keep, None]).T @ A
            system.flat[:: len(system) + 1] += self.penalty * (n - b) + self.ridge
            return self.X @ np.linalg.solve(system, right)

        first, second, slope = self.derivatives(self.fit(fold != k, n - b))
        change = -slope * solve(k, in_l, (signs * first) @ self.X)
        change = centre(change[fold == k])
        first, second, slope = self.derivatives(self.fit(fold != l, n - b))
        weight = centre(signs[fold == l]) * slope[fold == l]
        effect = -first * solve(l, in_k, weight @ self.X[fold == l])
        return K * (K - 1) * (b / h) ** 2 / n * float(effect[in_k] @ change[in_k - k * b])


class LogisticTask(LinearTask):
    """Unpenalised logistic regression with an intercept, Brier score."""

    ridge = 1e-10

    def __init__(self, s, rng):
        self.X = np.c_[np.ones(s.n), rng.standard_normal((s.n, s.d - 1))]
        self.y = (rng.random(s.n) < _sigmoid(self.X[:, 1])).astype(float)
        self.rng, self.penalty = rng, 0.0

    def fit(self, rows, size):
        A, y, w = self.X[rows], self.y[rows], np.zeros(self.X.shape[1])
        for _ in range(8):
            p = _sigmoid(A @ w)
            w += np.linalg.solve((A * (p * (1 - p))[:, None]).T @ A + self.ridge * np.eye(len(w)),
                                 A.T @ (y - p))
        return w

    def score(self, w):
        return (_sigmoid(self.X @ w) - self.y) ** 2

    def risk(self, w):
        nodes, weight = _hermite()
        x, z = np.meshgrid(nodes, nodes)
        p, chance = _sigmoid(w[0] + w[1] * x + np.linalg.norm(w[2:]) * z), _sigmoid(x)
        return weight @ ((p - chance) ** 2 + chance * (1 - chance)) @ weight

    def derivatives(self, w):
        p = _sigmoid(self.X @ w)
        return p - self.y, p * (1 - p), 2 * (p - self.y) * p * (1 - p)


@lru_cache(maxsize=1)
def _hermite():
    nodes, weight = np.polynomial.hermite_e.hermegauss(48)
    return nodes, weight / weight.sum()


def _sigmoid(t):
    return 1 / (1 + np.exp(-t))


class NetTask(Task):
    """Simulated task; the risk is an integral over ``width + 2`` Gaussian variables."""

    pass_cost = (2, 1)

    def __init__(self, s, rng):
        import torch

        from reproduce import _networks as N

        torch.set_num_threads(1)
        self.N, self.torch = N, torch
        self.g = torch.Generator().manual_seed(int(rng.integers(2**62)))
        self.net = N.Net(s.n, s.width, s.steps, s.lr, K, s.d)
        self.data(s)
        self.init = N.start(self.net, self.g)
        self._probe = None

    def data(self, s):
        self.X, self.y = self.N.simulated(self.net, self.g)
        self.points = self.N.gaussian_points(self.net, self.g)

    def inputs(self, rows):
        """The features and the step size of the model trained on ``rows``, and new features."""
        return self.X, self.net.lr, None

    def risks(self, models, new):
        return self.N.gaussian_risks(models, self.points)

    def losses(self, members, size=None, risk=False):
        torch, N = self.torch, self.N
        losses, risks = [], []
        for part in np.array_split(members, -(-len(members) // 10)):
            inputs, rate, new = zip(*[self.inputs(rows) for rows in part], strict=True)
            X = self.X if new[0] is None else torch.stack(inputs)
            models = N.train(self.net, X, self.y, self.init, torch.as_tensor(part), size,
                             torch.tensor(rate, dtype=torch.float32))
            losses.append(N.scores(models, X, self.y))
            if risk:
                risks.append(self.risks(models, new))
        return np.concatenate(losses), np.concatenate(risks) if risk else None

    def probe(self):
        return self.N.probe(self.net, self.X, self.y, self.init, 0)

    def reading(self, k, l):  # noqa: E741
        if self._probe is None:
            self._probe = self.probe()
        return self.N.pair_reading(self._probe, k, l, self._probe.default_h(), self.g)


class TableTask(NetTask):
    """Rows of a finite pool; every model prepares its inputs from its own training rows."""

    def data(self, s):
        self.pool, labels = _pool(s.kind, s.download)
        order = self.torch.randperm(len(labels), generator=self.g).numpy()
        self.own, self.rest = order[: s.n], order[s.n :]
        self.y = self.torch.tensor(labels[self.own], dtype=self.torch.float32)
        self.target = self.torch.tensor(labels[self.rest], dtype=self.torch.float32)
        self.measured_on = len(self.rest)
        self.rows, self.new = self.pool[self.own], self.pool[self.rest]

    def prepare(self, rows, *tables):
        """Tables as the model trained on ``rows`` sees them, and its step size."""
        from reproduce._inputs import log_standardized, step_size, with_constant

        train, *out = log_standardized(self.rows[rows], self.rows[rows], *tables)
        return with_constant(*out), step_size(train)

    def inputs(self, rows):
        # Prepare the new cases only when the risk needs them.
        (own,), rate = self.prepare(rows, self.rows)
        return self._tensor(own), rate, rows

    def _tensor(self, x):
        return self.torch.tensor(x, dtype=self.torch.float32)

    def risks(self, models, members):
        out = []
        for i, rows in enumerate(members):
            (new,), _ = self.prepare(rows, self.new)
            one = [m[i : i + 1] for m in models]
            out.append(self.N.risks(one, self._tensor(new), self.target)[0])
        return np.array(out)

    def probe(self):
        n = len(self.y)
        X, rate, _ = zip(*[self.inputs(rows) for rows in _members(np.arange(n).reshape(K, -1), n)],
                         strict=True)
        return self.N.fold_probe(self.net, self.torch.stack(X, dim=1), self.y, self.init, rate, 0)


class TextTask(TableTask):
    """TF-IDF inputs: up to 800 words, with vocabulary and weights from the training rows."""

    def data(self, s):
        super().data(s)
        words = np.flatnonzero(np.bincount(self.rows.indices) >= 10)
        self.rows, self.new = (t[:, words].toarray() for t in (self.rows, self.new))
        self.step = s.lr

    def __init__(self, s, rng):
        super().__init__(s, rng)
        # Words that no model can use have zero inputs in all 800 columns; their weights are idle.
        self.init = {"W": self.init["W"][:, : self.rows.shape[1]], "v": self.torch.ones(1)}

    def prepare(self, rows, *tables):
        from reproduce._inputs import tf_idf

        return tf_idf(self.rows, rows, tables, width=self.rows.shape[1]), self.step


TASKS = {"linear": LinearTask, "logistic": LogisticTask, "net": NetTask, "spam": TableTask,
         "text": TextTask}


@lru_cache(maxsize=1)
def _pool(kind, download):
    from reproduce import datasets

    if kind == "text":
        return datasets.newsgroups_counts(download)
    data = datasets.load("spambase", download=download)
    return data.rows(np.arange(len(data))), (data.y > 0).astype(float)


def _members(folds, n):
    out = np.ones((len(folds), n), dtype=bool)
    out[np.arange(len(folds))[:, None], folds] = False
    return out


def _nested(task, parts, outer) -> tuple[float, float]:
    """Nested cross-validation on given partitions whose outer folds are already trained.

    ``parts`` has shape ``(repeats, K, b)`` and ``outer`` holds the held-out losses in this order.
    The bias correction uses the factor of the authors' software, ``1 + ((K-2)/K)^1.5``.
    """
    repeats, _, b = parts.shape
    n = K * b
    pairs = list(combinations(range(K), 2))
    members = np.array([_members(p[[i, j]].reshape(1, -1), n)[0] for p in parts for i, j in pairs])
    e = task.losses(members)[0]
    inner = np.full((repeats, K, K, b), np.nan)  # [., i, j]: rows of i, without folds i and j
    for index, (r, (i, j)) in enumerate((r, pair) for r in range(repeats) for pair in pairs):
        inner[r, i, j], inner[r, j, i] = e[index, parts[r, i]], e[index, parts[r, j]]
    values = inner[~np.isnan(inner)]
    gap = np.nanmean(inner, axis=(1, 3)) - outer.mean(axis=2)  # without fold j: inner minus outer
    error = np.mean(gap**2 - outer.var(axis=2, ddof=1) / b)
    naive = values.var(ddof=1) / n
    variance = np.clip(error * (K - 1) / K, naive, K * naive)
    center = values.mean() - (values.mean() - outer.mean()) * (1 + ((K - 2) / K) ** 1.5)
    return center, Z * np.sqrt(variance)


def _deletions(task, losses, rng, n, b):
    """``C`` from refits after deleting ``DELETIONS`` rows per fold."""
    members, keys = [], []
    for source in range(K):
        rows = source * b + rng.choice(b, DELETIONS, replace=False)
        for k in range(K):
            if k != source:
                for j in rows:
                    row = np.ones(n, dtype=bool)
                    row[k * b : (k + 1) * b] = False
                    row[j] = False
                    members.append(row)
                    keys.append((k, source, j))
    e = task.losses(np.array(members), size=n - b)[0]
    centred = {}
    for (k, source, j), after in zip(keys, e, strict=True):
        test = slice(k * b, (k + 1) * b)
        change = losses[test] - after[test]
        centred.setdefault((k, source), {})[j] = (change - change.mean()) * b / (b - 1)
    total = 0.0
    for (k, source), effect in centred.items():
        back = centred[source, k]
        total += sum(effect[j][i - k * b] * back[i][j - source * b] for j in effect for i in back)
    return total * (b / DELETIONS) ** 2 / n


def one(s: Setting, rng) -> np.ndarray:
    """(method, [estimate, half width, target, risk of the model on all rows, runs])"""
    n, b = s.n, s.n // K
    task = TASKS[s.kind](s, rng)
    out = np.full((len(METHODS), 5), np.nan)
    folds = np.arange(n).reshape(K, b)

    parts = np.concatenate([folds] + [rng.permutation(n).reshape(K, b) for _ in range(9)])
    table, risks = task.losses(_members(parts, n), risk=True)
    repeated = table[np.arange(len(parts))[:, None], parts]
    grid = repeated[:K]
    losses, estimate, risk = grid.ravel(), grid.mean(), risks[:K].mean()
    whole = task.losses(np.ones((1, n), dtype=bool), risk=True)[1][0]
    D = grid.var(axis=1, ddof=1).mean()
    noise = Z**2 * D / task.measured_on  # the same allowance for every method

    def put(name, half, center=estimate, target=risk, runs=1.0):
        half = np.sqrt(half**2 + noise)
        out[METHODS.index(name)] = center, half, target, whole, runs

    usual = Z * np.sqrt(D / n)
    put("conventional", usual)
    put("between-fold t", baselines.naive_fold_t(grid).half_width)
    put("Nadeau-Bengio t", baselines.nadeau_bengio_t(grid).half_width)
    put("conventional x worst factor", usual * np.sqrt(1 + mu_bound(K, b)))

    if s.kind == "linear":
        cv = linear_cv(task.y, K, s.penalty * (n - b), X=task.X)
        deleted = deletion_table(cv)
        C = components(losses, deleted, K)[1]
        put("cross-fold, closed form", Z * np.sqrt(clipped(D, C, n, K) / n))
    elif s.kind == "logistic":
        # A negligible penalty; the package has no unpenalised logistic regression.
        r = cv_trace(Logistic(1e-8), task.X, task.y, K=K)
        put("cross-fold, closed form", Z * np.sqrt(r.variance() / n), center=r.estimate)
    readings = [task.reading(0, 1), task.reading(1, 0)]
    for rounds, name in ((1, "cross-fold, one round"), (2, "cross-fold, two rounds")):
        each, once = task.pass_cost
        put(name, Z * np.sqrt(clipped(D, np.mean(readings[:rounds]), n, K) / n),
            runs=1 + (each * rounds + once) / K)

    C = _deletions(task, losses, rng, n, b)  # a linear model reads the same numbers from its table
    put("five deletions per fold", Z * np.sqrt(clipped(D, C, n, K) / n),
        runs=1 if s.kind == "linear" else 1 + (K - 1) * DELETIONS)

    put("ten repeats, conventional", Z * np.sqrt(repeated.var(axis=1, ddof=1).mean() / n),
        center=repeated.mean(), target=risks.mean(), runs=10)
    for name, repeats in (("nested, 1 repeat", 1), ("nested, 10 repeats", 10)):
        center, half = _nested(task, parts[: repeats * K].reshape(repeats, K, b),
                               repeated[: repeats * K].reshape(repeats, K, b))
        put(name, half, center=center, target=whole, runs=repeats * (1 + (K - 2) / 2))

    def fit(weight):
        return task.losses(weight[None] > 0)[0][0]

    for name, rounds in (("echo_bar, 2 extra models", 1), ("echo_bar, 4 extra models", 2)):
        bar = echo_bar(fit, np.arange(n) // b, rounds=rounds, seed=int(rng.integers(2**31)))
        put(name, bar["half"], runs=1 + 2 * rounds / K)
    return out


def summarize(s: Setting, x: np.ndarray) -> list[dict]:
    rows = []
    for i, name in enumerate(METHODS):
        center, half, target, whole, runs = x[:, i].T
        if np.isnan(half).all():
            continue
        p = np.mean(np.abs(center - target) <= half)
        rows.append({"setting": s.name, "method": name, "runs": runs.mean(), "replicates": len(x),
                     "coverage": p, "mcse": np.sqrt(p * (1 - p) / len(x)),
                     "width": half.mean() / (Z * np.sqrt(np.mean((center - target) ** 2))),
                     "refit": np.mean(np.abs(center - whole) <= half)})
    return rows


def average(rows: list[dict]) -> list[dict]:
    """Mean over the settings in which the usual interval under-covers (all but the logistic)."""
    out = []
    for name in METHODS:
        part = [r for r in rows if r["method"] == name and r["setting"] != "logistic"]
        if part:
            mean = {column: np.mean([r[column] for r in part])
                    for column in ("runs", "coverage", "width", "refit")}
            out.append({"setting": f"mean of {len(part)}", "method": name, **mean,
                        "mcse": np.sqrt(sum(r["mcse"] ** 2 for r in part)) / len(part),
                        "lowest": min(r["coverage"] for r in part)})
    return out


def main(argv=None) -> int:
    def options(parser):
        parser.add_argument("--settings", nargs="+", choices=[s.name for s in SETTINGS])
        parser.add_argument("--download", action="store_true", help="fetch missing data sets")

    args, start = arguments(__doc__, argv, options), time.time()
    chosen = [s for s in SETTINGS if args.settings is None or s.name in args.settings]
    if args.smoke and args.settings is None:
        chosen = [s for s in chosen if s.name in ("network, 3 steps", "least squares", "logistic")]
    rows, failures = [], 0
    for s in chosen:
        s = replace(s, download=args.download)
        smoke = 12 if s.kind not in ("linear", "logistic") else 40
        count = args.replicates or (smoke if args.smoke else s.replicates)
        try:
            x = replicate(one, s, args.seed + zlib.crc32(s.name.encode()), count, args.jobs)
        except (OSError, RuntimeError) as error:
            failures += 1
            print(f"FAILED {s.name}: {type(error).__name__}: {error}", file=sys.stderr)
            continue
        rows += summarize(s, x)
    rows += average(rows)
    show(rows, {"setting": "<17s", "method": "<27s", "runs": "5.1f", "coverage": "8.3f",
                "mcse": "6.3f", "lowest": "6.3f", "width": "5.2f", "refit": "6.3f"})
    if rows:
        finish(args.out / "tab2_matched_cost.csv", rows, start)
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
