"""The 96-cell suite on public data, the two-fold reading, and the leaderboard of networks.

``deployed``     Coverage for two targets: the average risk of the K fold models, and the risk of
                 the one model trained on all n cases. Seven learners on 19 tables. A penalty that
                 is tuned is tuned inside every training set. Cells with a high ratio of effective
                 parameters are marked.
``networks``     The covariance between folds read from one pair of folds, against all ten pairs.
``leaderboard``  Eight ways to train a network, recorded separately and compared in 28 pairs, one
                 at a time and all together (Bonferroni).

Networks on public tables standardise their inputs, and choose their step size, with the training
rows of each fold.

    python -m reproduce.suite_96cells_and_probes --smoke
    python -m reproduce.suite_96cells_and_probes --full --part deployed --jobs 16 --download

``--smoke`` uses simulated data only, so it runs offline.
"""

from __future__ import annotations

import itertools
import sys
import time
import zlib
from dataclasses import dataclass, replace
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import Z, arguments, coverage, finish, replicate, show  # isort: skip

import numpy as np

import cvtrace as cv
from reproduce._linear import components
from reproduce.simulation import Cell, Pool, held_out, make_model, mean_losses, run_cell

PARTS = ("deployed", "networks", "leaderboard")


# ------------------------------------------------------------------- fold models and final model
GRID = (0.01, 0.1, 0.5)
INTERCEPT = ("adult", "bank_marketing", "taiwan_credit", "taiwan_credit_rare")  # unbalanced
CLIPPED = ("blog_feedback", "higgs_quadratic")
FIRST = {  # learners by table, for the first 57 cells
    "higgs": ((100, 250), "ridge grid elastic logistic net"),
    "superconductivity": ((150, 300), "ridge grid elastic lasso"),
    "taiwan_credit": ((250, 500), "logistic"),
    "communities_crime": ((60, 100, 200), "ridge grid elastic lasso"),
    "crop_mapping": ((100, 200), "ridge grid elastic logistic net"),
    "higgs_quadratic": ((250,), "ridge grid elastic logistic net"),
    "blog_feedback": ((250, 500), "ridge grid"),
    "taiwan_credit_rare": ((250, 500), "logistic"),
    "bank_marketing": ((200, 400), "logistic"),
    "adult": ((200, 400), "logistic"),
}
SECOND = {  # the other 39 cells
    "gisette": ((200, 500), "ridge logistic elastic:.16"),
    "flight_delays": ((250, 700), "ridge logistic zero_one"),
    "cifar100_vit": ((250, 500), "ridge"),
    "crop_mapping_flipped": ((50, 100), "logistic elastic:.06"),
    "newsgroups_embedding": ((250, 500), "ridge logistic elastic:.06"),
    "spambase": ((150, 300), "ridge logistic"),
    "magic_quadratic": ((150, 300), "ridge logistic"),
    "magic": ((150, 300), "ridge logistic"),
    "colon": ((60,), "ridge"),
}
TEN_FOLDS = {
    "communities_crime": ((100, 200), "ridge"), "bank_marketing": ((200, 400), "logistic"),
    "taiwan_credit": ((250, 500), "logistic"), "taiwan_credit_rare": ((250, 500), "logistic"),
    "adult": ((200, 400), "logistic"), "blog_feedback": ((250, 500), "ridge"),
    "higgs": ((100, 250), "ridge logistic"), "higgs_quadratic": ((250,), "ridge logistic"),
    "spambase": ((150, 300), "ridge logistic"), "magic": ((150, 300), "ridge logistic"),
    "crop_mapping": ((100, 200), "ridge logistic"), "superconductivity": ((150, 300), "ridge"),
}
NAMES = {"ridge": "ridge", "grid": "grid_ridge", "elastic": "elastic_net", "lasso": "lasso",
         "logistic": "logistic_brier", "zero_one": "logistic_zero_one", "net": "one_step_net"}


def deployed_cells() -> list[Cell]:
    cells = []
    for table, K in ((FIRST, 5), (SECOND, 5), (TEN_FOLDS, 10)):
        for data, (sizes, learners) in table.items():
            for n, learner in itertools.product(sizes, learners.split()):
                name, _, ratio = learner.partition(":")
                cells.append(Cell(data, NAMES[name], n, K, clip=4 if data in CLIPPED else None,
                                  l1_ratio=float(ratio or 0.08), preprocess="pool"))
    return cells


def effective_parameters(model, X) -> float:
    """Trace of the smoothing matrix of ridge regression, NaN for other learners."""
    if not isinstance(model, cv.Ridge):
        return np.nan
    s = np.linalg.eigvalsh(X @ X.T).clip(0)
    return float((s / (s + model.lam * len(X))).sum())


def tuned_ridge(X, y, folds, grid=GRID):
    """Ridge regression whose penalty is chosen by cross-validation inside every training set.

    The inner folds are the other ``K - 1`` outer folds.  Returns the losses, the change of every
    loss when a training row is deleted, with the choice repeated, and the chosen penalties.
    Deleted rows keep their place in the divisor of the penalty.
    """
    n, gram, rows = len(y), X @ X.T, np.arange(len(y))
    K = len(folds)

    def fits(test):
        """Losses of ``test``, per penalty: all rows kept, and without each training row."""
        train = np.setdiff1d(rows, test)
        inside, cross = gram[np.ix_(train, train)], gram[np.ix_(test, train)]
        now, after = [], []
        for penalty in grid:
            inverse = np.linalg.inv(inside + penalty * len(train) * np.eye(len(train)))
            dual = inverse @ y[train]
            error = y[test] - cross @ dual
            now.append(error**2)
            after.append((error[:, None] + cross @ inverse * (dual / np.diag(inverse))) ** 2)
        return train, np.array(now), np.array(after)

    # inner[k, g]: validation loss inside the training set of fold k, in total and without a row.
    whole = np.zeros((K, len(grid)))
    without = np.zeros((K, len(grid), n))
    for i, j in itertools.combinations(range(K), 2):
        train, now, after = fits(np.r_[folds[i], folds[j]])
        b = len(folds[i])
        for k, valid, part in ((i, j, slice(b, None)), (j, i, slice(0, b))):
            total = now[:, part].sum(axis=1)
            whole[k] += total
            without[k][:, train] += after[:, part].sum(axis=1)
            without[k][:, folds[valid]] += total[:, None] - now[:, part]
    losses, table = np.empty(n), np.zeros((n, n))
    chosen = whole.argmin(axis=1)
    outer = np.zeros(len(grid))
    for k, test in enumerate(folds):
        train, now, after = fits(test)
        outer += now.sum(axis=1)
        losses[test] = now[chosen[k]]
        again = without[k][:, train].argmin(axis=0)
        table[np.ix_(test, train)] = losses[test][:, None] - after[again, :, rows[: len(train)]].T
    return losses, table, [grid[c] for c in chosen], grid[int(outer.argmin())]


def deployed(pool, cell, index, seed, options):
    """Estimate, both risks, D, V, evaluation noise, effective parameters, gap."""
    rng = cell.stream(seed, index, "sample")
    sample = rng.choice(len(pool), cell.n, replace=False)
    rest = held_out(cell.stream(seed, index, "heldout"), len(pool), sample, None)
    X, y = pool.rows(sample), pool.y[sample]
    if cell.dataset == "colon":  # 62 cases: a linear response with noise, scored on every case
        y, rest = y + rng.normal(size=cell.n), np.arange(len(pool))
    model = make_model(cell, pool.d, cell.stream(seed, index, "model"))
    folds = cv.fold_indices(cell.n, cell.K)
    if cell.model == "grid_ridge":
        losses, table, penalties, final = tuned_ridge(X, y, folds)
        estimate, (D, C) = losses.mean(), components(losses, table, cell.K)
        fits = [cv.Ridge(p).fit(np.delete(X, f, axis=0), np.delete(y, f))
                for p, f in zip(penalties, folds, strict=True)]
        model = cv.Ridge(final)
    else:
        result = cv.cv_trace(model, X, y, folds=folds, seed=0, keep_fits=True)
        estimate, D, C, fits = result.estimate, result.D, result.C, result.fits
    final = model.fit(X, y)
    simulated = cell.dataset == "colon"  # the risks are exact up to the noise of a new response
    fold, whole = mean_losses(fits, pool, rest).risks.mean(), mean_losses([final], pool, rest).risks
    noise = 0.0 if simulated else D * cell.n / len(rest)
    V = cv.clip_variance(D, C, cell.K, cell.n // cell.K)
    gap = np.sqrt(cell.n / V) * (estimate - final.losses(X, y).mean()) / (2 * (cell.K - 1))
    return [estimate, fold + simulated, whole[0] + simulated, D, V, noise,
            effective_parameters(model, X) / cell.n, gap]


class Centred(Pool):
    """Pool with a constant column for an intercept, or with the simulated response of Colon."""

    def __init__(self, data, cell):
        super().__init__(data, cell)
        if cell.dataset == "colon":
            X = self.rows(np.arange(len(self.y)))
            y = X @ np.random.default_rng(921).normal(size=self.d) / np.sqrt(self.d)
            self.y = (y - y.mean()) / y.std()
        self.d += self.constant

    @property
    def constant(self) -> bool:
        return self.cell.dataset in INTERCEPT and self.cell.model.startswith("logistic")

    def rows(self, index):
        X = super().rows(index)
        return np.c_[X, np.full(len(X), 4.0)] if self.constant else X


def _deployed(pool, cell, index, seed, options):
    if not isinstance(pool, Centred):
        pool = _centred(pool.data, cell)
    return deployed(pool, cell, index, seed, options)


_POOLS: dict = {}


def _centred(data, cell):
    key = (id(data), cell)
    if key not in _POOLS:
        _POOLS.clear()
        _POOLS[key] = Centred(data, cell)
    return _POOLS[key]


def _simulated_deployed(setting, rng):
    """Same measurement for Gaussian features; a new pool of cases for every data set."""
    from reproduce.datasets import Dataset

    model, n, K = setting
    X = rng.standard_normal((n + 4000, 40))
    y = np.where(rng.random(len(X)) < 1 / (1 + np.exp(-2 * X[:, 0])), 1.0, -1.0)
    cell = Cell("simulated", model, n, K, preprocess="pool")
    pool = Pool(Dataset("simulated", X, y, "classification"), cell)
    return deployed(pool, cell, int(rng.integers(2**31)), 0, {})


def summarize_deployed(cell, x) -> dict:
    estimate, folds, whole, D, V, noise, share, gap = np.asarray(x, float).T
    row = {"data": cell.dataset, "model": cell.model, "n": cell.n, "K": cell.K,
           "replicates": len(x), "risk": estimate.mean(), "parameters_per_case": share.mean(),
           "gap": np.median(gap)}
    # Few parameters per case, or, where these are not defined, a small gap to the training error.
    known = np.isfinite(row["parameters_per_case"])
    safe = row["parameters_per_case"] <= 0.3 if known else row["gap"] <= 0.41
    row["final_model"] = "yes" if safe else "check"
    for name, target in (("folds", folds), ("final", whole)):
        for method, variance in (("usual", D), ("cvtrace", V)):
            half = Z * np.sqrt((variance + noise) / cell.n)
            row[f"{method}_{name}"], row[f"mcse_{method}_{name}"] = coverage(estimate, target, half)
    return row


def report_deployed(rows: list[dict]) -> None:
    """Means over the five-fold cells, and the cells where the final model loses two points."""
    five = [r for r in rows if r["K"] == 5]
    if not five:
        return
    print("\nmean coverage of the five-fold cells")
    for name in ("cvtrace_folds", "cvtrace_final", "usual_final"):
        print(f"{name:14s} {np.mean([r[name] for r in five]):.3f}")
    for r in five:
        if r["cvtrace_folds"] - r["cvtrace_final"] > 0.02:
            print(f"lower for the final model: {r['data']}, {r['model']}, n = {r['n']}: "
                  f"{r['cvtrace_folds']:.3f} to {r['cvtrace_final']:.3f}, "
                  f"condition: {r['final_model']}")


def run_deployed(args) -> tuple[list[dict], int]:
    rows, failures = [], 0
    if args.smoke:
        count = args.replicates or 15
        for model, n, K in (("ridge", 100, 5), ("grid_ridge", 100, 5), ("elastic_net", 100, 5),
                            ("logistic_brier", 100, 5), ("ridge", 100, 10)):
            x = replicate(_simulated_deployed, (model, n, K), args.seed, count, args.jobs)
            rows.append(summarize_deployed(Cell("simulated", model, n, K), x))
    else:
        for cell in deployed_cells():
            count = args.replicates or (5000 if cell.K == 5 else 1000)
            try:
                x = run_cell(_deployed, cell, count, args.seed, args.jobs,
                             args.out / "deployed", args.download)
            except (OSError, RuntimeError, ValueError) as error:
                failures += 1
                print(f"FAILED {cell.key}: {type(error).__name__}: {error}", file=sys.stderr)
                continue
            rows.append(summarize_deployed(cell, x))
            print(f"done {cell.key}", flush=True)
    show(rows, {"data": "<21s", "model": "<17s", "n": "4d", "K": "3d", "usual_folds": "6.3f",
                "cvtrace_folds": "6.3f", "usual_final": "6.3f", "cvtrace_final": "6.3f",
                "parameters_per_case": "5.2f", "gap": "5.2f", "final_model": "<11s"})
    if not args.smoke:
        report_deployed(rows)
    return rows, failures


# --------------------------------------------------------------------- one pair against all pairs
def t_interval(D, readings, cap, n):
    """Half-width from repeated readings of ``C``, with a t quantile for their disagreement."""
    from scipy.stats import t

    readings = np.asarray(readings, float)
    V = D + min(max(readings.mean(), 0.0), cap * D)
    spread = max(readings.var(ddof=1) / len(readings), 1e-300)
    quantile = t.ppf(0.975, np.clip(2 * V**2 / spread, 0.5, 1e6))
    widest = max(Z * np.sqrt(V), Z * np.sqrt((1 + cap) * D))
    return min(quantile * np.sqrt(V), widest) / np.sqrt(n)


def one_pair(net, rng) -> list[float]:
    """Estimate, risk, D, two readings from folds 1 and 2, two readings from all pairs."""
    import torch

    from reproduce import _networks as N

    torch.set_num_threads(1)
    g = torch.Generator().manual_seed(int(rng.integers(2**62)))
    X, y = N.simulated(net, g)
    start = N.start(net, g)
    probe = N.probe(net, X, y, start, int(rng.integers(2**31)))
    h = probe.default_h()
    pair = [N.pair_reading(probe, *order, h, g) for order in ((0, 1), (1, 0))]
    every = [float(sum(probe.cross_term(h=h, rounds=1))) for _ in range(2)]
    rows = torch.arange(net.n).reshape(net.K, -1)
    members = torch.ones(net.K, net.n, dtype=torch.bool)
    for k in range(net.K):
        members[k, rows[k]] = False
    models = N.train(net, X, y, start, members)
    risk = N.gaussian_risks(models, N.gaussian_points(net, g)).mean()
    losses = probe.losses.double()
    return [float(losses.mean()), risk, float(losses.var(dim=1).mean()), *pair, *every]


@dataclass(frozen=True)
class TableCell:
    data: str
    n: int
    layers: tuple[int, ...]
    score: str = "error"  # Brier score, or half the squared error for communities_crime
    steps: int = 100
    K: int = 5
    download: bool = False


def table_cells() -> list[TableCell]:
    """The settings on public tables; every network has layers of one width."""
    one, two = (32,), (32, 32)
    cells = [TableCell("taiwan_credit", n, w) for w in (one, two) for n in (1600, 400)]
    cells += [TableCell("communities_crime", n, w) for w in (one, two) for n in (200, 400, 800)]
    for data in ("crop_mapping", "spambase"):
        cells += [TableCell(data, n, w) for w in (one, two) for n in (1600, 200, 400)]
        cells += [TableCell(data, 400, w) for w in ((64,), (64, 64))]
        cells.append(TableCell(data, 400, two, "zero_one"))
    cells += [TableCell("spambase", 400, one, "zero_one"), TableCell("mnist", 400, two),
              TableCell("taiwan_credit", 400, two, "zero_one")]
    return cells


def one_table_pair(cell: TableCell, rng) -> list[float]:
    """As :func:`one_pair`, for a network on a public table."""
    import torch

    from reproduce import _networks as N
    from reproduce._table_networks import Entry, FoldedTable

    torch.set_num_threads(1)
    table = FoldedTable(cell.data, cell.n, cell.K, rng, cell.download)
    entry = Entry(cell.layers, cell.steps)
    start = table.start(entry, int(rng.integers(2**31)))
    probe = table.probe(entry, start, cell.score, int(rng.integers(2**31)))
    g = torch.Generator().manual_seed(int(rng.integers(2**62)))
    h = probe.default_h()
    pair = [N.pair_reading(probe, *order, h, g) for order in ((0, 1), (1, 0))]
    every = [float(sum(probe.cross_term(h=h, rounds=1))) for _ in range(2)]
    risk = table.risks(entry, [probe.refit(k) for k in range(cell.K)])[cell.score == "zero_one"]
    losses = probe.losses.double()
    return [float(losses.mean()), risk, float(losses.var(dim=1).mean()), *pair, *every]


def run_networks(args) -> tuple[list[dict], int]:
    from reproduce._networks import Net

    if args.smoke:
        cells = [Net(200, 16, 3, 4.0), TableCell("simulated", 100, (16,), steps=10)]
    else:
        cells = [Net(n, w, steps, lr, 5, d) for (n, d), w, (steps, lr) in itertools.product(
            ((200, 200), (800, 200), (200, 50)), (16, 64), ((3, 4.0), (20, 2.0), (100, 1.0)))]
        cells += [replace(c, download=args.download) for c in table_cells()]
    rows, failures = [], 0
    for cell in cells:
        simulated = isinstance(cell, Net)
        name = repr(cell if simulated else replace(cell, download=False))
        count = args.replicates or (10 if args.smoke else 2000 if simulated else 120)
        try:
            x = replicate(one_pair if simulated else one_table_pair, cell,
                          args.seed + zlib.crc32(name.encode()), count, args.jobs)
        except (OSError, RuntimeError) as error:
            failures += 1
            print(f"FAILED {name}: {type(error).__name__}: {error}", file=sys.stderr)
            continue
        estimate, risk, D = x.T[:3]
        cap = cv.mu_bound(cell.K, cell.n // cell.K)
        row = {"data": "gaussian" if simulated else cell.data, "n": cell.n,
               "layers": str(cell.width) if simulated else "-".join(map(str, cell.layers)),
               "d": cell.d if simulated else None, "steps": cell.steps, "K": cell.K,
               "loss": "error" if simulated else cell.score,
               "replicates": count, "ratio_pair": x[:, 3:5].mean() / D.mean(),
               "ratio_all": x[:, 5:7].mean() / D.mean()}
        halves = {"usual": Z * np.sqrt(D / cell.n)}
        for name, columns in (("pair", x[:, 3:5]), ("all", x[:, 5:7])):
            halves[name] = np.array([t_interval(d, r, cap, cell.n)
                                     for d, r in zip(D, columns, strict=True)])
        for name, half in halves.items():
            row[f"coverage_{name}"], row[f"mcse_{name}"] = coverage(estimate, risk, half)
        rows.append(row)
    show(rows, {"data": "<17s", "n": "4d", "layers": "<6s", "steps": "4d", "loss": "<8s",
                "ratio_pair": "6.2f", "ratio_all": "6.2f", "coverage_usual": "6.3f",
                "coverage_pair": "6.3f", "coverage_all": "6.3f", "mcse_pair": "6.3f"})
    return rows, failures


# -------------------------------------------------------------------------------- leaderboard
def entries():
    from reproduce._table_networks import Entry

    base = Entry()
    return (base, replace(base, init=2), replace(base, layers=(64,), init=3),
            replace(base, layers=(16, 16), init=4), replace(base, activation="gelu", init=5),
            replace(base, steps=25, init=6), replace(base, lr=0.3, init=7),
            replace(base, decay=0.03, init=8))


BOARDS = (("spambase", 400), ("taiwan_credit", 400), ("crop_mapping", 400),
          ("taiwan_credit", 1600))


@dataclass(frozen=True)
class Board:
    data: str
    n: int
    entries: tuple  # of ``_table_networks.Entry``
    K: int = 5
    download: bool = False


def board(b: Board, rng) -> np.ndarray:
    """Every pair of entries under Brier (0) and 0-1 loss (1).

    Per pair: difference of the estimates and of the risks, D, C, variance of the fold means, and
    for 0-1 loss the ends of ``paired_score_interval`` for one pair and for all pairs.
    """
    import torch

    from cvtrace.cvprobe import compare
    from reproduce._table_networks import FoldedTable

    torch.set_num_threads(1)
    table = FoldedTable(b.data, b.n, b.K, rng, b.download)
    public, draw = int(rng.integers(2**31)), int(rng.integers(2**31))
    fold, pairs = np.arange(b.n) // (b.n // b.K), pairs_of(b)
    risks, out = [], []
    for index, score in enumerate(("error", "zero_one")):
        records, tables = [], []
        for entry in b.entries:
            probe = table.probe(entry, table.start(entry, draw + entry.init), score)
            # One public seed: the entries can be recorded on different days or machines.
            records.append(probe.record(seed=public, rounds=2, check=0, mode="pooled"))
            tables.append(probe.losses.double().numpy())
            if index == 0:  # training does not depend on the evaluation loss
                risks.append(table.risks(entry, [probe.refit(k) for k in range(b.K)]))
        for i, j in pairs:
            r = compare(records[i], records[j])
            C = min(max(r.C, 0.0), r.C_max)
            ends = [np.nan] * 4
            if score == "zero_one":
                a, c = tables[i].ravel(), tables[j].ravel()
                ends = [end for m in (1, len(pairs))
                        for end in cv.paired_score_interval(a, c, fold, C, comparisons=m)[:2]]
            means = (tables[i] - tables[j]).mean(axis=1)
            out.append([r.estimate, risks[i][index] - risks[j][index], r.D, C, means.var(ddof=1),
                        *ends])
    return np.array(out).reshape(2, len(pairs), -1)


def pairs_of(b: Board) -> list[tuple[int, int]]:
    return list(itertools.combinations(range(len(b.entries)), 2))


def _shares(method, inside, inside_all, width) -> dict:
    """Mean and lowest coverage of single pairs, coverage of all pairs at once, mean width."""
    return {f"coverage_{method}": inside.mean(),
            f"mcse_{method}": inside.mean(axis=1).std(ddof=1) / np.sqrt(len(inside)),
            f"lowest_{method}": inside.mean(axis=0).min(),
            f"all_pairs_{method}": inside_all.all(axis=1).mean(), f"width_{method}": width.mean()}


def run_leaderboard(args) -> tuple[list[dict], int]:
    from scipy.stats import norm, t

    if args.smoke:
        every = entries()
        few = tuple(replace(e, steps=min(e.steps, 10)) for e in (every[0], every[1], every[7]))
        boards = [Board("simulated", 100, few)]
    else:
        boards = [Board(d, n, entries(), download=args.download) for d, n in BOARDS]
    rows, failures = [], 0
    for b in boards:
        count = args.replicates or (3 if args.smoke else 400 if b.n == 400 else 240)
        try:
            x = replicate(board, b, args.seed + zlib.crc32(f"{b.data}-{b.n}".encode()), count,
                          args.jobs)
        except (OSError, RuntimeError) as error:
            failures += 1
            print(f"FAILED {b.data}: {type(error).__name__}: {error}", file=sys.stderr)
            continue
        m = len(pairs_of(b))  # Bonferroni for all pairs at once
        normal = (Z, norm.isf(0.025 / m))
        student = tuple(t.isf(0.025 / c, b.K - 1) for c in (1, m))
        for index, name in enumerate(("brier", "zero_one")):
            estimate, truth, D, C, fold, *ends = np.moveaxis(x[:, index], -1, 0)
            row = {"data": b.data, "n": b.n, "loss": name, "pairs": estimate.shape[1],
                   "replicates": count}
            for method, spread, (one, every) in (
                ("usual", np.sqrt(D / b.n), normal), ("cvtrace", np.sqrt((D + C) / b.n), normal),
                ("corrected_t", np.sqrt(fold * (1 / b.K + 1 / (b.K - 1))), student),
            ):
                gap = np.abs(estimate - truth)
                row |= _shares(method, gap <= one * spread, gap <= every * spread,
                               2 * one * spread)
            if name == "zero_one":
                low, high, low_all, high_all = ends
                row |= _shares("exact_floor", (low <= truth) & (truth <= high),
                               (low_all <= truth) & (truth <= high_all), high - low)
            rows.append(row)
    show(rows, {"data": "<14s", "n": "4d", "loss": "<8s", "pairs": "3d", "coverage_usual": "6.3f",
                "coverage_cvtrace": "6.3f", "mcse_cvtrace": "6.3f", "lowest_cvtrace": "6.3f",
                "all_pairs_cvtrace": "6.3f", "coverage_exact_floor": "6.3f",
                "all_pairs_exact_floor": "6.3f", "coverage_corrected_t": "6.3f",
                "width_cvtrace": "6.4f", "width_corrected_t": "6.4f"})
    return rows, failures


def main(argv=None) -> int:
    def options(parser):
        parser.add_argument("--part", choices=("all", *PARTS), default="all")
        parser.add_argument("--download", action="store_true", help="fetch missing data sets")

    args, failed = arguments(__doc__, argv, options), 0
    for part in PARTS if args.part == "all" else (args.part,):
        print(f"\n{part}")
        start = time.time()
        rows, failures = globals()[f"run_{part}"](args)
        failed += failures
        if rows:
            finish(args.out / f"suite_{part}.csv", rows, start)
    return int(failed > 0)


if __name__ == "__main__":
    raise SystemExit(main())
