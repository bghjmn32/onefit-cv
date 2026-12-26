"""Repeated-sampling engine shared by the benchmark scripts.

A benchmark dataset is treated as a finite population.  One replicate draws ``n`` cases without
replacement, runs K-fold cross-validation on them and evaluates the risk of the ``K`` fitted
models of *that* run on the cases left out, so coverage is measured against the realised target of
the replicate.  This finite complement depends on the draw. Evaluating all of it
adds no conditional subsampling noise. Independent-holdout variance formulas here are sensitivity
calculations, not unbiased corrections for finite-population sampling.

Features are standardised inside every training fold unless a cell says ``preprocess="pool"``.

Every random choice of a replicate has its own stream derived from ``(seed, cell, replicate,
purpose)``.  Results do not depend on the number of worker processes, and changing how the risks are
evaluated or which reference methods run leaves the samples and the models unchanged.
"""

from __future__ import annotations

import hashlib
import json
import multiprocessing
import os
import platform
import time
from collections.abc import Callable, Sequence
from dataclasses import asdict, dataclass
from functools import lru_cache
from pathlib import Path

import numpy as np

import cvtrace
from cvtrace import baselines as B
from cvtrace import models as M
from cvtrace.core import CVTraceResult, _integer_array, _mean_noise

from .datasets import Dataset, load

CHUNK = 8192
DERIVED = ("binned_ridge", "projected_neighbor", "low_dim_ridge")  # fixed feature maps


@dataclass(frozen=True)
class Cell:
    """One experimental condition."""

    dataset: str
    model: str
    n: int
    K: int = 5
    features: int | None = None  # keep only the first columns
    row_norm: bool = False  # rescale every row to norm sqrt(d)
    clip: float | None = None  # truncate standardised features
    l1_ratio: float = 0.1  # elastic net only
    preprocess: str = "fold"  # "pool": features standardised once with the whole pool

    def __post_init__(self):
        if self.preprocess not in ("fold", "pool"):
            raise ValueError("preprocess must be 'fold' or 'pool'")

    @property
    def key(self) -> str:
        parts = [self.dataset, self.model, f"n{self.n}", f"K{self.K}"]
        parts += [f"d{self.features}"] if self.features else []
        parts += ["rownorm"] if self.row_norm else []
        parts += [f"clip{self.clip:g}"] if self.clip else []
        parts += [f"l1{self.l1_ratio:g}"] if self.model == "elastic_net" else []
        parts += ["pool"] if self.preprocess == "pool" else []
        return "-".join(parts)

    def stream(self, base: int, replicate: int, purpose: str) -> np.random.Generator:
        """Independent generator for one purpose; cells that share data share their samples."""
        scope = f"{self.dataset}-n{self.n}"
        if purpose not in ("sample", "heldout"):
            scope = self.key.removesuffix("-pool")
        words = hashlib.sha256(f"{scope}|{purpose}".encode()).digest()
        return np.random.default_rng([base, replicate, int.from_bytes(words[:8], "big")])


# ---------------------------------------------------------------------------- learners
PROBABILITY_LEARNERS = (
    "nearest_neighbor", "projected_neighbor", "decision_tree", "random_forest",
    "gradient_boosting",
)


def sine_init(d: int, width: int = 3) -> tuple[np.ndarray, np.ndarray]:
    """Deterministic small initial weights of the five-step network."""
    r, j = np.arange(1, width + 1)[:, None], np.arange(1, d + 1)[None]
    signs = np.where(np.arange(width) % 2 == 0, 1.0, -1.0)
    return np.sin(1.0 + r * j) / np.sqrt(d), 0.02 * signs


def make_model(cell: Cell, d: int, rng: np.random.Generator, indicators=None) -> M.Model:
    """Instantiate the learner of a cell; ``d`` is the number of features after truncation.

    ``indicators`` lists columns to leave alone unless normalising the whole row.
    """
    model = _learner(cell, d, rng)
    if cell.preprocess == "pool" or cell.model in DERIVED:
        return model
    return M.Standardized(model, None if cell.row_norm else indicators, cell.clip, cell.row_norm)


def _learner(cell: Cell, d: int, rng: np.random.Generator) -> M.Model:
    from sklearn.dummy import DummyRegressor
    from sklearn.ensemble import GradientBoostingRegressor, RandomForestRegressor
    from sklearn.tree import DecisionTreeRegressor

    name = cell.model
    if name in ("ridge", "grid_ridge", "low_dim_ridge"):
        return M.Ridge(0.5)
    if name == "binned_ridge":
        return M.Ridge(0.1 / d)
    if name.startswith("logistic_"):
        return M.Logistic(0.25, loss=name.removeprefix("logistic_"))
    if name == "elastic_net":
        return M.ElasticNet(1.0, cell.l1_ratio, tol=1e-7, kkt_tol=1e-4)
    if name == "lasso":
        return M.Lasso(0.025, tol=1e-7, kkt_tol=1e-4)
    if name in ("nearest_neighbor", "projected_neighbor"):
        return M.NearestNeighbors(1, "zero_one")
    if name in ("one_step_net", "one_step_net_moment"):
        start = rng.normal(size=(1, d)) / np.sqrt(d)
        return M.OneStepNet(1, tau=2.0, init=(start, np.ones(1)))
    if name == "five_step_net":
        return M.TrajectoryNet(3, tau=0.18, steps=5, task="regression", init=sine_init(d))
    if name == "decision_tree":
        return M.BlackBox(DecisionTreeRegressor(random_state=0))
    if name == "random_forest":
        return M.BaggedEnsemble(
            RandomForestRegressor(100, max_features="sqrt", random_state=0), "squared"
        )
    if name == "gradient_boosting":  # labels are 0/1 here, so boosting starts from one half
        return M.BlackBox(GradientBoostingRegressor(
            n_estimators=3, max_depth=1, learning_rate=0.04, random_state=0,
            init=DummyRegressor(strategy="constant", constant=0.5),
        ))
    raise KeyError(f"unknown model {name!r}")


# ---------------------------------------------------------------------------- pool access
class Pool:
    """Dataset together with the feature map and label coding of a cell.

    Learners that predict a class probability get labels 0/1, so squared error is the Brier
    score.  All others get -1/+1.
    """

    def __init__(self, data: Dataset, cell: Cell):
        self.data, self.cell, self.y = data, cell, data.y
        if data.task == "classification" and cell.model in PROBABILITY_LEARNERS:
            self.y = (data.y > 0).astype(float)
        self.derived = None
        if cell.model in DERIVED:
            self.derived = self._derive(cell.model)
        self.d = self.rows(np.arange(1)).shape[1]
        self.indicators = None
        # A rare pool-standardised indicator alone can exceed the row norm.
        if cell.preprocess == "fold" and self.derived is None and not cell.row_norm:
            columns = data.indicator_columns()
            self.indicators = columns[columns < self.d]

    def __len__(self):
        return len(self.y)

    def _derive(self, kind):
        """Low-dimensional feature maps of the sample-size study, fixed before sampling."""
        N, rng = len(self.y), np.random.default_rng(20261222)
        if kind == "low_dim_ridge":
            last = np.concatenate([
                self.data.rows(np.arange(i, min(i + CHUNK, N)))[:, -3:] for i in range(0, N, CHUNK)
            ])
            sd = np.maximum(last.std(axis=0), 1e-8)
            return np.c_[np.ones(N), (last - last.mean(axis=0)) / sd]
        w = rng.normal(size=self.data.n_features)
        score = np.concatenate([
            self.data.rows(np.arange(i, min(i + CHUNK, N))) @ w for i in range(0, N, CHUNK)
        ])
        rank = np.empty(N, dtype=np.int64)
        rank[np.lexsort((rng.random(N), score))] = np.arange(N)
        return rank

    def rows(self, idx) -> np.ndarray:
        if self.derived is None:
            X = self.data.rows(idx)
            if self.cell.features:
                X = X[:, : self.cell.features]
            if self.cell.row_norm and self.cell.preprocess == "pool":
                norm = np.linalg.norm(X, axis=1, keepdims=True)
                X = X * (np.sqrt(X.shape[1]) / np.maximum(norm, 1e-8))
            return X
        if self.cell.model == "low_dim_ridge":
            return self.derived[idx]
        if self.cell.model == "projected_neighbor":
            return self.derived[idx, None].astype(float)
        bins = self.derived[idx] * 512 // len(self.y)
        return (bins[:, None] == np.arange(512)).astype(float)


@dataclass(frozen=True)
class HeldOutLosses:
    """Losses of several fits on one set of held-out cases.

    ``risks`` has the absolute mean loss of each fit. ``shared`` holds the fold-averaged
    losses relative to the first case, preserving contrasts even when the absolute
    averages round to the same float. Its sample variance divided by ``m`` estimates noise
    under an independent-holdout approximation.
    """

    risks: np.ndarray
    shared: np.ndarray


def mean_losses(fits: Sequence, pool: Pool, idx: np.ndarray) -> HeldOutLosses:
    """Score ``fits`` on the cases ``idx``."""
    if not len(idx):
        raise ValueError("need at least one held-out case")
    total, shared = np.zeros(len(fits), dtype=object), np.empty(len(idx))
    unit = 1
    origin = None
    for i in range(0, len(idx), CHUNK):
        part = np.sort(idx[i : i + CHUNK])
        X, y = pool.rows(part), pool.y[part]
        losses = np.stack([np.array(fit.losses(X.copy(), y.copy()), copy=True)
                           for fit in fits]).astype(float, copy=False)
        values, denominator = _integer_array(losses)
        # Reconcile the power-of-two denominators across independent chunks.
        if denominator > unit:
            total *= denominator // unit
            if origin is not None:
                origin *= denominator // unit
            unit = denominator
        values *= unit // denominator
        total += values.sum(axis=1)
        sums = values.sum(axis=0)
        if origin is None:
            origin = sums[0]
        shared[i : i + CHUNK] = (sums - origin) / (unit * len(fits))
    return HeldOutLosses(np.asarray(total / (unit * len(idx)), dtype=float), shared)


def held_out(rng, N: int, sample: np.ndarray, limit: int | None) -> np.ndarray:
    """All cases outside ``sample``, or a random subset of size ``limit``."""
    keep = np.ones(N, dtype=bool)
    keep[sample] = False
    rest = np.flatnonzero(keep)
    if limit is not None and limit < len(rest):
        rest = np.sort(rng.choice(rest, limit, replace=False))
    return rest


def cross_validate(model: M.Model, X, y, K: int, m: int = 5, rng=None,
                   *, method="auto") -> CVTraceResult:
    """Cross-validation on contiguous folds of randomly ordered cases, keeping the ``K`` fits."""
    return cvtrace.cv_trace(
        model, X, y, folds=cvtrace.fold_indices(len(y), K), m=min(m, len(y) // K), seed=rng,
        keep_fits=True, method=method,
    )


def one_step_moment_result(model, result: CVTraceResult, X, y) -> CVTraceResult:
    """Replace the trace by the closed form for independent standard normal features."""
    from dataclasses import replace

    from scipy.special import expit

    W0, a0 = model.initial_weights(X.shape[1])
    h = np.tanh(X @ W0.T)
    v = (y * expit(-y * (h @ a0)))[:, None] * (1 - h**2) * a0
    psi = np.empty_like(v)
    for fit, rows in zip(result.fits, result.folds, strict=True):
        u = np.tanh(X[rows] @ fit.W.T)
        f = u @ fit.a
        slope = -2 * y[rows] * expit(-y[rows] * f) ** 2 * expit(y[rows] * f)  # Brier loss
        psi[rows] = slope[:, None] * fit.a * (1 - u**2)
    C, q = M.one_step_trace(psi, v, model.tau, X.shape[1], result.folds, return_q=True)
    return replace(result, C=float(C), q=q, column_sums=None, method="moment")


# ---------------------------------------------------------------------------- intervals
class Record:
    """Collects the intervals of one replicate in a form that can be stored as JSON.

    For every method it keeps the interval, two widened versions for a target that is a mean over
    ``m`` held-out cases, the base and extra fits, the branch that produced it and, for the trace
    methods, whether the variance was truncated.  ``adjusted`` uses the CV proxy ``D / m`` to the
    squared standard error and ``adjusted_shared`` the variance of the fold-averaged held-out
    losses ``shared`` over ``m``. Constant losses give zero empirical noise. The
    ZeroBridge certificate separately allows for an independent sample of size m,
    even when all observed losses agree.
    """

    def __init__(self, result: CVTraceResult, shared: np.ndarray):
        self.shared, self.m_eval = shared, len(shared)
        n = result.n
        self.noise = result.evaluation_variance(self.m_eval) / n
        self.shared_noise = result.evaluation_variance(losses=shared) / n
        self.table = result.losses[result.folds]
        self._direct = {}  # recompute each method with the pointwise losses of another target
        self.data = {k: {} for k in (
            "intervals", "adjusted", "adjusted_shared", "fits", "branch", "truncated", "seconds",
            "components",
        )}

    def _store(self, name, plain, adjusted, adjusted_shared, base, extra, branch):
        self.data["intervals"][name] = [float(v) for v in plain]
        self.data["adjusted"][name] = [float(v) for v in adjusted]
        self.data["adjusted_shared"][name] = [float(v) for v in adjusted_shared]
        self.data["fits"][name] = [int(base), int(extra)]
        self.data["branch"][name] = branch

    def baseline(self, name: str, item: B.BaselineInterval, base: int) -> None:
        self._direct[name] = lambda losses: item.with_noise(_mean_noise(losses)).interval
        self._store(name, item.interval, item.with_noise(self.noise).interval,
                    item.with_noise(self.shared_noise).interval, base,
                    max(item.n_fits - base, 0), "baseline")

    def trace(self, name: str, result: CVTraceResult, **options) -> None:
        self._direct[name] = lambda losses: result.interval(holdout_losses=losses, **options)
        plain = result.interval_report(**options)
        wide = result.interval_report(finite_holdout=self.m_eval, **options)
        shared = result.interval_report(holdout_losses=self.shared, **options)
        self._store(name, plain.interval, wide.interval, shared.interval, result.n_base_fits,
                    result.n_extra_fits, plain.branch)
        self.data["truncated"][name] = plain.truncated
        self.data["components"][name] = [result.D, result.C]

    def target(self, key: str, losses: np.ndarray, method: str | None = None) -> None:
        """Store target-specific direct adjustments without saving a large evaluation table."""
        if losses.shape != (self.m_eval,) or not np.isfinite(losses).all():
            raise ValueError("need a finite loss per held-out case")
        names = self._direct if method is None else [method]
        variance = _mean_noise(losses)
        self.data.setdefault("target_noise", {})[key] = variance
        self.data.setdefault("target_intervals", {})[key] = {
            name: list(self._direct[name](losses)) for name in names
        }

    def ends(self, name, interval, result, noisy_target: bool) -> None:
        """Heuristic widening for selection, not a conditional holdout pivot.

        Add variance in quadrature to the width on each side of the estimate. When
        both endpoints are on one side, expand outwards from each endpoint by the
        increment in its distance, without reflecting either endpoint.
        """
        lo, hi = interval

        def widened(noise):
            if not noisy_target or noise == 0:
                return interval
            extra = 1.96 * np.sqrt(noise)

            def increment(endpoint):
                distance = abs(endpoint - result.estimate)
                return np.hypot(distance, extra) - distance if np.isfinite(distance) else 0.0

            return lo - increment(lo), hi + increment(hi)

        self._store(name, interval, widened(self.noise), widened(self.shared_noise),
                    result.n_base_fits, result.n_extra_fits, "other")
        if isinstance(result, cvtrace.models.GridSelection):
            self.data["components"][name] = [result.result.D, result.result.C]


FOLD_TABLE_METHODS = {
    "naive_fold_z": B.naive_fold_z, "naive_fold_t": B.naive_fold_t,
    "nadeau_bengio_t": B.nadeau_bengio_t, "bayle_within": B.bayle_within,
    "table_only_worst_case_mu": B.table_only_worst_case_mu,
}


def add_table_methods(record: Record, result: CVTraceResult) -> None:
    """Intervals that need only the table of fold losses."""
    for name, method in FOLD_TABLE_METHODS.items():
        record.baseline(name, method(record.table), result.n_base_fits)


def trace_prefix(result: CVTraceResult) -> str:
    """Name that says how the trace was obtained: ``cvtrace_analytic``, ``_hybrid``, ..."""
    policy = result.info.get("deletion_policy", "strict")
    return f"cvtrace_{result.method if policy == 'strict' else policy}"


def add_trace_methods(record: Record, result: CVTraceResult, link: str | None = None) -> None:
    prefix = trace_prefix(result)
    record.trace(f"{prefix}_z", result, df="normal")
    record.trace(f"{prefix}_t", result)
    if link is not None:
        inside = 0 < result.estimate < (1 if link == "logit" else np.inf)
        record.trace(f"{prefix}_t_link", result, link=link if inside else "identity")


# ---------------------------------------------------------------------------- running cells
_STATE: dict = {}


def _init_worker():
    try:
        from threadpoolctl import threadpool_limits

        _STATE["limits"] = threadpool_limits(1)
    except ImportError:
        pass


def _call(task):
    return _STATE["function"](_STATE["pool"], _STATE["cell"], *task)


@lru_cache(maxsize=1)
def source_fingerprint() -> str:
    """SHA-256 over the source files of the package and of the benchmark scripts."""
    digest = hashlib.sha256()
    for root in (Path(cvtrace.__file__).parent, Path(__file__).parent):
        for path in sorted(root.rglob("*.py")):
            digest.update(str(path.relative_to(root)).encode() + b"\0" + path.read_bytes())
    return digest.hexdigest()


def environment() -> dict[str, str]:
    """Versions that can change the numbers."""
    import scipy
    import sklearn

    return {"python": platform.python_version(), "numpy": np.__version__,
            "scipy": scipy.__version__, "sklearn": sklearn.__version__,
            "machine": platform.machine()}


def describe(item):
    """Nested plain description of a model with all its settings."""
    if isinstance(item, np.ndarray):
        return [list(item.shape), hashlib.sha256(np.ascontiguousarray(item).tobytes()).hexdigest()]
    if isinstance(item, list | tuple):
        return [describe(v) for v in item]
    if hasattr(item, "get_params"):
        settings = item.get_params(deep=False)
    elif isinstance(item, M.Model):
        settings = vars(item)
    else:
        return item if isinstance(item, str | int | float | bool | None) else repr(item)
    described = {k: describe(settings[k]) for k in sorted(settings)}
    return {"class": type(item).__qualname__, **described}


def run_cell(
    function: Callable, cell: Cell, replicates: int, seed: int, jobs: int,
    store: Path | None = None, download: bool = False, **options,
) -> list[dict]:
    """Run ``function(pool, cell, replicate, seed, options)`` for all replicates of a cell.

    Finished cells are stored as JSON below ``store``.  A stored cell is reused only if nothing
    that can change its numbers differs: source code, data, model settings, options, seed and
    library versions.
    """
    clip = cell.clip if cell.preprocess == "pool" else None  # otherwise truncated in the fold
    pool = Pool(load(cell.dataset, download=download, clip=clip), cell)
    if cell.n >= len(pool):
        raise ValueError(f"{cell.key}: n must be smaller than the pool ({len(pool)})")
    # Settings drawn per replicate, such as initial weights, are represented by one fixed draw.
    model = make_model(cell, pool.d, np.random.default_rng(0), pool.indicators)
    config = {
        "function": f"{function.__module__.split('.')[-1]}.{function.__qualname__}",
        "cell": asdict(cell), "replicates": replicates, "seed": seed, "options": options,
        "model": describe(model), "data_sha256": pool.data.sha256,
        "source_fingerprint": source_fingerprint(), "environment": environment(),
    }
    target = store / f"{cell.key}.json" if store else None
    if target is not None and target.exists():
        saved = json.loads(target.read_text())
        if saved["config"] == json.loads(json.dumps(config)):
            return saved["rows"]
    _STATE.update(function=function, pool=pool, cell=cell)
    tasks = [(r, seed, options) for r in range(replicates)]
    if jobs <= 1 or "fork" not in multiprocessing.get_all_start_methods():
        _init_worker()
        rows = [_call(t) for t in tasks]
    else:
        with multiprocessing.get_context("fork").Pool(jobs, _init_worker) as workers:
            rows = workers.map(_call, tasks, chunksize=max(1, replicates // (8 * jobs)))
    if target is not None:
        target.parent.mkdir(parents=True, exist_ok=True)
        partial = target.with_suffix(f".{os.getpid()}.part")
        # Internal Python cache. Rows can include NaN placeholders and infinite endpoints.
        partial.write_text(json.dumps({"config": config, "rows": rows}))
        partial.replace(target)
    return rows


# ---------------------------------------------------------------------------- scoring
def split_half_target(values: np.ndarray) -> np.ndarray:
    """Expected risk for each replicate, estimated from the replicates in the other half."""
    half = len(values) // 2
    if half == 0:
        raise ValueError("the split-half target requires at least two replicates")
    first, second = values[:half].mean(), values[half:].mean()
    return np.where(np.arange(len(values)) < half, second, first)


def score(lo, hi, target) -> dict[str, float]:
    """Coverage with its Monte Carlo standard error, one-sided misses, and widths.

    A replicate without a valid interval (``nan``) counts as a miss and lowers
    ``valid_fraction``.  Unbounded intervals cover, lower ``bounded_fraction`` and are left out of
    the widths.
    """
    lo, hi, target = (np.asarray(v, dtype=float) for v in (lo, hi, target))
    valid = ~(np.isnan(lo) | np.isnan(hi))
    inside = valid & (lo <= target) & (target <= hi)
    bounded = valid & np.isfinite(lo) & np.isfinite(hi)
    width = (hi - lo)[bounded]
    size, p = len(inside), inside.mean()
    return {
        "coverage": p,
        "coverage_mcse": np.sqrt(p * (1 - p) / (size - 1)) if size > 1 else np.nan,
        "miss_low": (valid & (target > hi)).mean(),
        "miss_high": (valid & (target < lo)).mean(),
        "mean_width": width.mean() if width.size else np.nan,
        "median_width": np.median(width) if width.size else np.nan,
        "valid_fraction": valid.mean(),
        "bounded_fraction": bounded.mean(),
    }


def write_csv(path: Path, rows: list[dict]) -> None:
    """Write dictionaries as CSV, with floats at full precision."""
    import csv

    path.parent.mkdir(parents=True, exist_ok=True)
    names = list(dict.fromkeys(key for row in rows for key in row))
    partial = path.with_suffix(".part")
    with open(partial, "w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=names)
        writer.writeheader()
        writer.writerows(rows)
    partial.replace(path)


def progress(label: str, start: float, done: int, total: int) -> None:
    """One line per finished cell."""
    print(f"[{done}/{total}] {label}  {time.time() - start:.0f}s elapsed", flush=True)
