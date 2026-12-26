"""Type I error and power of paired tests between two learners scored on the same folds.

Examples::

    python -m reproduce.paired_power --scenario null gaussian --jobs 8
    python -m reproduce.paired_power --preset paper --jobs 16 --download

Scenarios
---------
``null``
    Labels are pure noise, one learner is a ridge fit and the other predicts its negative.  Both
    have exactly the same risk for every training set, so every rejection is a false positive.
``gaussian``
    Linear Gaussian data and two ridge fits with different penalties.  The risks of the fitted
    models are known in closed form.
``real``
    Two ridge fits on benchmark datasets; risks are evaluated on the cases left out.

The target of every row is the difference of the average risks of the ``K`` fitted pairs, the
quantity whose hypothesis ``difference = 0`` is tested.  The output keeps apart

``noncoverage``       how often the interval misses the true difference, in every scenario;
``type1_error``       how often ``difference = 0`` is rejected although it is true (``null`` only);
``power``             how often it is rejected when it is false (the other scenarios);
``wrong_direction``   how often it is rejected with the wrong sign.

In the ``real`` scenario the truth is measured on ``m`` cases left out.  The intervals include the
D/m approximation. noncoverage_shared uses the sample variance of fold-averaged loss
differences divided by m. Both are sensitivity calculations: the finite pool complement
depends on the sample and is not an independent holdout.

``claimed_target`` names the quantity a method was derived for.  Methods aimed at the expected
risk are scored on the same difference, for which their interval was not designed.
"""

from __future__ import annotations

import argparse
import sys
import time
from dataclasses import dataclass
from pathlib import Path

import numpy as np

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from cvtrace import baselines as B
from cvtrace.models import LossDifference, Ridge, Standardized
from cvtrace.models.ridge import RidgeFit
from reproduce.datasets import check_run_options
from reproduce.simulation import (
    Cell,
    cross_validate,
    held_out,
    mean_losses,
    progress,
    run_cell,
    write_csv,
)

BASE_PENALTY = 0.5
PENALTIES = (0.55, 0.75, 1.0, 2.0, 5.0)


class _MirroredFit(RidgeFit):
    """Ridge fit whose predictions, and their deletion effects, change sign."""

    def __init__(self, *args):
        super().__init__(*args)
        self.coef, self.loo_residual = -self.coef, -self.loo_residual


class MirroredRidge(Ridge):
    """Predicts the negative of a ridge fit."""

    def fit(self, X, y, nominal_size=None):
        return _MirroredFit(X, y, self.lam, nominal_size or len(y), self.form)

    # The residual y - (-Xw) uses the mirrored coefficients, so losses need no change.


@dataclass(frozen=True)
class Setting:
    """One comparison."""

    scenario: str
    n: int
    d: int = 0
    K: int = 5
    penalty: float = 1.0
    dataset: str = ""
    signal: float = 1.0

    @property
    def key(self) -> str:
        name = self.dataset or f"d{self.d}"
        return f"{self.scenario}-{name}-n{self.n}-K{self.K}-lambda{self.penalty:g}"


def settings(scenario: str) -> list[Setting]:
    if scenario == "null":
        return [Setting("null", n, d) for n, d in ((100, 20), (100, 80), (100, 400), (250, 200))]
    if scenario == "gaussian":
        return [Setting("gaussian", n, d, penalty=p)
                for n, d in ((100, 50), (200, 100), (200, 400)) for p in PENALTIES]
    return [Setting("real", n, dataset=k, penalty=p)
            for k, n in (("magic", 150), ("har", 150), ("newsgroups", 150), ("mnist", 150),
                         ("superconductivity", 150), ("cifar100_vit", 250))
            for p in PENALTIES]


def paired_intervals(result, evaluate, rng, shared=None) -> dict[str, tuple]:
    """Interval, interval with the direct noise estimate, claimed target and base/extra fits.

    ``shared`` holds the fold-averaged loss differences on the held-out cases behind the target,
    or is ``None`` if the target is exact.
    """
    m_eval = None if shared is None else len(shared)
    noise = direct = 0.0
    if shared is not None:
        noise = result.evaluation_variance(m_eval) / result.n
        direct = result.evaluation_variance(losses=shared) / result.n
    table = result.losses[result.folds]
    base = result.n_base_fits
    repeats = 5
    items = {
        "naive_fold_t": B.naive_fold_t(table),
        "nadeau_bengio_t": B.nadeau_bengio_t(table),
        "bayle_within": B.bayle_within(table),
        "table_only_worst_case_mu": B.table_only_worst_case_mu(table),
        f"corrected_resampled_t_{repeats * result.K}":
            B.corrected_resampled_t(evaluate, result.n, result.K, repeats, rng),
    }
    out = {
        name: (item.with_noise(noise).interval, item.with_noise(direct).interval, item.target, base,
               item.n_fits if "resampled" in name else 0)
        for name, item in items.items()
    }
    for name, df in (("cvtrace_analytic_z", "normal"), ("cvtrace_analytic_t", "satterthwaite")):
        interval = result.interval(df=df, finite_holdout=m_eval)
        second = result.interval(df=df, holdout_losses=shared)
        out[name] = (interval, second, "average_fitted_risk", base, result.n_extra_fits)
    return out


def _record(result, truth, evaluate, rng, shared=None):
    ends = paired_intervals(result, evaluate, rng, shared)
    return {"D": result.D, "C": result.C, "estimate": result.estimate, "truth": float(truth),
            "m_eval": None if shared is None else len(shared),
            "intervals": {k: [float(v) for v in item[0]] for k, item in ends.items()},
            "intervals_shared": {k: [float(v) for v in item[1]] for k, item in ends.items()},
            "methods": {k: list(item[2:]) for k, item in ends.items()}}


def synthetic_replicate(setting: Setting, replicate: int, seed: int) -> dict:
    """One draw of the ``null`` or ``gaussian`` scenario."""
    # The penalty is left out of the stream, so comparisons along the grid share their data.
    cell = Cell(f"{setting.scenario}{setting.d}", "pair", setting.n, setting.K)
    rng = cell.stream(seed, replicate, "sample")
    n, d = setting.n, setting.d
    X = rng.normal(size=(n, d))
    if setting.scenario == "null":
        y = rng.choice([-1.0, 1.0], n)
        pair = LossDifference(Ridge(BASE_PENALTY), MirroredRidge(BASE_PENALTY))
    else:
        beta = np.full(d, np.sqrt(setting.signal / d))
        y = X @ beta + rng.normal(size=n)
        pair = LossDifference(Ridge(BASE_PENALTY), Ridge(setting.penalty))
    result = cross_validate(pair, X, y, setting.K)
    truth = 0.0
    if setting.scenario == "gaussian":
        gaps = [((f.first.coef[:, 0] - beta) ** 2).sum() - ((f.second.coef[:, 0] - beta) ** 2).sum()
                for f in result.fits]
        truth = np.mean(gaps)
    splits = cell.stream(seed, replicate, "splits")
    return _record(result, truth, B.make_evaluator(pair, X, y), splits)


def _synthetic_task(task):
    return synthetic_replicate(*task)


def real_replicate(pool, cell, replicate, seed, options):
    """One draw of the ``real`` scenario."""
    sample = cell.stream(seed, replicate, "sample").choice(len(pool), cell.n, replace=False)
    X, y = pool.rows(sample), pool.y[sample]
    first, second = Ridge(BASE_PENALTY), Ridge(options["penalty"])
    if cell.preprocess == "fold":
        first, second = (Standardized(m, pool.indicators) for m in (first, second))
    pair = LossDifference(first, second)
    result = cross_validate(pair, X, y, cell.K)
    rest = held_out(
        cell.stream(seed, replicate, "heldout"), len(pool), sample, options.get("max_pool")
    )
    scores = mean_losses(result.fits, pool, rest)
    splits = cell.stream(seed, replicate, "splits")
    return _record(result, scores.risks.mean(), B.make_evaluator(pair, X, y), splits, scores.shared)


def run_synthetic(setting, replicates, seed, jobs):
    import multiprocessing

    from reproduce.simulation import _init_worker

    tasks = [(setting, r, seed) for r in range(replicates)]
    if jobs <= 1 or "fork" not in multiprocessing.get_all_start_methods():
        _init_worker()
        return [_synthetic_task(t) for t in tasks]
    with multiprocessing.get_context("fork").Pool(jobs, _init_worker) as workers:
        return workers.map(_synthetic_task, tasks, chunksize=max(1, replicates // (8 * jobs)))


def _rate(events) -> tuple[float, float]:
    p = float(np.mean(events))
    return p, float(np.sqrt(p * (1 - p) / len(events)))


def summarize(setting: Setting, rows: list[dict]) -> list[dict]:
    truth, estimate = (np.array([r[k] for r in rows]) for k in ("truth", "estimate"))
    D, C = (np.array([r[k] for r in rows]) for k in ("D", "C"))
    is_null = bool((truth == 0).all())
    if is_null != (setting.scenario == "null") and setting.penalty != BASE_PENALTY:
        raise RuntimeError(f"{setting.key}: scenario and true differences disagree")
    out = []
    for method, (claimed, base, extra) in rows[0]["methods"].items():
        lo, hi = np.array([r["intervals"][method] for r in rows]).T
        wrong = (truth < lo) | (truth > hi)
        lo2, hi2 = np.array([r["intervals_shared"][method] for r in rows]).T
        wrong_shared = (truth < lo2) | (truth > hi2)
        reject = (lo > 0) | (hi < 0)
        flipped = ((lo > 0) & (truth < 0)) | ((hi < 0) & (truth > 0))
        noncoverage, rejection = _rate(wrong), _rate(reject)
        out.append({
            "scenario": setting.scenario, "dataset": setting.dataset or "synthetic",
            "n": setting.n, "d": setting.d or "", "K": setting.K,
            "penalty_a": BASE_PENALTY,
            "penalty_b": "mirrored" if setting.scenario == "null" else setting.penalty,
            "replicates": len(rows), "method": method,
            "target": "difference_of_average_fitted_risks", "claimed_target": claimed,
            "noncoverage": noncoverage[0], "noncoverage_mcse": noncoverage[1],
            "noncoverage_shared": wrong_shared.mean(),
            "type1_error": rejection[0] if is_null else "",
            "power": "" if is_null else rejection[0],
            "rejection_mcse": rejection[1], "wrong_direction": flipped.mean(),
            "mean_true_difference": truth.mean(), "mean_cv_estimate": estimate.mean(),
            "mean_width": (hi - lo).mean(), "ratio_C_over_D": C.mean() / D.mean(),
            "m_eval": rows[0]["m_eval"] or "", "base_fits": base, "extra_fits": extra,
        })
    return out


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--scenario", nargs="+", choices=["null", "gaussian", "real"],
                        default=["null", "gaussian", "real"])
    parser.add_argument("--preset", choices=["smoke", "paper"], default="paper")
    datasets = sorted({s.dataset for s in settings("real")})
    parser.add_argument("--datasets", nargs="+", choices=datasets,
                        help="restrict the real scenario")
    parser.add_argument("--models", nargs="+", choices=["ridge", "mirrored_ridge"],
                        help="restrict to comparisons involving these learners")
    parser.add_argument("--replicates", type=int, help="default 1000, smoke 40")
    parser.add_argument("--max-pool", type=int,
                        help="evaluate risks on a random subset of the held-out pool")
    parser.add_argument("--preprocessing", choices=["fold", "pool"], default="fold",
                        help="where the features of the real scenario are standardised")
    parser.add_argument("--seed", type=int, default=2027)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", type=Path, default=Path("results"))
    parser.add_argument("--download", action="store_true", help="fetch missing datasets")
    args = parser.parse_args(argv)
    check_run_options(parser, args)
    smoke = args.preset == "smoke"
    replicates = args.replicates or (40 if smoke else 1000)

    plan = []
    for scenario in args.scenario:
        if args.models is not None and "ridge" not in args.models and scenario != "null":
            continue
        chosen = settings(scenario)
        if scenario == "real" and args.datasets is not None:
            chosen = [s for s in chosen if s.dataset in args.datasets]
        plan += chosen[1:2] if smoke else chosen
    if not plan or (args.datasets is not None and not any(s.dataset for s in plan)):
        parser.error("filters select no matching benchmark cells")
    rows, failures, start = [], 0, time.time()
    for number, setting in enumerate(plan, 1):
        try:
            if setting.scenario == "real":
                cell = Cell(setting.dataset, "ridge", setting.n, setting.K,
                            preprocess=args.preprocessing)
                store = args.out / "cells" / f"paired-lambda{setting.penalty:g}"
                draws = run_cell(real_replicate, cell, replicates, args.seed, args.jobs, store,
                                 args.download, penalty=setting.penalty, max_pool=args.max_pool)
            else:
                draws = run_synthetic(setting, replicates, args.seed, args.jobs)
        except Exception as error:  # report and continue with the next setting
            failures += 1
            print(f"FAILED {setting.key}: {type(error).__name__}: {error}", file=sys.stderr)
            continue
        rows += summarize(setting, draws)
        progress(f"paired: {setting.key}", start, number, len(plan))
    if rows:
        write_csv(args.out / "paired_power.csv", rows)
        print(f"\n{'setting':44s} {'method':26s} {'miss':>6s} {'type1':>6s} {'power':>6s} "
              f"{'C/D':>6s}")
        for r in rows:
            name = f"{r['scenario']}/{r['dataset']} n={r['n']} d={r['d']} B={r['penalty_b']}"
            type1, power = (f"{v:6.3f}" if v != "" else "     -"
                            for v in (r["type1_error"], r["power"]))
            print(f"{name:44s} {r['method']:26s} {r['noncoverage']:6.3f} {type1} {power} "
                  f"{r['ratio_C_over_D']:6.2f}")
        print(f"\nwrote {args.out / 'paired_power.csv'} ({len(rows)} rows)")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
