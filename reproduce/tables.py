"""Reproduce the coverage, matched-budget and sample-size tables.

Examples::

    python -m reproduce.tables --table coverage --datasets magic har --replicates 200
    python -m reproduce.tables --preset paper --jobs 16 --download

``coverage`` compares intervals built from one run of cross-validation.  ``budget`` adds the
competitors that refit many times.  ``scaling`` varies ``K`` and ``n`` for three learners with very
different stability.  Results are written to ``<out>/<table>.csv``; finished cells are kept in
``<out>/cells`` and reused while code, data and settings are unchanged.

The method name says where the trace comes from, and the columns ``base_fits`` and ``extra_fits``
count the model fits:

``cvtrace_analytic_*``   deletion formula, no fit beyond cross-validation
``cvtrace_hybrid_*``     elastic net, refits every uncertified deletion
``cvtrace_hybrid_leverage_*``  the same for high-leverage points only
``cvtrace_subsample_*``  refits after deleting ``m`` points per fold
"""

from __future__ import annotations

import argparse
import sys
import time
from dataclasses import replace
from pathlib import Path

import numpy as np

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from cvtrace import baselines as B
from cvtrace import fixed_risk_variance, select_winner
from cvtrace import models as M
from cvtrace.core import chunked_trace, studentized_interval
from reproduce.datasets import REGISTRY, check_run_options
from reproduce.simulation import (
    DERIVED,
    Cell,
    Record,
    add_table_methods,
    add_trace_methods,
    cross_validate,
    held_out,
    make_model,
    mean_losses,
    one_step_moment_result,
    progress,
    run_cell,
    score,
    split_half_target,
    write_csv,
)

Z = 1.959963984540054
RIDGE_GRID = (0.01, 0.1, 0.5)


# ---------------------------------------------------------------------------- cells
def coverage_cells() -> list[Cell]:
    """Every dataset with ridge, plus the other learners on selected datasets."""
    small = {"golub": 60, "colon": 60, "riboflavin": 60, "tcga_rnaseq": 160}
    cells = [Cell(name, "ridge", small.get(name, 150)) for name in REGISTRY]
    cells += [Cell(k, "ridge", 150) for k in ("cifar100_vit", "higgs_quadratic",
                                              "newsgroups_embedding", "taiwan_credit_rare")]
    larger = {
        "flight_delays": (250, 700), "gisette": (200, 500), "magic_quadratic": (150, 300),
        "spambase": (150, 300), "newsgroups_embedding": (250, 500),
    }
    cells += [Cell("magic", "ridge", 300), Cell("spambase", "ridge", 300)]
    for name, sizes in larger.items():
        cells += [Cell(name, "logistic_brier", n) for n in sizes]
    cells += [Cell("crop_mapping_flipped", "logistic_brier", n) for n in (50, 100)]
    for name in ("adult", "give_me_some_credit", "higgs_quadratic", "magic"):
        cells.append(Cell(name, "logistic_brier", 100))
    cells += [Cell(k, "logistic_log_loss", 60) for k in ("magic", "spambase")]
    cells += [Cell("flight_delays", "logistic_zero_one", n) for n in (250, 700)]
    mixed = ("adult", "give_me_some_credit", "har", "higgs_quadratic", "magic", "cifar100_vit")
    cells += [Cell(k, "elastic_net", 100, row_norm=True, l1_ratio=0.045) for k in mixed]
    cells += [Cell("gisette", "elastic_net", n, l1_ratio=0.16) for n in (200, 500)]
    cells += [Cell("newsgroups_embedding", "elastic_net", n, l1_ratio=0.06) for n in (250, 500)]
    cells += [Cell("crop_mapping_flipped", "elastic_net", n, l1_ratio=0.06) for n in (50, 100)]
    cells += [Cell(k, "lasso", 100) for k in ("communities_crime", "superconductivity")]
    cells += [Cell(k, "one_step_net", 100) for k in mixed]
    # The closed-form moments assume independent standard normal features.
    cells += [Cell("isotropic_gaussian", model, 100, preprocess="pool")
              for model in ("one_step_net", "one_step_net_moment")]
    cells += [Cell(k, "nearest_neighbor", 100) for k in mixed if k != "give_me_some_credit"]
    cells += [Cell(k, "grid_ridge", 100) for k in ("communities_crime", "higgs", "crop_mapping")]
    cells += [
        Cell("give_me_some_credit", "random_forest", 60, features=6),
        Cell("magic", "random_forest", 60, features=6),
        Cell("adult", "decision_tree", 60, features=6),
        Cell("higgs_quadratic", "gradient_boosting", 60, features=6),
    ]
    return list(dict.fromkeys(cells))


def budget_cells() -> list[Cell]:
    plan = {
        "cifar100_vit": ("ridge", "nearest_neighbor", "five_step_net"),
        "gisette": ("ridge",),
        "tcga_rnaseq": ("ridge",),
        "give_me_some_credit": ("logistic_brier", "decision_tree", "random_forest",
                                "gradient_boosting", "five_step_net", "nearest_neighbor"),
        "higgs_quadratic": ("ridge", "gradient_boosting", "five_step_net"),
        "magic": ("elastic_net", "decision_tree", "random_forest", "nearest_neighbor"),
        "adult": ("decision_tree", "nearest_neighbor"),
        "spambase": ("nearest_neighbor", "five_step_net", "random_forest"),
    }
    low = ("decision_tree", "random_forest", "gradient_boosting", "five_step_net")
    return [Cell(k, m, 40, features=6 if m in low else None) for k, ms in plan.items() for m in ms]


def scaling_cells() -> list[Cell]:
    return [
        Cell(k, m, n, K)
        for k in ("flight_delays", "give_me_some_credit", "higgs_quadratic", "cifar100_vit",
                  "magic")
        for K in (2, 5, 10) for n in (100, 300, 1000, 3000, 10_000)
        for m in ("low_dim_ridge", "projected_neighbor", "binned_ridge")
    ]


SMOKE = {
    "coverage": [
        Cell("wine_quality", "ridge", 100), Cell("magic", "logistic_brier", 100),
        Cell("magic", "nearest_neighbor", 100), Cell("magic", "one_step_net", 100),
        Cell("magic", "grid_ridge", 100), Cell("magic", "decision_tree", 60, features=6),
    ],
    "budget": [Cell("magic", "nearest_neighbor", 40)],
    "scaling": [Cell("magic", "low_dim_ridge", n, K) for K in (2, 5) for n in (100, 300)],
}
PAPER = {"coverage": coverage_cells, "budget": budget_cells, "scaling": scaling_cells}
PAPER_REPLICATES = {"coverage": 1000, "budget": 500, "scaling": 1000}


# ---------------------------------------------------------------------------- replicates
def _draw(pool, cell, replicate, seed, options):
    """Sample, held-out cases, and the model; each from its own random stream."""
    sample = cell.stream(seed, replicate, "sample").choice(len(pool), cell.n, replace=False)
    rest = held_out(
        cell.stream(seed, replicate, "heldout"), len(pool), sample, options.get("max_pool")
    )
    model = make_model(cell, pool.d, cell.stream(seed, replicate, "init"), pool.indicators)
    return pool.rows(sample), pool.y[sample], rest, model


def _link(cell):
    bounded = cell.model in ("logistic_brier", "logistic_zero_one", "one_step_net",
                             "one_step_net_moment")
    return "logit" if bounded else "log"


def _expected_risk_variance(cell, result, X, y) -> float | None:
    """Variance around the expected risk, from the same ``K`` fits, or ``None``.

    Only for features that do not depend on the sample.  Standardising inside the training folds
    has a first-order effect on this variance that the analytic deletions leave out; use
    ``--preprocessing pool`` for these rows.
    """
    if result.frozen_preprocessing:
        return None
    if cell.model == "ridge":
        return fixed_risk_variance(X, y, result.folds, 0.5, fits=result.fits)
    if cell.model in ("low_dim_ridge", "binned_ridge"):
        fits, folds = [fit.linearize() for fit in result.fits], result.folds
        b = folds.shape[1]

        def block(t, s):
            start = (s - (s > t)) * b
            return fits[t].delta(X[folds[t]], y[folds[t]], np.arange(start, start + b))

        return replace(result, column_sums=chunked_trace(block, folds)[2]).expected_risk_variance()
    if cell.model == "logistic_brier":
        return result.expected_risk_variance()
    return None


def _hybrid(model, policy):
    """The elastic net of a cell with another deletion policy."""
    inner = model.model if isinstance(model, M.Standardized) else model
    changed = M.ElasticNet(inner.alpha, inner.l1_ratio, inner.tol, inner.max_iter, inner.kkt_tol,
                           deletion_policy=policy)
    if inner is model:
        return changed
    return M.Standardized(changed, model.passthrough, model.clip, model.row_norm)


def coverage_replicate(pool, cell, replicate, seed, options):
    X, y, rest, model = _draw(pool, cell, replicate, seed, options)
    deletions = cell.stream(seed, replicate, "deletions")
    if cell.model == "grid_ridge":
        runs = []
        for lam in RIDGE_GRID:
            candidate = M.Ridge(lam)
            if cell.preprocess == "fold":
                candidate = M.Standardized(candidate, pool.indicators, cell.clip, cell.row_norm)
            method = "refit" if candidate.frozen_preprocessing else "analytic"
            runs.append(cross_validate(candidate, X, y, cell.K, method=method))
        chosen = select_winner(runs)
        # Even a table-only interval needs the full grid to identify its winner.
        result = replace(chosen.result, n_base_fits=chosen.n_base_fits,
                         n_extra_fits=chosen.n_extra_fits)
    else:
        result = cross_validate(model, X, y, cell.K, rng=deletions)
        if cell.model == "one_step_net_moment":
            result = one_step_moment_result(model, result, X, y)
    scores = mean_losses(result.fits, pool, rest)
    risk = float(scores.risks.mean())
    record = Record(result, scores.shared)
    add_table_methods(record, result)
    add_trace_methods(record, result, _link(cell))
    if cell.model == "grid_ridge":
        for kind in ("naive", "truncated", "simultaneous", "joint"):
            record.ends(f"selection_{kind}", chosen.interval(kind=kind), chosen, True)
    if cell.model in ("elastic_net", "lasso"):
        policies = ["hybrid_leverage"] + (["hybrid"] if options.get("hybrid") else [])
        for policy in policies:
            refit = cross_validate(_hybrid(model, policy), X, y, cell.K)
            add_trace_methods(record, refit)
    V = _expected_risk_variance(cell, result, X, y)
    if V is not None:  # aimed at the expected risk only; samples come without replacement
        V *= 1 - cell.n / len(pool)
        ends = (np.nan, np.nan)
        if V > 0:
            ends = studentized_interval(result.estimate, np.sqrt(V / cell.n), Z)
        record.ends("cvtrace_expected_risk", ends, result, False)
    return {"D": result.D, "C": result.C, "risk": risk, "estimate": result.estimate,
            "m_eval": len(rest), "lock_rate": result.info.get("support_lock_rate"), **record.data}


def budget_replicate(pool, cell, replicate, seed, options):
    X, y, rest, model = _draw(pool, cell, replicate, seed, options)
    n, reduced = cell.n, options.get("reduced", False)
    result = cross_validate(model, X, y, cell.K, rng=cell.stream(seed, replicate, "deletions"))
    scores = mean_losses(result.fits, pool, rest)
    record = Record(result, scores.shared)
    add_table_methods(record, result)
    native, pending = {}, []

    def add(name, method, *args, targets=()):
        """Run a reference method on its own stream; ``targets`` are its fits to be scored."""
        log = []
        evaluate = B.make_evaluator(model, X, y, log=log)
        start = time.perf_counter()
        item = method(evaluate, n, *args, rng=cell.stream(seed, replicate, name))
        record.data["seconds"][name] = time.perf_counter() - start
        record.baseline(name, item, 0)
        pending.append((name, [log[i] for i in targets]))

    add("dietterich_5x2", B.dietterich_5x2, targets=[0])  # centred at its first fit
    add("five_x_two_cv", B.five_x_two_cv, targets=range(10))
    for repeats in (5, 21):
        add(f"corrected_resampled_t_{5 * repeats}", B.corrected_resampled_t, 5, repeats)
    add("fava_brs", B.fava_brs, 50 if reduced else 500, targets=[0, 1])
    add("bates_nested_cv", B.bates_nested_cv, 10, 10 if reduced else 200)

    if model.has_deletion:
        add_trace_methods(record, result)
        start = time.perf_counter()
        sampled = M.subsample_trace(
            model, X, y, result.folds, 5, cell.stream(seed, replicate, "subsample")
        )
        record.data["seconds"]["cvtrace_subsample_t"] = time.perf_counter() - start
        add_trace_methods(record, sampled)
    else:  # already refitted after subsampled deletions; do not pay twice
        add_trace_methods(record, result)
    full = mean_losses([model.fit(X, y)], pool, rest)
    record.target("full_sample_risk", full.shared)
    for name, fits in pending:
        if fits:
            # Average *within case* first, retaining covariance among the fitted models.
            held = mean_losses(fits, pool, rest)
            native[name] = float(held.risks.mean())
            record.target(name, held.shared, name)
    native["bates_nested_cv"] = float(full.risks[0])
    record.target("bates_nested_cv", full.shared, "bates_nested_cv")
    return {"D": result.D, "C": result.C, "risk": float(scores.risks.mean()),
            "risk_full": float(full.risks[0]), "native_risk": native,
            "estimate": result.estimate, "m_eval": len(rest), "lock_rate": None, **record.data}


# ---------------------------------------------------------------------------- summaries
def summarize(cell, rows, pool_size, table) -> list[dict]:
    """One line per method and target.

    ``coverage`` scores the interval as reported.  The target was computed on ``m`` held-out cases;
    coverage_holdout uses D/m only for the average CV fit. coverage_holdout_shared
    uses the held-out losses of each specific target. Both are sensitivity calculations
    under an independent-holdout approximation to this finite complement.
    Trace summaries use each method's own decomposition. Methods without a
    cross-fold trace report NaN in the decomposition columns.
    """
    risk = np.array([r["risk"] for r in rows])
    targets = {"average_fitted_risk": risk, "expected_risk": split_half_target(risk)}
    if table == "budget":
        targets["full_sample_risk"] = np.array([r["risk_full"] for r in rows])
    size = len(rows)
    base = {
        "dataset": cell.dataset, "model": cell.model, "n": cell.n, "K": cell.K,
        "preprocess": "pool" if cell.model in DERIVED else cell.preprocess,
        "replicates": size, "pool": pool_size, "m_eval": rows[0]["m_eval"],
        "mean_cv_estimate": np.mean([r["estimate"] for r in rows]), "mean_risk": risk.mean(),
    }
    if rows[0].get("lock_rate") is not None:
        base["support_lock_rate"] = np.mean([r["lock_rate"] for r in rows])
    out = []
    for method in rows[0]["intervals"]:
        D, C = np.array([r["components"].get(method, (np.nan, np.nan)) for r in rows]).T
        components = {
            "mean_D": D.mean(), "mean_C": C.mean(),
            "mean_C_mcse": C.std(ddof=1) / np.sqrt(size) if size > 1 else np.nan,
        }
        ends = np.array([r["intervals"][method] for r in rows])
        fits = np.array([r["fits"][method] for r in rows])
        chosen = dict(targets)
        if method in rows[0].get("native_risk", {}):
            chosen["native_target"] = np.array([r["native_risk"][method] for r in rows])
        for target, values in chosen.items():
            if method == "cvtrace_expected_risk" and target != "expected_risk":
                continue
            row = {**base, **components, "target": target, "method": method,
                   **score(*ends.T, values)}
            row["mean_risk"] = values.mean()
            wide = {}
            if target == "average_fitted_risk":
                wide["holdout"] = [r["adjusted"][method] for r in rows]
                wide["holdout_shared"] = [r["adjusted_shared"][method] for r in rows]
            elif target != "expected_risk":
                key = method if target == "native_target" else target
                wide["holdout_shared"] = [r["target_intervals"][key][method] for r in rows]
            for name, endpoints in wide.items():
                adjusted = score(*np.asarray(endpoints).T, values)
                row[f"coverage_{name}"] = adjusted["coverage"]
                row[f"mean_width_{name}"] = adjusted["mean_width"]
            row["base_fits"], row["extra_fits"] = fits.mean(axis=0)
            row["bridge_fraction"] = np.mean(
                [r["branch"][method] == "zero_bridge" for r in rows]
            )
            if method in rows[0]["truncated"]:
                for side in ("lower", "upper"):
                    row[f"truncated_{side}"] = np.mean(
                        [r["truncated"][method] == side for r in rows]
                    )
            if method in rows[0]["seconds"]:
                row["mean_seconds"] = np.mean([r["seconds"][method] for r in rows])
            out.append(row)
    return out


def show(rows: list[dict]) -> None:
    keep = {"average_fitted_risk"}
    print(f"\n{'cell':52s} {'method':32s} {'coverage':>9s} {'mcse':>6s} {'width':>8s} "
          f"{'fits':>9s}")
    for r in rows:
        if r["target"] in keep:
            label = f"{r['dataset']}/{r['model']} n={r['n']} K={r['K']}"
            print(f"{label:52s} {r['method']:32s} {r['coverage']:9.3f} "
                  f"{r['coverage_mcse']:6.3f} {r['mean_width']:8.4f} "
                  f"{r['base_fits']:4.0f}+{r['extra_fits']:.0f}")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--table", choices=[*PAPER, "all"], default="all")
    parser.add_argument("--preset", choices=["smoke", "paper"], default="paper")
    paper = {key: build() for key, build in PAPER.items()}
    catalogue = [c for plan in (paper, SMOKE) for cells in plan.values() for c in cells]
    parser.add_argument("--datasets", nargs="+", choices=sorted({c.dataset for c in catalogue}),
                        help="restrict to these registry keys")
    parser.add_argument("--models", nargs="+", choices=sorted({c.model for c in catalogue}),
                        help="restrict to these learners")
    parser.add_argument("--max-n", type=int, help="skip cells with a larger sample size")
    parser.add_argument("--replicates", type=int, help="default 1000 (budget 500), smoke 20")
    parser.add_argument("--max-pool", type=int,
                        help="evaluate risks on a random subset of the held-out pool")
    parser.add_argument("--preprocessing", choices=["fold", "pool"], default="fold",
                        help="standardise features inside each training fold, or keep the "
                             "features standardised once with the whole pool")
    parser.add_argument("--hybrid", action="store_true",
                        help="also refit every uncertified elastic-net deletion (slow)")
    parser.add_argument("--seed", type=int, default=2027)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", type=Path, default=Path("results"))
    parser.add_argument("--download", action="store_true", help="fetch missing datasets")
    args = parser.parse_args(argv)
    check_run_options(parser, args, min_replicates=2)

    smoke = args.preset == "smoke"
    catalogue = SMOKE if smoke else paper
    tables = PAPER if args.table == "all" else [args.table]
    plan = {
        table: [c for c in catalogue[table]
                if (args.datasets is None or c.dataset in args.datasets)
                and (args.models is None or c.model in args.models)
                and (args.max_n is None or c.n <= args.max_n)]
        for table in tables
    }
    if not any(plan.values()):
        parser.error("filters select no benchmark cells")

    failures = 0
    for table, cells in plan.items():
        if args.preprocessing == "pool":
            cells = list(dict.fromkeys(replace(c, preprocess="pool") for c in cells))
        replicates = args.replicates or (20 if smoke else PAPER_REPLICATES[table])
        function = budget_replicate if table == "budget" else coverage_replicate
        options = {"max_pool": args.max_pool}
        if table == "budget":
            options["reduced"] = smoke
        else:
            options["hybrid"] = args.hybrid
        rows, start = [], time.time()
        for number, cell in enumerate(cells, 1):
            try:
                draws = run_cell(function, cell, replicates, args.seed, args.jobs,
                                 args.out / "cells" / table, args.download, **options)
            except Exception as error:  # report and continue with the next cell
                failures += 1
                print(f"FAILED {cell.key}: {type(error).__name__}: {error}", file=sys.stderr)
                continue
            from reproduce.datasets import _spec

            rows += summarize(cell, draws, _spec(cell.dataset).shape[0], table)
            progress(f"{table}: {cell.key}", start, number, len(cells))
        if rows:
            write_csv(args.out / f"{table}.csv", rows)
            show(rows)
            print(f"\nwrote {args.out / f'{table}.csv'} ({len(rows)} rows)\n")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
