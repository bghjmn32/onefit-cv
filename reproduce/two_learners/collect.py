"""Collect the files of the original runs into the archive that the tables are computed from.

    python -m reproduce.two_learners.collect --out DIR --synthetic DIR --higgs DIR --tables DIR \\
        --earlier-synthetic DIR [DIR ...] --earlier-higgs DIR --benchmark DIR

The runs wrote about 9,000 files, 2.5 GB, with more numbers than an interval or a count needs.  The
archive keeps every run and these numbers only, in four files of the same form.  Whoever has the
archive does not need this step.  Every option is a directory with files of one kind; those that
are not given are left out.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path

import numpy as np

from reproduce.two_learners.archive import save

SYNTHETIC = {  # name in the files -> learner, how far the two penalties are apart
    "st_1000_10_d0": ("soft threshold", "near tie"), "lasso_1000_10_d0": ("lasso", "near tie"),
    "ridge_1000_10_d0": ("ridge", "near tie"), "st_1000_10_d30": ("soft threshold", "separated"),
    "lasso_1000_10_d30": ("lasso", "separated"),
}
SCORES = ("Brier score", "0-1 error")
TABLES = {"fps": "FPS", "mslr": "MSLR", "rossmann": "Rossmann", "hepmass": "HEPMASS",
          "hls4ml": "hls4ml", "porto": "Porto Seguro", "sfpolice": "SF Police", "susy": "SUSY"}
MODELS = {"linear": "linear", "select": "linear, chosen penalty", "lgbm": "LightGBM"}
BENCHMARK = {  # number on OpenML -> name in the benchmark, kind of the target
    45570: ("higgs", "classes"), 45689: ("adult", "classes"), 45704: ("covertype", "classes"),
    45654: ("bates_classif_20", "classes"), 45665: ("colon", "classes"),
    45668: ("bates_classif_100", "classes"), 45669: ("breast", "classes"),
    45672: ("prostate", "classes"), 45693: ("electricity", "classes"),
    45692: ("diamonds", "numbers"), 45694: ("physiochemical_protein", "numbers"),
    45655: ("bates_regr_20", "numbers"), 45666: ("friedman1", "numbers"),
    45667: ("bates_regr_100", "numbers"), 45670: ("chen_10_null", "numbers"),
    45671: ("chen_10", "numbers"), 45695: ("sgemm_gpu", "numbers"),
    45696: ("video_transcoding", "numbers"),
}
LEARNERS = {"linear": "linear", "ridge": "ridge", "rpart": "decision tree",
            "ranger": "random forest"}
PUBLISHED_LEARNERS = {"lm_or_logreg": "linear", "ridge_lm_or_logreg": "ridge",
                      "decision_tree": "decision tree", "random_forest": "random forest"}
#: method in the published results -> name in the tables, fits
PUBLISHED = {
    "cv_10_allpairs": ("conventional", 10), "cort_10": ("corrected t", 10),
    "cort_100": ("corrected t", 100), "52cv": ("5 x 2 cross-validation", 10),
    "holdout_90": ("hold-out", 1), "conz_12_10": ("conservative z", 250),
    "ncv_10_5": ("nested", 250), "oob_100": ("out of bag", 100),
    "632plus_100": ("632+ bootstrap", 101),
}
#: file with a cheaper version of a method, the columns that select it, its name and its fits
CHEAPER = [
    ("abl_cort_aggr.csv", {"reps": 25, "ratio": 0.9}, "corrected t", 25),
    ("abl_conz_cheap_aggr.csv", {"outer_reps": 10, "inner_reps": 5}, "conservative z", 105),
    ("abl_ncv_cheap_aggr.csv", {"reps_outer": 3}, "nested", 75),
]


def matching(directory: Path, pattern: str) -> list[Path]:
    files = sorted(directory.glob(pattern))
    if not files:
        raise FileNotFoundError(f"no file {pattern} in {directory}")
    return files


def matrix(directories, tag: str, width: int) -> np.ndarray:
    """All runs of a synthetic setting: numbers of 8 bytes, ``width`` for a run."""
    files = [f for d in directories for f in sorted(d.glob(f"{tag}_*.bin"))]
    if not files:
        raise FileNotFoundError(f"no file {tag}_*.bin in {', '.join(map(str, directories))}")
    return np.concatenate([np.fromfile(f).reshape(-1, width) for f in files])


def synthetic_setting(tag: str) -> dict:
    learner, detail = SYNTHETIC[tag]
    return {"part": "synthetic", "data": "simulated", "learner": learner, "detail": detail,
            "folds": 10, "rows": 1000}


def higgs_setting(score: str) -> dict:
    return {"part": "two kinds", "data": "Higgs", "learner": "logistic regression, LightGBM",
            "detail": score, "folds": 10, "rows": 2000}


def fresh(synthetic: Path | None, higgs: Path | None, tables: Path | None):
    """The draws that were made after the intervals had been fixed."""
    names = ("estimate", "target", "target_error", "within", "reading")
    for tag in SYNTHETIC if synthetic else ():
        runs = matrix([synthetic], tag, 130)
        if runs[:, 95].any():
            raise ValueError(f"{tag}: {int((runs[:, 95] != 0).sum())} runs failed")
        columns = runs[:, 0], runs[:, 1], np.zeros(len(runs)), runs[:, 2], runs[:, 3]
        yield synthetic_setting(tag), dict(zip(names, columns, strict=True))
    if higgs:
        runs = [dict(np.load(f)) for f in matching(higgs, "higgs-10-*.npz")]
        if any(run["fail"] for run in runs):
            raise ValueError("a run on Higgs failed")
        for i, score in enumerate(SCORES):
            keys = "est", "R", "Rse", "D", "KG"
            columns = (np.array([run[k][i] for run in runs]) for k in keys)
            yield higgs_setting(score), dict(zip(names, columns, strict=True))
    if tables:
        parts: dict[tuple, list] = {}
        for file in matching(tables, "*.npz"):
            data, model, rows, folds, _ = file.stem.split("-")
            parts.setdefault((data, model, int(rows), int(folds)), []).append(file)
        for (data, model, rows, folds), files in parts.items():
            keys = ("est", "R", "Rse", "D", "G", "T", "fail")
            runs = []
            for file in files:
                with np.load(file) as stored:
                    runs.append({k: stored[k] for k in keys})
            if any(run["fail"].any() for run in runs):
                raise ValueError(f"a run on {data} failed")
            for i, noise in enumerate(runs[0]["T"]):  # the first score of each: squared differences
                columns = [np.concatenate([run[k][:, i, 0] for run in runs]) for k in keys[:5]]
                columns[4] = columns[4][:, 0]  # the reading of a new fold that is spread evenly
                yield ({"part": "added features", "data": TABLES[data], "learner": MODELS[model],
                        "detail": f"noise {noise:g}", "folds": folds, "rows": rows},
                       dict(zip(names, columns, strict=True)))


def earlier(synthetic: list[Path] | None, higgs: Path | None):
    """The draws with repeated and nested cross-validation, made before."""
    for tag in SYNTHETIC if synthetic else ():
        runs = matrix(synthetic, tag, 60)
        stored = {"estimate": runs[:, 0], "target": runs[:, 1], "within": runs[:, 2],
                  "within_a": runs[:, 4], "within_b": runs[:, 5],
                  "round_mean": runs[:, 14], "round_variance": runs[:, 15]}
        for splits, start, cv in (25, 22, 3), (200, 40, 4):
            block = runs[:, start:start + 6]
            block = np.where(block[:, 5:] == splits, block, np.nan)  # not every run is nested
            for name, column in ("mean", 0), ("spread", 1), ("mse", 2), ("cv", cv):
                stored[f"nested_{splits}_{name}"] = block[:, column]
        yield synthetic_setting(tag), stored
    if higgs:
        runs = [dict(np.load(f)) for f in matching(higgs, "higgs-10-*.npz")]
        for i, score in enumerate(SCORES):
            total, square, gap, outer = (
                np.array([run[k][:25, ..., i] for run in runs])
                for k in ("s_S0", "s_S1", "s_ab", "s_o"))
            count = np.array([run["s_cnt"][:25].sum() for run in runs])
            mean = total.sum(1) / count
            rounds = outer[:, :10].reshape(len(runs), -1)
            estimate, target, within = (np.array([run[k][i] for run in runs])
                                        for k in ("est", "R", "D"))
            yield higgs_setting(score), {
                "estimate": estimate, "target": target, "within": within,
                "round_mean": rounds.mean(1), "round_variance": rounds.var(1, ddof=1),
                "nested_25_mean": mean,
                "nested_25_spread": np.sqrt((square.sum(1) - count * mean**2) / (count - 1)),
                "nested_25_mse": gap.mean((1, 2)), "nested_25_cv": outer.mean((1, 2))}


def single(directory: Path):
    """The benchmark, one learner at a time; two columns, for five and ten folds."""
    parts: dict[tuple, list] = {}
    for file in matching(directory / "out", "*.npz"):
        number, learner, rows, _ = file.stem.split("-")
        parts.setdefault((int(number), learner, int(rows)), []).append(file)
    names = {"estimate": "est", "fold_target": "PQ", "within": "D", "centre": "c_d",
             "half": "h_d", "small_sample": "cert"}
    for (number, learner, rows), files in parts.items():
        runs = [np.load(f) for f in files]
        stored = {new: np.concatenate([run[old][:, :, 0] for run in runs])
                  for new, old in names.items()}
        stored["reading"] = np.concatenate([(run["rat"] * run["D"])[:, :, 0] for run in runs])
        stored["target"] = np.concatenate([run["R"][:, 0] for run in runs])
        data, kind = BENCHMARK[number]
        yield ({"part": "single", "data": data, "learner": LEARNERS[learner], "detail": kind,
                "folds": 0, "rows": rows}, stored)


def pairs(directory: Path):
    """The benchmark, differences of two learners; two columns, for five and ten folds."""
    names = {"estimate": "est", "target": "PQ", "within": "D", "reading": "KG", "centre": "c",
             "half": "h_d", "small_sample": "cert"}
    for file in matching(directory / "pairs", "*.npz"):
        number, rows = map(int, file.stem.split("-"))
        data, kind = BENCHMARK[number]
        with np.load(file) as runs:
            for j, pair in enumerate(runs["pairs"]):
                learner = " - ".join(LEARNERS[name] for name in str(pair).split("-"))
                yield ({"part": "pairs", "data": data, "learner": learner, "detail": kind,
                        "folds": 0, "rows": rows},
                       {new: runs[old][:, j] for new, old in names.items()})


def published(directory: Path) -> list[dict]:
    """Coverage and median length of other methods, from the results that the benchmark gives."""
    rows, known = [], {name for name, _ in BENCHMARK.values()}

    def add(row, method, fits, width):
        if (row["dgp"] in known and row["inducer"] in PUBLISHED_LEARNERS
                and row["size"] in ("500", "1000", "5000")):
            rows.append({"interval": method, "fits": fits, "data": row["dgp"],
                         "learner": PUBLISHED_LEARNERS[row["inducer"]], "rows": row["size"],
                         "coverage": row["cov_R"], "length": row[width]})

    with open(directory / "pub_aggr.csv", encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file):
            if row["method"] in PUBLISHED:
                add(row, *PUBLISHED[row["method"]], "width_median")
    for name, wanted, method, fits in CHEAPER:
        with open(directory / name, encoding="utf-8", newline="") as file:
            for row in csv.DictReader(file):
                if all(round(float(row[k]), 2) == v for k, v in wanted.items()):
                    add(row, method, fits, "median_width")
    return rows


def main(argv=None) -> None:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, required=True)
    for name in ("synthetic", "higgs", "tables", "earlier-higgs", "benchmark"):
        parser.add_argument(f"--{name}", type=Path)
    parser.add_argument("--earlier-synthetic", type=Path, nargs="+")
    args = parser.parse_args(argv)
    args.out.mkdir(parents=True, exist_ok=True)
    if args.synthetic or args.higgs or args.tables:
        save(args.out / "fresh_draws.npz", fresh(args.synthetic, args.higgs, args.tables))
    if args.earlier_synthetic or args.earlier_higgs:
        save(args.out / "earlier_draws.npz", earlier(args.earlier_synthetic, args.earlier_higgs))
    if args.benchmark:
        save(args.out / "benchmark_single.npz", single(args.benchmark))
        save(args.out / "benchmark_pairs.npz", pairs(args.benchmark))
        rows = published(args.benchmark)
        with open(args.out / "benchmark_published.csv", "w", encoding="utf-8", newline="") as file:
            writer = csv.DictWriter(file, list(rows[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    for file in sorted(args.out.iterdir()):
        print(f"{file.name}  {file.stat().st_size / 1e6:.1f} MB")


if __name__ == "__main__":
    main()
