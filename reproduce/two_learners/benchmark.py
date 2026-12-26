"""The public benchmark named in ``README.md``: one learner, and differences of two.

It has 18 kinds of data, 500 samples of 500, 1,000 and 5,000 rows from each, and four learners.  The
risks are measured on one hold-out set of 100,000 rows for each kind of data.
"""

from __future__ import annotations

import csv
from collections.abc import Iterable
from math import sqrt
from pathlib import Path

import numpy as np

from reproduce.two_learners import intervals
from reproduce.two_learners.archive import Setting
from reproduce.two_learners.draws import COUNTS, judge, share

FOLDS = (5, 10)
#: left out by the authors of the benchmark
LEFT_OUT = {"chen_10_null", "physiochemical_protein", "video_transcoding"}
#: the logistic regressions behind the published results diverged here
DIVERGED = ("adult", "linear")


def enough(runs: int) -> float:
    """The coverage from which a setting counts as reached: 95% minus two standard errors."""
    return 0.95 - 2 * sqrt(0.95 * 0.05 / runs)


def bars(runs: dict, j: int, rows: int) -> dict[str, tuple]:
    """Interval -> centre, half length and fits, for the folds in column ``j``.

    With losses between two bounds and few errors, the package replaces the interval with one more
    fit by another one for small samples.  There the stored interval is used.
    """
    K, small = FOLDS[j], runs["small_sample"][:, j] > 0
    reading = np.where(small, 0, runs["reading"][:, j])
    halves = intervals.around_the_mean(runs["within"][:, j], reading, rows, K)
    found = {}
    for name, half in halves.items():
        extra = intervals.AROUND_THE_MEAN[name]
        centre = runs["centre" if extra else "estimate"][:, j]
        if extra:
            half = np.where(small, runs["half"][:, j], half)
        found[name] = centre, half, K + extra
    return found


def corrected(runs: dict) -> np.ndarray:
    """The target of every sample, corrected for the error of the hold-out set.

    All samples of one kind of data share the hold-out set, so its error is the same in all.  The
    mean over 500 samples of the ten-fold estimate minus the risk of the same models on this set
    estimates the error.  If a single sample can move this mean by more than half a standard error,
    the target is left as it is.
    """
    gap = runs["estimate"][:, 1] - runs["fold_target"][:, 1]
    outlying = np.abs(gap - np.median(gap)).max() / len(gap)
    if outlying > 0.5 * gap.std(ddof=1) / sqrt(len(gap)):
        return runs["target"]
    return runs["target"] + gap.mean()


def single(settings: Iterable[Setting]) -> list[dict]:
    """One row for every setting, number of folds and interval: how often it contains the risk of
    the model trained on all rows, and its median length."""
    rows = []
    for setting, runs in settings:
        target, numbers = runs["target"], setting["detail"] == "numbers"
        for j, K in enumerate(FOLDS):
            for interval, (centre, half, fits) in bars(runs, j, setting["rows"]).items():
                rows.append({
                    "data": setting["data"], "learner": setting["learner"],
                    "rows": setting["rows"], "target": setting["detail"],
                    "interval": f"{interval}, {K} folds", "fits": fits, "runs": len(target),
                    "coverage": float((np.abs(centre - target) <= half).mean()),
                    "corrected": float((np.abs(centre - corrected(runs)) <= half).mean())
                    if numbers else None,
                    "length": float(np.median(2 * half))})
    return rows


def published(path: Path, runs: int = 500) -> list[dict]:
    """Rows of the same form for other methods, from the results that the benchmark publishes."""
    with open(path, encoding="utf-8", newline="") as file:
        return [{**row, "interval": f"{row['interval']}, published", "rows": int(row["rows"]),
                 "fits": int(row["fits"]), "runs": runs, "coverage": float(row["coverage"]),
                 "corrected": None, "length": float(row["length"])} for row in csv.DictReader(file)]


def reached(rows: list[dict]) -> list[dict]:
    """For every interval, the settings in which it covers often enough, and its usual length.

    The length is that of the conventional interval with ten folds, median over the settings.
    """
    kind = {row["data"]: row["target"] for row in rows if "target" in row}
    kept = [row for row in rows if row["data"] in kind and row["data"] not in LEFT_OUT
            and (row["data"], row["learner"]) != DIVERGED]
    key = ("data", "learner", "rows")
    usual = {name: {tuple(row[k] for k in key): row["length"] for row in kept
                    if row["interval"] == f"conventional, {name}"}
             for name in ("10 folds", "published")}
    table: dict[tuple, dict] = {}
    for row in kept:
        line = table.setdefault((row["interval"], row["fits"]), {
            "interval": row["interval"], "fits": row["fits"], "settings": 0, "classes": 0,
            "numbers": 0, "both": 0, "corrected": 0, "length": []})
        fine = row["coverage"] >= enough(row["runs"]) - 1e-9
        line["settings"] += 1
        line[kind[row["data"]]] += fine
        line["both"] += fine
        if row["corrected"] is not None:
            line["corrected"] += row["corrected"] >= enough(row["runs"]) - 1e-9
        own = usual["published" if row["interval"].endswith("published") else "10 folds"]
        line["length"].append(row["length"] / own[tuple(row[k] for k in key)])
    for line in table.values():
        line["length"] = float(np.median(line["length"]))
        if line["interval"].endswith("published"):
            line["corrected"] = None
    return list(table.values())


def pairs(settings: Iterable[Setting]) -> list[dict]:
    """One row for every pair of learners, number of folds and interval: counts and mean length.

    The target is the difference of the mean risks of the fold models.
    """
    rows = []
    for setting, runs in settings:
        for j, K in enumerate(FOLDS):
            found = bars(runs, j, setting["rows"])
            usual = found["conventional"][1].mean()
            for interval, (centre, half, fits) in found.items():
                rows.append({
                    "data": setting["data"], "learners": setting["learner"],
                    "rows": setting["rows"], "folds": K, "interval": interval, "fits": fits,
                    "runs": len(half), **judge(centre, runs["target"][:, j], half),
                    "length": half.mean() / usual})
    return rows


def pairs_together(rows: list[dict]) -> list[dict]:
    """All pairs together, one row for every number of folds and interval, in percent of the runs.

    ``above`` counts the settings that are missed in more than 5% of the runs by two standard errors
    of a share of 5%, ``above, own`` by two standard errors of the share itself.
    """
    table = []
    for K in reversed(FOLDS):
        kept = [row for row in rows if row["folds"] == K and row["data"] not in LEFT_OUT]
        for interval in dict.fromkeys(row["interval"] for row in kept):
            some = [row for row in kept if row["interval"] == interval]
            runs = sum(row["runs"] for row in some)
            shares = [share(row["miss"], row["runs"]) for row in some]
            table.append({
                "folds": K, "interval": interval, "fits": some[0]["fits"], "settings": len(some),
                "runs": runs, **{name: 100 * sum(row[name] for row in some) / runs
                                 for name in COUNTS},
                "length": float(np.median([row["length"] for row in some])),
                "above": sum(p > 0.05 + 2 * sqrt(0.05 * 0.95 / row["runs"])
                             for (p, _), row in zip(shares, some, strict=True)),
                "above, own": sum(p - 2 * error > 0.05 for p, error in shares)})
    return table
