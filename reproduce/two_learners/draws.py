"""How often each interval contains the true difference, and how often it names the better learner.

A setting is a pair of learners on one kind of data.  Its runs are data sets drawn from there, and
the target of a run is the mean difference of the risks of its ``K`` pairs of fold models.
"""

from __future__ import annotations

from collections.abc import Iterable
from math import sqrt

import numpy as np

from reproduce.two_learners import intervals
from reproduce.two_learners.archive import Setting

COUNTS = ("right", "wrong", "undecided", "miss")
#: random splits of nested cross-validation -> more rounds of folds that estimate its bias
MORE_ROUNDS = {200: 40}


def judge(centre, target, half) -> dict[str, int]:
    """Runs by verdict, and runs whose interval does not contain the target.

    An interval on one side of zero is ``right`` if the target is on the same side and ``wrong``
    otherwise.  One that contains zero is ``undecided``.
    """
    verdict = np.abs(centre) > half
    right = verdict & (centre * target > 0)
    counts = right, verdict & ~right, ~verdict, np.abs(centre - target) > half
    return {name: int(which.sum()) for name, which in zip(COUNTS, counts, strict=True)}


def found(setting: dict, runs: dict) -> dict[str, tuple]:
    """Interval -> centre, half length and number of fits of each learner."""
    N, K, estimate = setting["rows"], setting["folds"], runs["estimate"]
    bars = {}
    if "reading" in runs:
        halves = intervals.around_the_mean(runs["within"], runs["reading"], N, K)
        for name, half in halves.items():
            bars[name] = estimate, half, K + intervals.AROUND_THE_MEAN[name]
    if "within_a" in runs:
        bars["two intervals"] = (
            estimate, intervals.two_intervals(runs["within_a"], runs["within_b"], N), K)
    if "round_mean" in runs:
        bars[f"10 x {K}, corrected t"] = (
            *intervals.repeated(runs["round_mean"], runs["round_variance"], K), 10 * K)
    for name in runs:
        if name.startswith("nested_") and name.endswith("_mean"):
            splits = int(name.split("_")[1])
            stored = (runs[f"nested_{splits}_{part}"] for part in ("mean", "spread", "mse", "cv"))
            fits = splits * K * (K + 1) // 2 + MORE_ROUNDS.get(splits, 0) * K
            bars[f"nested, {splits} splits"] = *intervals.nested(*stored, N, K), fits
    return bars


def by_setting(settings: Iterable[Setting], draws: str) -> list[dict]:
    """One row for every setting and interval: counts, and the mean length relative to others."""
    rows = []
    for setting, runs in settings:
        N, target = setting["rows"], runs["target"]
        spread = (runs["estimate"] - target).std(ddof=1)
        usual = intervals.Z * np.sqrt(np.maximum(runs["within"], 0) / N)
        # Settled: one learner is better in every run, by more than the target can be off.
        settled = "target_error" in runs and bool(
            ((target > 0).all() or (target < 0).all())
            and (np.abs(target) > 2 * runs["target_error"]).all())
        for interval, (centre, half, fits) in found(setting, runs).items():
            made = np.isfinite(half)  # nested cross-validation is not computed for every run
            if not made.any():
                continue
            rows.append({
                "draws": draws, **setting, "settled": settled, "interval": interval, "fits": fits,
                "runs": int(made.sum()), **judge(centre[made], target[made], half[made]),
                "lead": abs(target.mean()) / spread,
                "length": half[made].mean() / usual[made].mean(),
                "ideal": half[made].mean() / (intervals.Z * spread)})
    return rows


def share(count: int, runs: int) -> tuple[float, float]:
    p = count / runs
    return p, sqrt(p * (1 - p) / runs)


def against(level: float, count: int, runs: int) -> str:
    """Whether a share is above ``level``, by more than two standard errors, or not above it."""
    p, error = share(count, runs)
    return "above" if p - 2 * error > level else "not above" if p + 2 * error <= level else "open"


def pool(rows: list[dict]) -> dict:
    """One row for some settings and one interval: percentages over all runs, and mean lengths.

    Runs on the same table have the rows of this table in common.  The standard error therefore
    treats every table as one draw, and is not below that of independent runs.
    """
    runs = sum(row["runs"] for row in rows)
    count = {name: sum(row[name] for row in rows) for name in COUNTS}
    p, error = share(count["miss"], runs)
    tables: dict[str, np.ndarray] = {}
    for row in rows:
        tables[row["data"]] = tables.get(row["data"], 0) + np.array([row["miss"], row["runs"]])
    if len(tables) > 1:
        miss, total = np.array(list(tables.values()), dtype=float).T
        between = len(tables) / (len(tables) - 1) * np.square(miss - p * total).sum()
        error = max(error, sqrt(between) / runs)
    return {"interval": rows[0]["interval"], "draws": rows[0]["draws"], "settings": len(rows),
            "fits": " or ".join(str(fits) for fits in sorted({row["fits"] for row in rows})),
            "runs": runs, "coverage": 100 * (1 - p), "error": 100 * error,
            **{name: 100 * count[name] / runs for name in COUNTS[:3]},
            "length": float(np.mean([row["length"] for row in rows])),
            "ideal": float(np.mean([row["ideal"] for row in rows]))}


def together(rows: list[dict], names: Iterable[str]) -> list[dict]:
    """Settings that agree in ``names`` taken together, one row for each of them and interval."""
    groups: dict[tuple, list] = {}
    for row in rows:
        groups.setdefault((*(row[name] for name in names), row["interval"]), []).append(row)
    return [{**{name: members[0][name] for name in names}, **pool(members)}
            for members in groups.values()]


def main_table(rows: list[dict]) -> list[dict]:
    """Every setting with two kinds of learners by itself, those with added features together."""
    alone = [row for row in rows if row["part"] != "added features"]
    added = [row for row in rows if row["part"] == "added features"]
    table = [{"setting": f"{row['learner'] if row['part'] == 'synthetic' else row['data']}, "
                         f"{row['detail']}", **row}
             for row in together(alone, ("part", "data", "learner", "detail"))]
    for title, members in (("added features, sign settled", [r for r in added if r["settled"]]),
                           ("added features, near zero", [r for r in added if not r["settled"]]),
                           ("added features, all", added)):
        table += [{"setting": title, **row} for row in together(members, ())]
    order = {title: i for i, title in enumerate(dict.fromkeys(row["setting"] for row in table))}
    return sorted(table, key=lambda row: order[row["setting"]])


def coverage_by_setting(rows: list[dict]) -> list[dict]:
    """For every interval, the number of settings that it misses in more than 5% of the runs."""
    table = {}
    for row in rows:
        line = table.setdefault((row["draws"], row["interval"]), {
            "draws": row["draws"], "interval": row["interval"], "settings": 0,
            "above": 0, "open": 0, "not above": 0})
        line["settings"] += 1
        line[against(0.05, row["miss"], row["runs"])] += 1
    return list(table.values())
