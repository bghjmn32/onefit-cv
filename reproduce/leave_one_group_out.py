"""Could one constant replace the reading? A factor learned on other data against one pair of folds.

The conventional interval can be widened by a constant factor. This script learns that factor on all
groups of data sets except one and scores it on the group left out. Its opponent reads the missing
covariance from one pair of folds, and the factor is the one that gives both the same average width
on the other groups. A second table compares rules of equal average width on all 206 settings. It
shows two statistics of the lower tail that are easily confused: the mean of the lowest tenth of the
coverages, and their 10th percentile.

    python -m reproduce.leave_one_group_out
    python -m reproduce.leave_one_group_out --by-group

Nothing is trained: numpy is enough, and a run takes less than a second. The files in ``frozen/``
hold recorded results. For every setting and every rule they give the number of data sets whose 95%
interval covered the average risk of the five fold models, the mean width and the mean interval
score. The rules are the conventional interval times 1, 1.005, ..., 2.2, one pair of folds (averaged
over the ten choices of the pair) and all ten pairs together.

Width and score are relative to the width of an interval built with the true variance. The interval
score is the width plus 2 / 0.05 times the distance from the target to the interval; small is good.
The intervals of the tabular settings are built for the logarithm of the risk. Their score is taken
on that scale and their width on the scale of the risk itself.
"""

from __future__ import annotations

import argparse
import csv
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import show  # isort: skip

import numpy as np

FROZEN = Path(__file__).resolve().parent / "frozen"
NOMINAL = 95.0
COVERAGE, WIDTH, SCORE = range(3)
HIGGS = ("higgs", "higgs_quadratic")


@dataclass(frozen=True)
class Benchmark:
    """Coverage in percent, relative width and relative score on the last axis of every array."""

    settings: list[dict[str, str]]
    multipliers: np.ndarray
    constant: np.ndarray  # setting, multiplier, statistic
    one_pair: np.ndarray  # setting, statistic
    all_pairs: np.ndarray

    def rows(self, panel: str, without: Sequence[str] = ()) -> np.ndarray:
        return np.array([i for i, s in enumerate(self.settings)
                         if s["panel"] == panel and s["tag"] not in without])


def load(directory: Path = FROZEN) -> Benchmark:
    with open(directory / "equal_width_settings.csv", newline="") as handle:
        settings = list(csv.DictReader(handle))
    data_sets = np.array([int(s["repetitions"]) for s in settings])
    curve = np.loadtxt(directory / "equal_width_multipliers.csv", delimiter=",", skiprows=1)
    curve = curve.reshape(len(settings), -1, 5)  # setting, multiplier, hits, width, score
    if not np.array_equal(curve[:, 0, 0], [int(s["setting"]) for s in settings]):
        raise ValueError("the two files list different settings")

    def rule(name: str, intervals: np.ndarray) -> np.ndarray:
        value = np.array([[float(s[f"{name}_{c}"]) for c in ("hits", "width", "score")]
                          for s in settings])
        value[:, COVERAGE] *= 100 / intervals
        return value

    constant = curve[:, :, 2:].copy()
    constant[:, :, COVERAGE] *= 100 / data_sets[:, None]
    return Benchmark(settings, curve[0, :, 1], constant, rule("one_pair", 10 * data_sets),
                     rule("all_pairs", data_sets))


def nearest_width(data: Benchmark, rows: np.ndarray, target: np.ndarray) -> int:
    """Position of the constant whose mean width on ``rows`` is closest to that of ``target``."""
    gap = data.constant[rows, :, WIDTH].mean(axis=0) - target[rows, WIDTH].mean()
    return int(np.abs(gap).argmin())


def leave_one_group_out(data: Benchmark, rows: np.ndarray, key: str = "tag") -> list[dict]:
    """One row per group: the constant learned without it, and both rules scored on it."""
    groups = np.array([data.settings[i][key] for i in rows])
    result = []
    for group in dict.fromkeys(groups):
        held, others = rows[groups == group], rows[groups != group]
        j = nearest_width(data, others, data.one_pair)
        result.append({"group": group, "settings": held, "multiplier": data.multipliers[j],
                       "constant": data.constant[held, j], "one_pair": data.one_pair[held]})
    return result


def lower_tail(coverage: np.ndarray) -> tuple[float, float]:
    """Mean of the lowest tenth of the settings, and the 10th percentile of all settings."""
    ordered = np.sort(coverage)
    lowest = ordered[:max(1, round(len(ordered) / 10))]
    return float(lowest.mean()), float(np.percentile(ordered, 10))  # linear interpolation


def distance(values: np.ndarray) -> float:
    """Mean distance of the coverages from 95 percent, in points."""
    return float(np.abs(values[:, COVERAGE] - NOMINAL).mean())


def scopes(data: Benchmark) -> dict[str, tuple[np.ndarray, str]]:
    """Name of a comparison: its settings, and the column that defines the groups."""
    tabular = data.rows("tabular")
    return {"tabular": (tabular, "tag"),
            "tabular, related merged": (tabular, "family"),
            "tabular, no Higgs": (data.rows("tabular", without=HIGGS), "tag"),
            "networks on tables": (data.rows("table_network"), "tag")}


def held_out_table(folds: dict[str, list[dict]]) -> list[dict]:
    table = []
    for scope, result in folds.items():
        chosen = [r["multiplier"] for r in result]
        gain = [distance(r["constant"]) - distance(r["one_pair"]) for r in result]
        for rule, name in (("constant", "learned constant"), ("one_pair", "one pair of folds")):
            values = np.concatenate([r[rule] for r in result])
            row = {"compared on": scope, "rule": name, "settings": len(values),
                   "groups": len(result), "width": values[:, WIDTH].mean(),
                   "coverage": values[:, COVERAGE].mean(), "from 95": distance(values),
                   "score": values[:, SCORE].mean()}
            if rule == "constant":
                row["constants"] = f"{min(chosen):.3f}-{max(chosen):.3f}"
            else:
                row["closer in"] = f"{sum(g > 0 for g in gain)} of {len(gain)}"
                row["group mean"] = -float(np.mean(gain))
            table.append(row)
    return table


def tail_table(data: Benchmark) -> list[dict]:
    everything = np.arange(len(data.settings))
    j = nearest_width(data, everything, data.one_pair)
    rules = {"conventional": data.constant[:, 0],
             f"conventional x {data.multipliers[j]:.2f}": data.constant[:, j],
             "one pair of folds": data.one_pair, "all ten pairs": data.all_pairs}
    table = []
    for name, values in rules.items():
        coverage = values[:, COVERAGE]
        lowest, percentile = lower_tail(coverage)
        table.append({"rule": name, "width": values[:, WIDTH].mean(), "coverage": coverage.mean(),
                      "mean of lowest 10%": lowest, "10th percentile": percentile,
                      "from 95": distance(values),
                      "in 94-96": int(((coverage >= 94) & (coverage <= 96)).sum()),
                      "score": values[:, SCORE].mean()})
    return table


def write(path: Path, rows: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    print(f"wrote {path} ({len(rows)} rows)")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for size in ("--smoke", "--full"):
        parser.add_argument(size, action="store_true",
                            help="accepted as in the other scripts; both do the same here")
    parser.add_argument("--by-group", action="store_true", help="also print every group left out")
    parser.add_argument("--out", type=Path, default=Path("results"))
    args = parser.parse_args(argv)

    data = load()
    folds = {name: leave_one_group_out(data, *scope) for name, scope in scopes(data).items()}
    by_group = [{"compared on": scope, "group left out": r["group"],
                 "settings": len(r["settings"]), "constant": r["multiplier"],
                 **{f"{c}, {name}": f(r[rule])
                    for rule, name in (("constant", "constant"), ("one_pair", "pair"))
                    for c, f in (("width", lambda v: v[:, WIDTH].mean()),
                                 ("coverage", lambda v: v[:, COVERAGE].mean()),
                                 ("from 95", distance))}}
                for scope, result in folds.items() for r in result]
    print("A constant learned without the group it is scored on, against one pair of folds")
    show(held_out_table(folds), {
        "compared on": "<23s", "rule": "<17s", "settings": "4d", "groups": "4d",
        "constants": "<11s", "width": "6.3f", "coverage": "6.2f", "from 95": "6.2f",
        "score": "6.3f", "closer in": "<9s", "group mean": "+6.2f"})
    print("from 95: mean distance of the coverages from 95, in points. closer in: groups where\n"
          "the pair has the smaller distance. group mean: that distance, pair minus constant,\n"
          "every group counted once.")
    if args.by_group:
        print()
        show(by_group, {"compared on": "<23s", "group left out": "<24s", "settings": "4d",
                        "constant": "6.3f", **{f"{c}, {r}": "6.2f" for r in ("constant", "pair")
                                               for c in ("width", "coverage", "from 95")}})
    tail = tail_table(data)
    print(f"\nAll {len(data.settings)} settings, rules of equal average width")
    show(tail, {"rule": "<20s", "width": "6.3f", "coverage": "6.2f", "mean of lowest 10%": "6.2f",
                "10th percentile": "6.2f", "from 95": "6.2f", "in 94-96": "4d", "score": "6.3f"})
    print("mean of lowest 10%: the 21 lowest coverages averaged. 10th percentile: halfway between\n"
          "the 21st and the 22nd lowest, by linear interpolation.")
    write(args.out / "leave_one_group_out.csv", by_group)
    write(args.out / "equal_width_tail.csv", tail)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
