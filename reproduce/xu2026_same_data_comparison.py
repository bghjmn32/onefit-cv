"""Table 3 of the paper: OneFit beside the plug-in intervals of arXiv:2612.26897v1, same data.

    python reproduce/xu2026_same_data_comparison.py

It trains nothing.  It reads ``frozen/xu2026_same_data.json``, which has counts of covered targets
and moments of the lengths, computes the shares, ratios and standard errors, and compares the shares
and ratios with the values stated in ``reproduce/xu2026_same_data_comparison.md``: the three paired
designs, the five sizes of the signal and the published coverages.  If one differs, or if the counts
of a row do not add up, it prints FAIL and the exit code is 1.  No code and no raw data of that
paper are part of this repository.
"""

from __future__ import annotations

import json
from math import sqrt
from pathlib import Path

ARCHIVE = Path(__file__).resolve().parent / "frozen" / "xu2026_same_data.json"
#: coverage in percent of the within-fold Wald, plug-in and OneFit intervals; ratio of the lengths
STATED = [((83.50, 95.30, 98.10), 0.995652), ((91.83, 95.93, 97.37), 0.923612),
          ((84.86, 95.20, 96.32), 1.184123)]
STATED_TAILS = [((405, 90), (70, 71), (10, 47)), ((168, 77), (58, 64), (34, 45)),
                ((414, 343), (116, 124), (12, 172))]
STATED_GAINS = [(2.80, 0.30, 0.0047), (1.43, 0.30, 0.0045), (1.12, 0.27, 0.0032)]
#: five sizes of the signal: h, coverage in percent of the within-fold Wald interval and of OneFit,
#: targets below and above the OneFit interval, ratio of the lengths with six and three decimals
STATED_TRANSITION = [(0, 83.36, 98.35, 19, 146, 1.544854, 1.545),
                     (2, 87.25, 97.70, 102, 128, 1.265130, 1.265),
                     (4.5, 92.63, 96.05, 263, 132, 1.106342, 1.106),
                     (8, 94.16, 95.67, 276, 157, 1.066434, 1.066),
                     (50, 94.68, 95.72, 238, 190, 1.047139, 1.047)]
#: Table S4 of the reference, independent design, 1,000 rows
STATED_PUBLISHED = {"Oracle path": 95.20, "Path-variance Wald": 95.25, "Plug-in path": 94.95,
                    "Within-fold Wald": 85.25}


def load(path=ARCHIVE) -> dict:
    return json.loads(Path(path).read_text(encoding="utf-8"))


def check_counts(entry: dict, replications: int) -> None:
    if entry["covered"] + entry["target_below"] + entry["target_above"] != replications:
        raise ValueError("covered and missed targets do not add up to the replications")


def paired_row(setting: dict) -> dict:
    """Coverages in percent, and OneFit against the plug-in interval with paired standard errors."""
    m, methods, pair = setting["replications"], setting["methods"], setting["onefit_against_plugin"]
    for entry in methods.values():
        check_counts(entry, m)
    one, plug = methods["OneFit"], methods[pair["plugin"]]
    more, less = pair["only_onefit_covers"], pair["only_plugin_covers"]
    if more - less != one["covered"] - plug["covered"]:
        raise ValueError("the paired counts do not agree with the coverages")
    gain = (more - less) / m
    ratio = one["mean_length"] / plug["mean_length"]
    spread = (one["length_variance"] / one["mean_length"] ** 2
              + plug["length_variance"] / plug["mean_length"] ** 2
              - 2 * pair["length_covariance"] / (one["mean_length"] * plug["mean_length"]))
    return {"coverage": {name: 100 * entry["covered"] / m for name, entry in methods.items()},
            "gain": 100 * gain, "gain_se": 100 * sqrt(((more + less) / m - gain**2) / (m - 1)),
            "ratio": ratio, "ratio_se": ratio * sqrt(spread / m)}


def transition_rows(block: dict) -> list[dict]:
    rows = []
    for row in block["rows_by_h"]:
        plain, one = row["within-fold Wald"], row["OneFit"]
        for entry in (plain, one):
            check_counts(entry, block["replications"])
        rows.append({"h": row["h"], "plain": 100 * plain["covered"] / block["replications"],
                     "onefit": 100 * one["covered"] / block["replications"],
                     "below": one["target_below"], "above": one["target_above"],
                     "ratio": one["mean_length"] / plain["mean_length"]})
    return rows


def main(path=None) -> int:
    """Prints the tables; 1 if a number differs from the stated one or a count does not add up."""
    try:
        return compare(load(ARCHIVE if path is None else path))
    except (KeyError, ValueError) as problem:
        print(f"FAIL: {problem!r}")
        return 1


def compare(data: dict) -> int:
    for setting, (coverage, ratio), *stated in zip(
            data["paired"], STATED, STATED_TAILS, STATED_GAINS, strict=True):
        row = paired_row(setting)
        print(f"{setting['setting']}\n  {setting['folds']} folds, {setting['rows']:,} rows, "
              f"{setting['replications']:,} paired replications; {setting['source']}")
        for (name, share), entry in zip(row["coverage"].items(), setting["methods"].values(),
                                        strict=True):
            print(f"    {name:18} {share:6.2f}% covered, target below / above the interval "
                  f"{entry['target_below']:4} / {entry['target_above']:3}, "
                  f"mean length {entry['mean_length']:.7f}")
        print(f"    OneFit minus plug-in: {row['gain']:+.2f} points (se {row['gain_se']:.2f}); "
              f"ratio of the mean lengths {row['ratio']:.6f} (se {row['ratio_se']:.6f})\n")
        found = tuple(round(share, 2) for share in row["coverage"].values())
        if found != coverage or round(row["ratio"], 6) != ratio:
            print(f"FAIL: {found}, {row['ratio']:.6f} instead of {coverage}, {ratio}")
            return 1
        found = [tuple((entry["target_below"], entry["target_above"])
                       for entry in setting["methods"].values()),
                 (round(row["gain"], 2), round(row["gain_se"], 2), round(row["ratio_se"], 4))]
        if found != stated:
            print(f"FAIL: {found} instead of {stated}")
            return 1
    block = data["transition"]
    print(f"{block['setting']}\n  {block['folds']} folds, {block['rows']:,} rows, "
          f"{block['replications']:,} replications for every h; {block['source']}")
    print("       h   within-fold Wald   OneFit   target below / above   length ratio")
    t_rows = transition_rows(block)
    if len(t_rows) != len(STATED_TRANSITION):
        print(f"FAIL: {len(t_rows)} sizes of the signal instead of {len(STATED_TRANSITION)}")
        return 1
    for row, stated in zip(t_rows, STATED_TRANSITION, strict=True):
        print(f"    {row['h']:4g}   {row['plain']:15.2f}%  {row['onefit']:6.2f}%   "
              f"{row['below']:12} / {row['above']:<5}   {row['ratio']:12.6f}")
        found = (row["h"], round(row["plain"], 2), round(row["onefit"], 2), row["below"],
                 row["above"], round(row["ratio"], 6), round(row["ratio"], 3))
        if found != stated:
            print(f"FAIL: h = {row['h']:g}: {found} instead of {stated}")
            return 1
    published = data["published"]
    print(f"\npublished: {published['reference']}\n  {published['setting']}, "
          f"{published['folds']} folds, {published['rows']:,} rows, "
          f"{published['replications']:,} replications")
    for name, covered in published["covered"].items():
        print(f"    {name:18} {100 * covered / published['replications']:6.2f}% covered")
    found = {name: round(100 * covered / published["replications"], 2)
             for name, covered in published["covered"].items()}
    if found != STATED_PUBLISHED:
        print(f"FAIL: published coverages {found} instead of {STATED_PUBLISHED}")
        return 1
    print(f"\nPASS: {len(data['paired'])} paired designs, {len(t_rows)} sizes of the signal and "
          f"{len(found)} published coverages agree with the stated numbers")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
