"""Table 2: OneFit, the fixed multiple and nested cross-validation on the same 1,400 comparisons.

    python reproduce/nested_cv_comparison.py

It trains nothing and it measures no time.  ``frozen/nested_cv_1400.csv`` has the comparisons of
seven pairs with 700 and 1,000 rows, 100 for each of the 14 settings, with the center and the half
length of the nested interval.  OneFit needs 11 fits of each learner, the fixed multiple 10, nested
cross-validation 2,850.

``frozen/nested_cv_timing_pertrial.csv`` has the recorded wall clock of 400 trials, 100 for each
data set and number of rows: the seconds of nested cross-validation and of the 11 fits of OneFit in
the same trial.  The script computes from them the two medians and the median of the 100 ratios,
248.223 and 244.610 for the flight delays with 700 and 1,000 rows, and compares them with the
summary in ``frozen/nested_cv_timing.csv`` and with the paper.  The seconds are recorded at full
IEEE-754 double precision, reproducing 248.223 and 244.610 directly from the per-trial ratios.
The median of the ratios is not the ratio of the two medians.

The number of detections of one rule divided by that of another is not the share of the detections
that both make: the comparisons can be different ones.  The script prints both.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

if __package__ in (None, ""):  # started as a file
    sys.path[:0] = [str(Path(__file__).resolve().parents[1] / name) for name in ("", "src")]

from reproduce import _calls, paired_decisions
from reproduce._calls import count, per100, score

FITS = {"OneFit": 11, "fixed multiple": 10, "nested": 2850}
GROUPS = {
    "all": ("F1", "F2", "F3", "F4", "H1", "H2", "H3"),
    "F1-F3": ("F1", "F2", "F3"),
    "F4": ("F4",),
    "H1-H3": ("H1", "H2", "H3"),
}
#: correct calls, wrong calls, misses, in the order of FITS
STATED = {
    "all": [(477, 1, 29), (481, 1, 21), (629, 1, 65)],
    "F1-F3": [(195, 0, 20), (128, 0, 7), (222, 0, 33)],
    "F4": [(0, 1, 2), (1, 1, 5), (0, 1, 7)],
    "H1-H3": [(282, 0, 7), (352, 0, 9), (407, 0, 25)],
}
#: medians over 100 trials: seconds of nested, seconds of 11 fits, ratio within a trial
STATED_TIMES = {
    ("flights", 700): (142.672, 0.544, 248.223),
    ("flights", 1000): (200.7, 0.803, 244.610),
    ("higgs", 700): (98.808, 1.046, 90.141),
    ("higgs", 1000): (134.108, 1.440, 90.098),
}
#: the same ratios with one decimal, as in the paper: 244.6 to 248.2 for the flight delays
STATED_RATIOS = {
    ("flights", 700): 248.2,
    ("flights", 1000): 244.6,
    ("higgs", 700): 90.1,
    ("higgs", 1000): 90.1,
}
RATES = {"all": [2.07, 1.50, 4.64], "F1-F3": [3.33, 1.17, 5.50], "H1-H3": [1.17, 1.50, 4.17]}


def load() -> tuple[dict[str, dict[str, np.ndarray]], np.ndarray]:
    rows = _calls.table("nested_cv_1400.csv")
    d = _calls.columns(
        rows,
        (
            "n",
            "estimate",
            "target",
            "target_error",
            "within",
            "reading",
            "nested_center",
            "nested_half_length",
        ),
    )
    d["rows"], d["folds"] = d["n"].astype(int), np.full(len(rows), 10)
    calls = paired_decisions.scored(d)
    calls["nested"] = score(
        d["nested_center"], d["nested_half_length"], d["target"], d["target_error"]
    )
    return calls, np.array([row["pair"] for row in rows])


def trial_times() -> dict[tuple[str, int], dict[str, np.ndarray]]:
    """Seconds of the 100 paired trials of every group, in the order of the trials."""
    draws: dict[tuple[str, int], set[int]] = {}
    for row in _calls.table("nested_cv_1400.csv"):
        draws.setdefault((row["dataset"], int(row["n"])), set()).add(int(row["draw"]))
    groups: dict[tuple[str, int], list[dict[str, str]]] = {}
    for row in _calls.table("nested_cv_timing_pertrial.csv"):
        groups.setdefault((row["dataset"], int(row["n"])), []).append(row)
    if groups.keys() != draws.keys():
        raise ValueError(f"timed groups {sorted(groups)}, compared groups {sorted(draws)}")
    times = {}
    for key, rows in groups.items():
        rows.sort(key=lambda row: int(row["trial_id"]))
        trials = [int(row["trial_id"]) for row in rows]
        if len(trials) != 100 or trials != sorted(draws[key]):
            raise ValueError(f"{key}: not the 100 trials of nested_cv_1400.csv, each once")
        if any(int(row["nested_fits"]) != FITS["nested"] for row in rows):
            raise ValueError(f"{key}: a trial without {FITS['nested']} nested fits")
        times[key] = _calls.columns(rows, ("nested_sec", "onefit_sec", "speedup_ratio"))
    return times


def main() -> int:
    check = _calls.Checks()
    calls, pair = load()
    print(
        "Same 1,400 comparisons, 14 settings: correct calls, wrong calls, intervals that miss "
        "the target"
    )
    for name, members in GROUPS.items():
        at = np.isin(pair, members)
        found = [count(calls[rule], at, ("right", "wrong", "miss")) for rule in FITS]
        print(
            f"  {name}, {int(at.sum())} comparisons: "
            + "; ".join(
                f"{rule} ({FITS[rule]:,} fits) {a} / {b}, {per100(c, int(at.sum())):.2f}% missed"
                for rule, (a, b, c) in zip(FITS, found, strict=True)
            )
        )
        check(name, found, STATED[name])
        if name in RATES:
            check(
                f"{name}, missed in %", [per100(c, int(at.sum())) for *_, c in found], RATES[name]
            )

    print("Flight delays, stable pairs F1-F3, 600 comparisons: who detects what")
    at = np.isin(pair, GROUPS["F1-F3"])
    one, fixed, nested = (calls[rule]["right"][at] for rule in FITS)
    both, only_one, only_nested = (
        int(x.sum()) for x in (one & nested, one & ~nested, nested & ~one)
    )
    check(
        "detected by OneFit and by nested, by OneFit only, by nested only",
        (both, only_one, only_nested),
        (176, 19, 46),
    )
    check(
        "share of the nested detections that OneFit also makes, in %",
        per100(both, int(nested.sum()), 1),
        79.3,
    )
    check("ratio of the two totals, in %", per100(int(one.sum()), int(nested.sum()), 1), 87.8)
    gain, room = int(one.sum() - fixed.sum()), int(nested.sum() - fixed.sum())
    check(
        "part of the distance from the fixed multiple to nested",
        (gain, room, per100(gain, room, 1)),
        (67, 94, 71.3),
    )
    check(
        "detections of the fixed multiple that OneFit does not make", int((fixed & ~one).sum()), 0
    )

    print(
        "Recorded wall clock of 400 paired trials, 2,850 fits and 11: medians in seconds of the "
        "100 trials of a group, and the median of their 100 ratios, each within a trial"
    )
    times = trial_times()
    check(
        "groups and trials",
        (len(times), sum(len(t["nested_sec"]) for t in times.values())),
        (4, 400),
    )
    summary = {(row["dataset"], int(row["n"])): row for row in _calls.table("nested_cv_timing.csv")}
    check("the summary has the same groups", summary.keys() == times.keys(), True)
    for key, stated in STATED_TIMES.items():
        nested_sec, onefit_sec = times[key]["nested_sec"], times[key]["onefit_sec"]
        med_nested, med_onefit = float(np.median(nested_sec)), float(np.median(onefit_sec))
        med_pertrial_ratio = float(np.median(nested_sec / onefit_sec))
        found = round(med_nested, 3), round(med_onefit, 3)
        row = summary[key]
        learners = int(row["nested_learners_timed"]), int(row["eleven_fits_learners_timed"])
        check(
            f"{key[0]}, {key[1]:,} rows, {learners[0]} against {learners[1]} learners, "
            + (
                "comparable"
                if learners[0] == learners[1]
                else "NOT comparable, as the numbers of learners differ"
            ),
            (*found, round(med_pertrial_ratio, 1)),
            (*stated[:2], STATED_RATIOS[key]),
        )
        check(
            "median of the 100 ratios of the seconds, three decimals",
            round(med_pertrial_ratio, 3),
            stated[2],
        )
        recorded = times[key]["speedup_ratio"]
        check(
            "median of the 100 recorded ratios, three decimals",
            round(float(np.median(recorded)), 3),
            stated[2],
        )
        largest = float(np.abs(recorded - nested_sec / onefit_sec).max())
        check("lossless round-trip of per-trial ratios", largest <= 1e-12, True)
        check(
            "the stored summary: medians, ratio, trials and fits",
            (
                *(
                    float(row[name])
                    for name in ("nested_median_sec", "eleven_fits_median_sec", "wall_clock_ratio")
                ),
                int(row["trials"]),
                int(row["nested_fits"]),
            ),
            (*stated, len(nested_sec), FITS["nested"]),
        )
        print(f"       ratio of the two medians: {med_nested / med_onefit:.1f}")
        check("learners in the two timings", learners, (5, 5) if key[0] == "flights" else (3, 5))
    return check.finish()


if __name__ == "__main__":
    raise SystemExit(main())
