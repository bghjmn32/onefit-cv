"""Appendix G, one-sided tests on F4: is the unstable network the better one?

    python reproduce/f4_onesided_direction.py

It trains nothing.  The pair F4 compares a neural network, which changes a lot with single training
rows, with a deep random forest on flight delays: 1,500 comparisons with ten folds, 500 for each of
700, 1,000 and 5,000 rows.  A rule says that the network is better if the estimate is below minus
its one-sided 5% half length.  That is false in the 286 comparisons in which the reference value is
not below zero, and a detection in the other 1,214.

The second part counts false calls on two simulated benchmarks, 200,000 comparisons each.  A rate
among the comparisons without an improvement is conditional: these are few, and they are selected by
the same training sets that produce the estimate.  The joint rate is the one that a level of 5%
bounds.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

if __package__ in (None, ""):  # started as a file
    sys.path[:0] = [str(Path(__file__).resolve().parents[1] / name) for name in ("", "src")]

from scipy import stats

from reproduce import _calls, paired_decisions
from reproduce._calls import CRITICAL, FIXED, Z_ONE, Z, per100, wilson

#: false calls among 286, their rate and Wilson interval in percent, detections among 1,214 and
#: their rate
STATED = {
    "within-fold": (54, 18.9, 14.8, 23.8, 97, 8.0),
    "pooled variance": (54, 18.9, 14.8, 23.8, 97, 8.0),
    "1.25, direction only": (29, 10.1, 7.2, 14.2, 42, 3.5),
    "Nadeau-Bengio": (18, 6.3, 4.0, 9.7, 25, 2.1),
    "reciprocal coupling, one fit": (17, 5.9, 3.7, 9.3, 22, 1.8),
    "fixed 1.453": (15, 5.2, 3.2, 8.5, 23, 1.9),
    "OneFit": (4, 1.4, 0.5, 3.5, 10, 0.8),
    "table only, same guarantee": (1, 0.3, 0.1, 2.0, 1, 0.1),
}


def half_lengths(d: dict[str, np.ndarray]) -> dict[str, np.ndarray]:
    """One-sided 5% half lengths.  ``fold_mean_variance`` is the variance of the K fold means."""
    n, folds = d["rows"].astype(float), 10
    b = n / folds
    plain = Z_ONE * np.sqrt(d["within"] / n)
    everywhere = (folds * (b - 1) * d["within"] + b * (folds - 1) * d["fold_mean_variance"]) / n
    guaranteed, _ = _calls.factors(d["folds"], d["rows"])
    return {
        "within-fold": plain,
        "pooled variance": Z_ONE * np.sqrt(everywhere / n),
        "1.25, direction only": 1.25 * plain,
        "Nadeau-Bengio": stats.t.ppf(0.95, folds - 1)
        * np.sqrt((1 / folds + 1 / (folds - 1)) * d["fold_mean_variance"]),
        # stored two-sided half length of this rule, which needs one fit and its own reading
        "reciprocal coupling, one fit": d["reciprocal_half_length"] * Z_ONE / Z,
        "fixed 1.453": FIXED[10] * plain,
        "OneFit": CRITICAL * Z_ONE / Z * np.sqrt((d["within"] + d["reading"]) / n),
        "table only, same guarantee": guaranteed * plain,
    }


def rates() -> dict[str, tuple[int, float, float, float, int, float]]:
    data = paired_decisions.seven_pairs()
    at = data["pair"] == "F4"
    d = {name: values[at] for name, values in data.items()}
    better = d["target"] < 0
    none, some = int((~better).sum()), int(better.sum())
    out = {}
    for rule, half in half_lengths(d).items():
        said = d["estimate"] < -half
        false, found = int((said & ~better).sum()), int((said & better).sum())
        low, high = wilson(false, none)
        out[rule] = (
            false,
            per100(false, none, 1),
            round(low, 1),
            round(high, 1),
            found,
            per100(found, some, 1),
        )
    assert (none, some) == (286, 1214) and set(d["certified"]) == {0}
    return out


def simulated(name: str, sign: int) -> dict[str, int]:
    """OneFit says that ``sign * target > 0``; how often is this false?"""
    d = paired_decisions.sparse(name)
    half = CRITICAL * Z_ONE / Z * np.sqrt((d["within"] + d["reading"]) / d["rows"])
    none = sign * d["target"] <= 0
    return {
        "false": int(((sign * d["estimate"] > half) & none).sum()),
        "none": int(none.sum()),
        "all": len(none),
    }


def main() -> int:
    check = _calls.Checks()
    print(
        "Unstable pair F4, one-sided 5%, 1,500 comparisons: 286 without an improvement, "
        "1,214 with one"
    )
    print(f"    {'':30}{'false':>7}{'%':>7}{'Wilson 95%':>16}{'detected':>10}{'%':>6}")
    found = rates()
    for rule, (false, rate, low, high, hits, share) in found.items():
        print(f"    {rule:30}{false:>7}{rate:>7}{f'[{low}, {high}]':>16}{hits:>10}{share:>6}")
    for rule, stated in STATED.items():
        check(rule, found[rule], stated)
    print(
        "\nOneFit on simulated benchmarks: false calls among comparisons without an improvement, "
        "and jointly"
    )
    for name, sign, stated in (
        ("soft threshold, near tie", 1, (865, 9047, 9.6, 0.43)),
        ("soft threshold, separated", -1, (641, 654, 98.0, 0.32)),
    ):
        c = simulated(name, sign)
        check(
            f"{name}: false calls, comparisons without an improvement, conditional %, joint %",
            (c["false"], c["none"], per100(c["false"], c["none"], 1), per100(c["false"], c["all"])),
            stated,
        )
    return check.finish()


if __name__ == "__main__":
    raise SystemExit(main())
