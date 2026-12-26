"""Table 1 (blocks A, B and C, including miscoverage %) and 96-setting 2x2 attribution.

    python reproduce/paired_decisions.py

It trains nothing.  The files of ``frozen/`` have the estimate, the variance within a fold, the
reading of the one more fit and the reference value of every comparison: 10,500 of seven pairs of
learners with ten folds, 28,800 in 96 fresh settings, and 400,000 of two sparse simulated
benchmarks.  All rules are computed from them here, together with miscoverage rates, the 2x2
coverage-repair attribution, bootstrap intervals, and the appendix tables that belong to these
comparisons: pools, transitions, scoring by the sign alone, and one pair under three losses.

A call counts as correct if it has the sign of the reference value and this value is more than two
of its standard errors away from zero.  Every other call counts as wrong.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

if __package__ in (None, ""):  # started as a file
    sys.path[:0] = [str(Path(__file__).resolve().parents[1] / name) for name in ("", "src")]

from reproduce import _calls
from reproduce._calls import CRITICAL, Z, count, per100, score

RULES = ("OneFit", "table only, same guarantee", "fixed multiple", "within-fold")
ALL = ("right", "wrong", "miss")
#: groups of the seven pairs, as in Table 1A
GROUPS = {
    "flight delays, stable (F1-F3)": ("F1", "F2", "F3"),
    "flight delays, unstable (F4)": ("F4",),
    "simulated HIGGS, 0-1 (H1-H3)": ("H1", "H2", "H3"),
    "all": ("F1", "F2", "F3", "F4", "H1", "H2", "H3"),
}
STATED_A = {  # correct and wrong calls in the order of RULES
    "flight delays, stable (F1-F3)": [(2100, 1), (1036, 0), (1730, 0), (2690, 5)],
    "flight delays, unstable (F4)": [(3, 1), (0, 0), (9, 5), (49, 53)],
    "simulated HIGGS, 0-1 (H1-H3)": [(2368, 2), (1670, 0), (2710, 3), (3350, 11)],
    "all": [(4471, 4), (2706, 0), (4449, 8), (6089, 69)],
}
MISCOV_A = {  # miscoverage in % (nominal 5%) in the order of RULES
    "flight delays, stable (F1-F3)": [2.56, 0.04, 1.02, 6.93],
    "flight delays, unstable (F4)": [0.93, 0.27, 3.07, 12.40],
    "simulated HIGGS, 0-1 (H1-H3)": [1.33, 0.11, 1.36, 8.49],
    "all": [1.80, 0.10, 1.46, 8.38],
}
STATED_B = {
    0: [(8569, 70), (8447, 31), (8853, 134), (10250, 770)],
    5: [(4333, 31), (4353, 26), (4444, 53), (5232, 374)],
    10: [(4236, 39), (4094, 5), (4409, 81), (5018, 396)],
}
MISCOV_B = {
    "all": [3.31, 1.82, 3.10, 10.93],
    "five folds": [3.44, 2.31, 3.06, 10.81],
    "ten folds": [3.19, 1.33, 3.15, 11.05],
}
STATED_C = {
    "soft threshold, separated": [(156151, 588), (0, 0), (30396, 249), (185466, 632)],
    "lasso, separated": [(159340, 590), (0, 0), (33386, 259), (187173, 617)],
}
MISCOV_C = {
    "soft threshold, separated": [4.07, 0.01, 0.85, 6.78],
    "lasso, separated": [4.10, 0.01, 0.83, 6.84],
}
#: 96 fresh settings (28,800 comparisons): flagged settings / 96, total misses, miscoverage %
COVERAGE_2X2 = {
    "D @ z975": (64, 3147, 10.93),
    "D @ 2.05": (46, 2739, 9.51),
    "D+Q @ z975": (5, 1117, 3.88),
    "OneFit D+Q @ 2.05": (4, 954, 3.31),
    "Fixed m_K": (5, 894, 3.10),
    "Finite-b Guar.": (4, 524, 1.82),
}
#: the same per 100 comparisons; 249 of 200,000 are 0.1245 per 100, which is 0.12 with two decimals
RATES_C = {
    "soft threshold, separated": [(78.08, 0.29), (0.0, 0.0), (15.20, 0.12), (92.73, 0.32)],
    "lasso, separated": [(79.67, 0.30), (0.0, 0.0), (16.69, 0.13), (93.59, 0.31)],
}
#: OneFit minus the fixed multiple per 100 comparisons: difference, paired 97.5% interval
PAIRED_DIFFERENCES = {
    "flight delays, stable (F1-F3)": ((8.22, 7.04, 9.42), (0.022, 0.00, 0.09)),
    "flight delays, unstable (F4)": ((-0.40, -0.80, -0.07), (-0.267, -0.60, 0.00)),
    "simulated HIGGS, 0-1 (H1-H3)": ((-7.60, -8.58, -6.60), (-0.022, -0.09, 0.00)),
    "all": ((0.21, -0.45, 0.88), (-0.038, -0.10, 0.01)),
}
POOLS = {
    "FPS": (1804, 7, 1806, 12),
    "HEPMASS": (1806, 0, 1816, 15),
    "MSLR": (125, 30, 226, 37),
    "Porto Seguro": (59, 8, 96, 9),
    "Rossmann": (1760, 9, 1818, 14),
    "SF Police": (6, 6, 30, 24),
    "SUSY": (1206, 5, 1253, 9),
    "hls4ml": (1803, 5, 1808, 14),
}


def half_lengths(within, reading, folds, rows) -> dict[str, np.ndarray]:
    plain = Z * np.sqrt(within / rows)
    guaranteed, fixed = _calls.factors(folds, rows)
    return dict(
        zip(
            RULES,
            [
                CRITICAL * np.sqrt((within + reading) / rows),
                plain * guaranteed,
                plain * fixed,
                plain,
            ],
            strict=True,
        )
    )


def seven_pairs() -> dict[str, np.ndarray]:
    """All 24,000 comparisons of the archive: eight pairs, on HIGGS data under three losses."""
    data = _calls.arrays("seven_pairs_and_f4.npz")
    data["rows"], data["draw"] = data["rows"].astype(int), data["draw"].astype(int)
    data["folds"] = np.full(len(data["rows"]), 10)
    return data


def primary(data) -> np.ndarray:
    """The seven pairs of Table 1A."""
    return (data["dataset"] == "flights") | ((data["loss"] == "0-1") & (data["pair"] != "H4"))


def scored(data, at=slice(None)) -> dict[str, dict[str, np.ndarray]]:
    half = half_lengths(
        data["within"][at], data["reading"][at], data["folds"][at], data["rows"][at]
    )
    error = data["target_error"][at] if "target_error" in data else 0.0
    return {
        rule: score(data["estimate"][at], half[rule], data["target"][at], error) for rule in RULES
    }


def fresh_settings() -> dict[str, np.ndarray]:
    stored = _calls.arrays("paired_decisions.npz")
    cell = stored["suite_cell"].astype(int)
    data = {
        name: stored[f"suite_{name}"]
        for name in ("estimate", "target", "target_error", "within", "reading")
    }
    pools = np.array([name.split(",")[0] for name in stored["suite_names"]])
    return {
        **data,
        "cell": cell,
        "pool": pools[cell],
        "folds": stored["suite_folds"][cell].astype(int),
        "rows": np.full(len(cell), 2000),
    }


def paired_differences() -> dict[str, tuple[tuple[float, ...], tuple[float, ...]]]:
    """Table 1A: difference of the calls per 100 comparisons with its paired 97.5% interval."""
    data = seven_pairs()
    at = primary(data)
    calls, pair = scored(data, at), data["pair"][at]
    difference = {
        name: calls["OneFit"][name].astype(float) - calls["fixed multiple"][name]
        for name in ("right", "wrong")
    }
    keys = [(group, name) for group in GROUPS for name in difference]
    values = np.stack(
        [np.where(np.isin(pair, GROUPS[group]), difference[name], 0.0) for group, name in keys], 1
    )
    strata = np.array(
        [f"{d} {n}" for d, n in zip(data["dataset"][at], data["rows"][at], strict=True)]
    )
    totals = _calls.stratified_bootstrap(values, strata, data["draw"][at])
    out = {}
    for group in GROUPS:
        size = int(np.isin(pair, GROUPS[group]).sum())
        both = []
        for name, digits in (("right", 2), ("wrong", 3)):
            column = keys.index((group, name))
            ends = np.percentile(totals[:, column], [1.25, 98.75]) * 100 / size
            both.append(
                (
                    per100(values[:, column].sum(), size, digits),
                    *(round(float(e), 2) + 0.0 for e in ends),
                )
            )
        out[group] = tuple(both)
    return out


def coverage_attribution(data=None) -> dict:
    """96 fresh settings (28,800 comparisons): 2x2 miscoverage attribution and flag counts."""
    if data is None:
        data = fresh_settings()
    half = half_lengths(data["within"], data["reading"], data["folds"], data["rows"])
    configs = {
        "D @ z975": half["within-fold"],
        "D @ 2.05": CRITICAL * np.sqrt(data["within"] / data["rows"]),
        "D+Q @ z975": Z * np.sqrt((data["within"] + data["reading"]) / data["rows"]),
        "OneFit D+Q @ 2.05": half["OneFit"],
        "Fixed m_K": half["fixed multiple"],
        "Finite-b Guar.": half["table only, same guarantee"],
    }
    cell = data["cell"]
    cells = np.unique(cell)
    rows, flags, cell_misses = {}, {}, {}
    for name, h in configs.items():
        miss = score(data["estimate"], h, data["target"], data["target_error"])["miss"]
        counts = np.array([int(miss[cell == c].sum()) for c in cells])
        sizes = np.array([int((cell == c).sum()) for c in cells])
        p = counts / sizes
        flagged = (p - 2 * np.sqrt(p * (1 - p) / sizes)) > 0.05
        flags[name] = flagged
        cell_misses[name] = counts
        total = int(miss.sum())
        rows[name] = (int(flagged.sum()), total, per100(total, len(miss)))
    f_naive, f_of = flags["D @ z975"], flags["OneFit D+Q @ 2.05"]
    m_naive, m_of = cell_misses["D @ z975"], cell_misses["OneFit D+Q @ 2.05"]
    naive_64, of_64 = int(m_naive[f_naive].sum()), int(m_of[f_naive].sum())
    drop_pct = round(100.0 * (naive_64 - of_64) / naive_64, 1)
    return {
        "rows": rows,
        "flags_2x2": tuple(
            rows[k][0] for k in ("D @ z975", "D @ 2.05", "D+Q @ z975", "OneFit D+Q @ 2.05")
        ),
        "flagged_64_misses": (naive_64, of_64),
        "flagged_64_drop_pct": drop_pct,
        "all_64_lowered": bool((m_of[f_naive] < m_naive[f_naive]).all()),
        "cleared_of_64": int((f_naive & ~f_of).sum()),
        "reaching_5pct_of_64": int((f_naive & (m_of <= 15)).sum()),
        "same_flagged_as_guar": bool((f_of == flags["Finite-b Guar."]).all()),
    }


def print_miscoverage(title: str, calls, groups: dict) -> dict[str, list[float]]:
    print(f"{title}: miscoverage % (nominal 5%)")
    print(f"    {'':31}" + "".join(f"{rule:>28}" for rule in RULES))
    found = {}
    for name, at in groups.items():
        n = (
            int(np.asarray(at).sum())
            if isinstance(at, np.ndarray)
            else len(calls["OneFit"]["miss"])
        )
        found[name] = [per100(count(calls[rule], at, ("miss",))[0], n) for rule in RULES]
        print(f"    {name:31}" + "".join(f"{f'{v:.2f}%':>28}" for v in found[name]))
    return found


def print_counts(title: str, calls, groups: dict) -> dict[str, list[tuple[int, int]]]:
    print(f"{title}: correct / wrong calls")
    print(f"    {'':31}" + "".join(f"{rule:>28}" for rule in RULES))
    found = {}
    for name, at in groups.items():
        found[name] = [count(calls[rule], at) for rule in RULES]
        print(f"    {name:31}" + "".join(f"{f'{a:,} / {b}':>28}" for a, b in found[name]))
    return found


def differences(found) -> None:
    one, same, fixed, _ = found
    print(
        f"    OneFit minus the table-only rule with the same guarantee: "
        f"{one[0] - same[0]:+,} correct, {one[1] - same[1]:+} wrong"
    )
    print(
        f"    OneFit minus the fixed multiple: {one[0] - fixed[0]:+,} correct, "
        f"{one[1] - fixed[1]:+} wrong"
    )


def block_a(check) -> None:
    data = seven_pairs()
    at = primary(data)
    calls, pair = scored(data, at), data["pair"][at]
    groups = {name: np.isin(pair, members) for name, members in GROUPS.items()}
    found = print_counts("Table 1A, seven pairs, 10 folds, 10,500 comparisons", calls, groups)
    differences(found["all"])
    for name in GROUPS:
        check(f"calls, {name}", found[name], STATED_A[name])
    miscov = print_miscoverage("Table 1A, miscoverage", calls, groups)
    for name in GROUPS:
        check(f"miscoverage %, {name}", miscov[name], MISCOV_A[name])
    gains = [found[name][0][0] - found[name][2][0] for name in list(GROUPS)[:3]]
    check("net difference by part", (sum(gains), *gains), (22, 370, -6, -342))
    check(
        "comparisons whose interval misses the target: OneFit, same guarantee, fixed, within-fold",
        [count(calls[rule], names=("miss",))[0] for rule in RULES],
        [189, 11, 153, 880],
    )

    half = (
        2.241402727604947
        * (np.sqrt(data["within_first"][at]) + np.sqrt(data["within_second"][at]))
        / np.sqrt(data["rows"][at])
    )  # 98.75% for each learner on its own
    other = score(data["estimate"][at], half, data["target"][at], data["target_error"][at])
    flights = data["dataset"][at] == "flights"
    check(
        "Proposition 6.1 of Bayle et al. (2026): calls on flight delays, on HIGGS",
        (count(other, flights), count(other, ~flights)),
        ((0, 0), (1558, 0)),
    )
    ratio = data["reading"][at] / np.where(data["within"][at] > 0, data["within"][at], np.nan)
    medians = [round(float(np.median(ratio[pair == name])), 2) for name in ("F1", "F2", "F3", "F4")]
    check(
        "median of Q / D: smallest and largest of F1-F3, and F4",
        (min(medians[:3]), max(medians[:3]), medians[3]),
        (0.05, 0.29, 1.78),
    )

    print(
        "Table 1A bootstrap: OneFit minus the fixed multiple per 100, with the paired 97.5% "
        "interval of 40,000 resamples of whole draws within data and number of rows"
    )
    for name, shown in paired_differences().items():
        for word, a, b in zip(("correct", "wrong"), shown, PAIRED_DIFFERENCES[name], strict=True):
            check(f"{word}, {name}", a, b, tolerance=0.0101)


def block_b(check) -> None:
    data = fresh_settings()
    calls, folds = scored(data), data["folds"]
    groups = {"all": folds > 0, "five folds": folds == 5, "ten folds": folds == 10}
    found = print_counts(
        "Table 1B, 96 fresh settings, 2,000 rows, 28,800 comparisons", calls, groups
    )
    differences(found["all"])
    for (name, counts), stated in zip(found.items(), STATED_B.values(), strict=True):
        check(f"calls, {name}", counts, stated)
    miscov = print_miscoverage("Table 1B, miscoverage", calls, groups)
    for name in groups:
        check(f"miscoverage %, {name}", miscov[name], MISCOV_B[name])
    attr = coverage_attribution(data)
    check(
        "96 fresh settings 2x2 flagged settings (D@1.96, D@2.05, D+Q@1.96, OneFit)",
        attr["flags_2x2"],
        (64, 46, 5, 4),
    )

    print("Intervals (95%) from 20,000 resamples of the eight pools")
    pools = sorted(POOLS)
    for name, other, kind, only, stated in (
        (
            "all settings, minus the fixed multiple, correct",
            RULES[2],
            "right",
            None,
            (-284, -463, -126),
        ),
        ("all settings, minus the fixed multiple, wrong", RULES[2], "wrong", None, (-64, -96, -36)),
        ("five folds, minus the same guarantee, correct", RULES[1], "right", 5, (-20, -50, 15)),
        ("ten folds, minus the same guarantee, correct", RULES[1], "right", 10, (142, 2, 320)),
    ):
        use = folds == only if only else folds > 0
        change = calls["OneFit"][kind][use].astype(int) - calls[other][kind][use]
        pool = data["pool"][use]
        ends = _calls.pool_bootstrap(change, data["cell"][use], pool)
        check(f"OneFit in {name}", (int(change.sum()), *ends), stated, tolerance=1.01)
        limit = _calls.pool_interval([int(change[pool == p].sum()) for p in pools])
        print(
            "       with all 6,435 ways to draw the pools in place of random ones: "
            f"[{limit[0]:g}, {limit[1]:g}]"
        )
    print(
        "  The interval for five folds contains zero: the two rules cannot be told apart by these "
        "data. This does not show that they are equal."
    )

    print("Pools (appendix): OneFit correct, wrong; fixed multiple correct, wrong")
    for pool in pools:
        at = data["pool"] == pool
        check(pool, (*count(calls["OneFit"], at), *count(calls["fixed multiple"], at)), POOLS[pool])

    # Without the extra fit: |estimate| <= 2.05 sqrt(D / N) can never become a call, as Q >= 0.
    plain = np.sqrt(data["within"] / data["rows"])
    one = calls["OneFit"]["call"]
    low = np.abs(data["estimate"]) <= CRITICAL * plain
    fits, skipped = int((folds + 1).sum()), int(low.sum())
    print("Stopping early, before the extra fit")
    check(
        "low end: extra fits skipped, in % of them, in % of all fits, changed calls",
        (skipped, per100(skipped, len(low), 1), per100(skipped, fits), int((one[low] != 0).sum())),
        (18091, 62.8, 7.39, 0),
    )
    high = calls[RULES[1]]["call"]
    two = np.where(high != 0, high, one)
    clear = np.abs(data["target"]) > 2 * data["target_error"]
    for name, near, stated in (
        ("near ties wrong", clear, [[8569, 0, 0], [0, 70, 0], [103, 22, 20036]]),
        ("sign only", True, [[8584, 0, 0], [0, 55, 0], [105, 20, 20036]]),
    ):
        kinds = []
        for call in (one, two):
            good = (call != 0) & (np.sign(data["target"]) == call) & near
            kinds.append(np.where(call == 0, 2, np.where(good, 0, 1)))
        matrix = np.zeros((3, 3), int)
        np.add.at(matrix, tuple(kinds), 1)
        check(
            f"transitions, OneFit in rows, stopping at both ends in columns, {name}",
            matrix.tolist(),
            stated,
        )


def sensitivity(check) -> None:
    print(
        "Scoring by the sign alone (appendix): correct, wrong, then by the sign correct, wrong, "
        "undecided"
    )
    data = seven_pairs()
    at = primary(data)
    pairs = {
        name: data[name][at]
        for name in ("estimate", "target", "target_error", "within", "reading", "folds", "rows")
    }
    stated = {
        "seven pairs": {
            "OneFit": (4471, 4, 4471, 4, 6025),
            "OneFit with 1.96": (4663, 4, 4663, 4, 5833),
            RULES[1]: (2706, 0, 2706, 0, 7794),
            RULES[2]: (4449, 8, 4450, 7, 6043),
            "1.25": (5231, 23, 5235, 19, 5246),
        },
        "96 settings": {
            "OneFit": (8569, 70, 8584, 55, 20161),
            RULES[2]: (8853, 134, 8872, 115, 19813),
            "1.25": (9360, 308, 9415, 253, 19132),
            RULES[1]: (8447, 31, 8450, 28, 20322),
        },
    }
    for name, d in (("seven pairs", pairs), ("96 settings", fresh_settings())):
        half = half_lengths(d["within"], d["reading"], d["folds"], d["rows"])
        half["OneFit with 1.96"] = half["OneFit"] * Z / CRITICAL
        half["1.25"] = 1.25 * half["within-fold"]
        for rule, numbers in stated[name].items():
            s = score(d["estimate"], half[rule], d["target"], d["target_error"])
            a = (
                *count(s, names=("right", "wrong", "sign_right", "sign_wrong")),
                int((s["call"] == 0).sum()),
            )
            check(f"{name}, {rule}", a if numbers[0] is not None else (None, None, *a[2:]), numbers)
            if rule == "OneFit with 1.96":
                check("its misses", count(s, names=("miss",)), (253,))


def three_losses(check) -> None:
    print(
        "One pair (H2) under three losses, same predictions (appendix): fixed multiple correct, "
        "wrong, misses; OneFit correct, wrong, misses; difference; median ratio of the lengths; "
        "median Q / D"
    )
    data = seven_pairs()
    stated = {
        "0-1": ((976, 0, 25), (818, 0, 28), -158, 1.075, 1.231, 885, 3),
        "Brier": ((1184, 1, 12), (1388, 1, 62), 204, 0.765, 0.129, 0, 0),
        "log": ((1183, 1, 12), (1389, 1, 61), 206, 0.765, 0.129, 0, 0),
    }
    for loss, numbers in stated.items():
        at = (data["pair"] == "H2") & (data["loss"] == loss)
        calls = scored(data, at)
        fixed, one = (count(calls[rule], names=ALL) for rule in ("fixed multiple", "OneFit"))
        within, reading = data["within"][at], data["reading"][at]
        plus = within > 0
        ratio = CRITICAL / Z * np.sqrt(1 + reading[plus] / within[plus]) / _calls.FIXED[10]
        found = (
            fixed,
            one,
            one[0] - fixed[0],
            round(float(np.median(ratio)), 3),
            round(float(np.median(reading[plus] / within[plus])), 3),
            int((ratio > 1).sum()),
            int((~plus).sum()),
        )
        check(
            f"{loss}, then comparisons with a longer OneFit interval, and with no variance",
            found,
            numbers,
        )


def sparse(name: str) -> dict[str, np.ndarray]:
    stored = _calls.arrays("sparse_synthetic.npz")
    at = stored["setting"] == list(stored["names"]).index(name)
    data = {
        key: stored[key][at].astype(float) for key in ("estimate", "target", "within", "reading")
    }
    return {**data, "folds": np.full(at.sum(), 10), "rows": np.full(at.sum(), 1000)}


def block_c(check) -> None:
    for name, stated in STATED_C.items():
        calls = scored(sparse(name))
        found = print_counts(f"Table 1C, {name}, 200,000 comparisons", calls, {"all": slice(None)})[
            "all"
        ]
        check("calls", found, stated)
        n = len(calls["OneFit"]["call"])
        miscov = print_miscoverage(
            f"Table 1C, {name}, miscoverage", calls, {"all": slice(None)}
        )["all"]
        check(f"miscoverage %, {name}", miscov, MISCOV_C[name])
        check("per 100", [tuple(per100(k, n) for k in both) for both in found], RATES_C[name])
        check(
            "OneFit minus the fixed multiple per 100",
            tuple(per100(found[0][i] - found[2][i], n) for i in (0, 1)),
            {"soft": (62.88, 0.17), "lass": (62.98, 0.17)}[name[:4]],
        )


def main() -> int:
    check = _calls.Checks()
    for part in (block_a, block_b, sensitivity, three_losses, block_c):
        part(check)
        print()
    return check.finish()


if __name__ == "__main__":
    raise SystemExit(main())
