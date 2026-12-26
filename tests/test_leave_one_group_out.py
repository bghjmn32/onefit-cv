"""Frozen results of the equal-width comparison, and the two tables that are computed from them."""

import csv

import numpy as np
import pytest

from reproduce import leave_one_group_out as lo


@pytest.fixture(scope="module")
def data():
    return lo.load()


def test_the_frozen_files_are_complete_and_consistent(data):
    panels = [s["panel"] for s in data.settings]
    sizes = {p: panels.count(p) for p in dict.fromkeys(panels)}
    assert sizes == {"tabular": 96, "table_network": 35, "simulated_network": 70, "fine_tuning": 5}
    assert data.constant.shape == (206, 241, 3)
    assert data.multipliers == pytest.approx(1 + 0.005 * np.arange(241))
    sets = np.array([int(s["repetitions"]) for s in data.settings])
    for coverage, count in ((data.constant[:, :, 0], sets[:, None]),
                            (data.one_pair[:, 0], 10 * sets), (data.all_pairs[:, 0], sets)):
        hits = coverage * count / 100
        assert np.allclose(hits, np.rint(hits), atol=1e-8)  # whole numbers of intervals
        assert np.all((0 <= coverage) & (coverage <= 100))
    # A longer interval with the same centre cannot lose the target.
    assert np.all(np.diff(data.constant[:, :, 0]) >= 0)
    assert np.all(np.diff(data.constant[:, :, 1]) > 0)
    # The score adds a penalty to the width. For the tabular settings the two scales differ.
    networks = np.array(panels) != "tabular"
    assert np.all(data.constant[networks, :, 2] >= data.constant[networks, :, 1])


@pytest.mark.parametrize("scope, settings, groups, constant, pair, closer, gain, chosen", [
    ("tabular", 96, 19, (1.034, 94.08, 2.275, 1.255), (1.032, 94.74, 0.986, 1.223), 16, -1.306,
     (1.095, 1.125)),
    ("tabular, related merged", 96, 15, (1.032, 94.00, 2.354, 1.257), (1.032, 94.74, 0.986, 1.223),
     13, -1.170, (1.080, 1.125)),
    ("tabular, no Higgs", 81, 17, (1.037, 94.37, 1.714, 1.243), (1.035, 94.70, 1.083, 1.228), 14,
     -0.998, (1.075, 1.090)),
    ("networks on tables", 35, 6, (0.995, 92.43, 3.048, 1.403), (0.995, 92.34, 2.993, 1.417), 2,
     0.039, (1.045, 1.075)),
])
def test_a_constant_learned_on_the_other_groups(data, scope, settings, groups, constant, pair,
                                                closer, gain, chosen):
    result = lo.leave_one_group_out(data, *lo.scopes(data)[scope])
    first, second = lo.held_out_table({scope: result})
    for row, expected in ((first, constant), (second, pair)):
        assert (row["settings"], row["groups"]) == (settings, groups)
        found = [row[c] for c in ("width", "coverage", "from 95", "score")]
        assert found == pytest.approx(expected, abs=0.0051)
        assert found[2] == pytest.approx(expected[2], abs=0.00051)
    assert second["closer in"] == f"{closer} of {groups}"
    assert second["group mean"] == pytest.approx(gain, abs=0.00051)
    assert first["constants"] == f"{chosen[0]:.3f}-{chosen[1]:.3f}"
    held = np.concatenate([r["settings"] for r in result])
    assert sorted(held) == sorted(lo.scopes(data)[scope][0])  # every setting is left out once


def test_the_constant_does_not_see_the_group_left_out(data):
    rows = data.rows("tabular")
    before = lo.leave_one_group_out(data, rows)
    colon = [i for i in rows if data.settings[i]["tag"] == "colon"]
    changed = lo.Benchmark(data.settings, data.multipliers, data.constant.copy(),
                           data.one_pair.copy(), data.all_pairs)
    changed.constant[colon, :, lo.WIDTH] *= 7
    changed.one_pair[colon, lo.WIDTH] *= 0.1
    after = lo.leave_one_group_out(changed, rows)
    chosen = [{r["group"]: r["multiplier"] for r in run} for run in (before, after)]
    assert chosen[0].pop("colon") == chosen[1].pop("colon")
    assert chosen[0] != chosen[1]  # the other groups do use it


def test_both_statistics_of_the_lower_tail(data):
    table = {row["rule"]: row for row in lo.tail_table(data)}
    names = ("conventional", "conventional x 1.16", "one pair of folds", "all ten pairs")
    assert tuple(table) == names
    lowest = [table[r]["mean of lowest 10%"] for r in names]
    percentile = [table[r]["10th percentile"] for r in names]
    assert lowest == pytest.approx([84.19, 89.30, 90.40, 90.62], abs=0.0051)
    assert percentile == pytest.approx([85.65, 90.67, 92.09, 92.50], abs=0.0051)
    assert [table[r]["coverage"] for r in names] == pytest.approx([90.09, 94.00, 94.22, 94.53],
                                                                  abs=0.0051)
    assert [table[r]["in 94-96"] for r in names] == [21, 52, 115, 136]
    ordered = np.sort(data.one_pair[:, lo.COVERAGE])
    assert lowest[2] == pytest.approx(ordered[:21].sum() / 21)
    assert percentile[2] == pytest.approx((ordered[20] + ordered[21]) / 2)


def test_the_command_writes_both_tables(tmp_path, capsys):
    assert lo.main(["--smoke", "--by-group", "--out", str(tmp_path)]) == 0
    printed = capsys.readouterr().out
    for text in ("16 of 19", "13 of 15", "14 of 17", "2 of 6", "90.40", "92.09"):
        assert text in printed
    with open(tmp_path / "leave_one_group_out.csv", newline="") as handle:
        assert len(list(csv.DictReader(handle))) == 19 + 15 + 17 + 6
    with open(tmp_path / "equal_width_tail.csv", newline="") as handle:
        assert len(list(csv.DictReader(handle))) == 4
