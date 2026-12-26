"""Paired coverage of adaptive and preset fits, with equal weight per setting."""

import pytest

from reproduce import adaptive_vs_preset as comparison


@pytest.mark.parametrize("fits, differences, errors", [
    ("2", [2.10, 1.80, 2.50, 2.78, 0.17, -0.47], [0.33, 0.44, 0.50, 0.34, 0.40, 0.31]),
    ("4", [1.62, 2.13, 3.30, 2.98, 0.50, -0.36], [0.33, 0.42, 0.49, 0.34, 0.40, 0.36]),
])
def test_paired_results(fits, differences, errors):
    data = comparison.load()
    pairs = {"t3": 5000, "t20": 3000, "ridge": 3000, "ols": 5000, "news": 3000, "spam": 1925}
    assert {name: row["repetitions"] for name, row in data.items()} == pairs
    for name, delta, se in zip(pairs, differences, errors, strict=True):
        row = data[name][fits]
        diff = row["adaptive"]["coverage_pct"] - row["preset"]["coverage_pct"]
        assert diff == pytest.approx(delta, abs=0.005)
        assert row["paired_se_pp"] == pytest.approx(se, abs=0.005)


def test_both_budgets_and_equal_weight_means(capsys):
    comparison.main()
    two, four = capsys.readouterr().out.split("4-fit comparison")
    assert "2-fit comparison" in two
    for output, adaptive, preset, delta in [
        (two, "92.33%", "90.86%", "+1.48"),
        (four, "93.06%", "91.36%", "+1.69"),
    ]:
        assert adaptive in output and preset in output
        assert f"Mean paired difference: {delta} pp" in output
