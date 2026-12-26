"""The certificate for nested least squares, and the two scripts that read recorded comparisons."""

import json
import random
import shutil
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from reproduce import nested_ols_uniform_certificate as certificate
from reproduce import paired_decisions
from reproduce import xu2026_same_data_comparison as comparison
from reproduce.nested_ols_certificate import cert2, gentab, integer, lowD

TABLES = certificate.HERE / "tab"
RECORDED = json.loads((certificate.HERE / "bounds.json").read_text(encoding="utf-8"))
Z2 = Fraction(41, 20) ** 2


@pytest.fixture(scope="module")
def program(tmp_path_factory):
    found = certificate.compile_c(tmp_path_factory.mktemp("certv2"))
    if found is None:
        pytest.skip("no gcc, or a processor without AVX2")
    return found


def test_all_four_tables_are_rebuilt_byte_for_byte(tmp_path):
    found = gentab.write(tmp_path)
    assert set(found) == {"x_g.bin", "y1_128.bin", "w2_5_128.bin", "F_2.bin"}
    assert found["x_g.bin"].startswith("4e69e0e914bf36a5")
    assert found["y1_128.bin"].startswith("272ff04b0237f04f")
    assert found["w2_5_128.bin"].startswith("62c01245399b8354")
    assert found["F_2.bin"].startswith("3211329828f64753")
    for name in found:
        assert (tmp_path / name).read_bytes() == (TABLES / name).read_bytes()


def test_a_changed_table_is_refused(tmp_path):
    data = bytearray((TABLES / "F_2.bin").read_bytes())
    data[-1] ^= 1
    (tmp_path / "F_2.bin").write_bytes(data)
    with pytest.raises(ValueError, match="not the table"):
        gentab.read(tmp_path / "F_2.bin")


def test_the_tables_are_upper_bounds():
    stats = pytest.importorskip("scipy.stats")
    F = gentab.read(TABLES / "F_2.bin")
    k = np.arange(len(F) - 2)
    exact = -np.expm1(-k / 256)
    assert np.all(np.array(F[2:]) >= exact * (1 - 1e-15)) and np.allclose(F[2:], exact, atol=1e-15)
    for name, skip, law in [("y1_128.bin", 1, stats.chi2(1)), ("w2_5_128.bin", 2, stats.chi2(8))]:
        table = gentab.read(TABLES / name)
        n = int(table[0])
        nodes = np.array(table[skip:skip + n + 1]) * (4 if skip == 2 else 1)
        mass = np.array(table[skip + n + 1:-1])
        assert np.all(mass >= np.diff(law.cdf(nodes)) - 1e-15)
        assert 1 <= sum(mass) + table[-1] < 1.00001


def limit(x, t, y, w):
    """R: the interval misses if and only if H < R."""
    return Fraction(8, 5) * ((x * t + y - w) ** 2 / Z2 - t * t - y) - Fraction(7, 5) * w


def test_the_miss_event_is_the_one_of_the_interval():
    draw = random.Random(0)
    for _ in range(500):
        x, tau, root, a, h = (Fraction(draw.randint(-4000, 4000), 1000) for _ in range(5))
        y, a, h, t = root**2, abs(a) * 4, abs(h), x + tau
        variance = t * t + y + a * Fraction(7, 32) + h * Fraction(5, 8)
        missed = (x * t + y - a / 4) ** 2 > Z2 * variance
        assert missed == (h < limit(x, t, y, a / 4))


def test_the_integer_bound_of_a_cell_is_not_below_the_function():
    T = integer.Tables(TABLES)
    draw = random.Random(1)
    d1, d2 = 512 * 6, 512 * 6 + 128
    for _ in range(12):
        i = draw.randrange(len(T.u))
        u = T.u[i]
        corners = integer._corners(T, u, d1, d2)
        for _ in range(200):
            j, k = draw.randrange(corners.shape[1]), draw.randrange(corners.shape[0])
            y = Fraction(draw.randint(j * j * 100, (j + 1) ** 2 * 100), 100 << 14)
            w = Fraction(draw.randint(k * k * 100, (k + 1) ** 2 * 100), 100 << 14)
            t = Fraction(u + draw.randint(d1, d2), 512)
            assert 5 * integer.B * limit(Fraction(u, 512), t, y, w) <= int(corners[k, j])


def test_the_recorded_blocks_have_no_gap_and_stay_below_the_claim():
    count, most = certificate.check_cover(RECORDED["segments"])
    assert count == 74 and most < Fraction("0.04358")
    assert [len(segment["blocks"]) for segment in RECORDED["segments"]] == [24, 11, 9, 30]


def test_a_gap_is_found():
    segments = json.loads(json.dumps(RECORDED["segments"]))
    del segments[1]["blocks"][3]
    with pytest.raises(ArithmeticError, match="gap"):
        certificate.check_cover(segments)


def test_the_block_with_the_largest_bound(program):
    found = certificate.run_c(program, TABLES, 6.75, 7)
    assert found["blocks"][0][:2] == [6.75, 7]
    assert abs(found["max_upper_bound"] - 0.0435706368) < 1e-10 and found["evaluations"] == 1


def test_the_same_block_in_integers(tmp_path):
    program = certificate.compile_integer(tmp_path)
    if program is None:
        pytest.skip("no gcc; the integers of numpy take minutes for one block")
    value = certificate.run_integer_c(program, TABLES, 6.75, 7, 4)
    assert value == 46_784_656 < 0.04358 * 2**30


def test_the_two_integer_programs_agree(tmp_path):
    program = certificate.compile_integer(tmp_path)
    if program is None:
        pytest.skip("no gcc; the integers of numpy take minutes for one block")
    tables = {name: gentab.read(TABLES / name) for name in gentab.SHA256}
    with pytest.raises(ArithmeticError, match="multiples of 1/512"):
        certificate.run_integer_c(program, TABLES, 0, 0.001)
    for name, table in tables.items():
        np.array(table, dtype="<f8").tofile(tmp_path / name)
    whole = integer.Tables(TABLES)
    short = 24  # rows of cells of w; the others get mass 0 in the copy, so both sums are short
    raw = np.array(tables["w2_5_128.bin"])
    count = int(raw[0])
    raw[count + 3 + short:] = 0
    raw.astype("<f8").tofile(tmp_path / "w2_5_128.bin")
    for low, high in [(0, 0.25), (6.75, 7), (56, 64)]:
        rows = integer._rows(whole, int(512 * low), int(512 * high), 0, short)
        expected = integer.up_over(int(whole.mw[:short] @ rows), integer.P)
        assert certificate.run_integer_c(program, tmp_path, low, high, 2) == expected


@pytest.mark.slow
def test_the_whole_certificate(program, tmp_path, capsys):
    out = tmp_path / "bounds.json"
    assert certificate.main(["--rebuild-tables", "--method", "c", "--out", str(out)]) == 0
    text = capsys.readouterr().out
    assert text.endswith("PASS\n") and "3211329828f64753" in text
    assert "||beta||_2 <= 1 is at most 4.358%" in text
    found = json.loads(out.read_text(encoding="utf-8"))
    assert found["blocks"] == 74 and found["max_upper_bound"] == "0.0435706368"


def test_the_way_without_a_compiler(monkeypatch, tmp_path):
    monkeypatch.setattr(shutil, "which", lambda name: None)
    assert certificate.compile_c(tmp_path) is None
    recorded = RECORDED["segments"]  # the integers themselves are tested above
    monkeypatch.setattr(certificate, "run_integer", lambda tables, jobs, program: recorded)
    found = certificate.certify(TABLES, "auto", 1)
    assert found["method"] == "integer" and float(found["max_upper_bound"]) < 0.04358
    with pytest.raises(RuntimeError, match="--method integer"):
        certificate.certify(TABLES, "c", 1)


@pytest.mark.parametrize("program", [None, Path("int_cert74")])
def test_the_slow_way_is_announced_on_the_error_stream(program, monkeypatch, capsys):
    monkeypatch.setattr(certificate, "ProcessPoolExecutor", certificate.ThreadPoolExecutor)
    monkeypatch.setattr(certificate, "_integer_block", lambda task: 1)
    monkeypatch.setattr(certificate, "run_integer_c", lambda *options: 1)
    segments = certificate.run_integer(TABLES, 1, program)
    assert certificate.check_cover(segments)[1] == Fraction(1, 1 << 30)
    done = capsys.readouterr()
    assert done.out == ""
    if program:
        assert done.err == ""
    else:
        assert done.err.count("\n") == 1
        assert "no usable C compiler" in done.err and "takes much longer" in done.err


def test_the_tail_and_the_fixed_multiple():
    assert Fraction("0.04216139") < certificate.tail_bound() < Fraction("0.04216140")
    null = lowD.lower_bound("2.77")
    assert null > Fraction("0.05") and lowD.rounded_down(null) == "0.05038696126"
    assert Fraction(205, 277) < Fraction("0.7401")


def test_the_second_method_agrees_on_one_block():
    pytest.importorskip("scipy")
    value = cert2.bound(cert2.Grid(), 4.875, 4.90625)
    assert 0.0428 < value < 0.05 and abs(value - 0.04749344957398861) < 1e-12


# ------------------------------------------------------------------------- recorded comparisons
def test_the_comparison_on_the_same_data(capsys):
    assert comparison.main() == 0
    data = comparison.load()
    for setting, (coverage, ratio) in zip(data["paired"], comparison.STATED, strict=True):
        row = comparison.paired_row(setting)
        assert tuple(round(share, 2) for share in row["coverage"].values()) == coverage
        assert round(row["ratio"], 6) == ratio
    assert "re-implementation" in data["paired"][2]["source"]
    ratios = [row["ratio"] for row in comparison.transition_rows(data["transition"])]
    assert [row["h"] for row in data["transition"]["rows_by_h"]] == [0, 2, 4.5, 8, 50]
    assert ratios == sorted(ratios, reverse=True) and round(ratios[0], 4) == 1.5449
    page = Path(comparison.__file__).with_suffix(".md").read_text(encoding="utf-8")
    for coverage, ratio in comparison.STATED:
        assert f"{ratio:.6f}" in page and all(f"{share:.2f}%" in page for share in coverage)
    assert "PASS" in capsys.readouterr().out


def test_counts_that_do_not_add_up_are_refused():
    setting = comparison.load()["paired"][0]
    setting["methods"]["OneFit"]["covered"] += 1
    with pytest.raises(ValueError, match="add up"):
        comparison.paired_row(setting)


def test_the_decisions_of_the_paper(capsys):
    assert paired_decisions.main() == 0
    text = capsys.readouterr().out
    for line in ("+1,765 correct, +4 wrong", "+22 correct, -4 wrong", "-284 correct, -64 wrong"):
        assert line in text
    front = (Path(__file__).resolve().parents[1] / "README.md").read_text(encoding="utf-8")
    assert all(number in front for number in ("+1,765", "+22", "-284", "4.52"))
    from cvtrace import mu_bound

    assert round(1 + mu_bound(10, 200), 2) == 4.52
    assert round(1 + mu_bound(10, 200), 6) == 4.516494 and "4.516494" in front
    page = Path(certificate.__file__).with_suffix(".md").read_text(encoding="utf-8")
    for text in (front, page):
        assert "||beta||_2 <= 1" in text and "at most 4.358%" in " ".join(text.split())
        assert "every size" not in text
