"""The scripts of the main figures and tables run as a reader runs them, and print the numbers."""

import csv
import json
import shutil
import subprocess
import sys
import zipfile
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from reproduce import (
    _calls,
    f4_onesided_direction,
    nested_cv_comparison,
    paired_decisions,
    paper_figures,
)
from reproduce import nested_ols_uniform_certificate as certificate
from reproduce import xu2026_same_data_comparison as xu2026

ROOT = Path(__file__).resolve().parents[1]


def run(tmp_path, script, *options):
    """From another directory, without ``reproduce`` on the path."""
    done = subprocess.run(
        [sys.executable, "-B", str(ROOT / "reproduce" / script), *options],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert done.returncode == 0, done.stdout[-3000:] + done.stderr[-3000:]
    assert "FAIL" not in done.stdout and "PASS: " in done.stdout
    return " ".join(done.stdout.split())


SCRIPTS = {
    ("paired_decisions.py",): (
        "2,100 / 1",
        "1,730 / 0",
        "2,368 / 2",
        "2,710 / 3",
        "(22, 370, -6, -342)",
        "((0, 0), (1558, 0))",  # Proposition 6.1
        "correct, all: (0.21, -0.45, 0.88)",
        "wrong, all: (-0.038, -0.1, 0.01)",
        "8,569 / 70",
        "8,447 / 31",
        "8,853 / 134",
        "10,250 / 770",
        "4,333 / 31",
        "4,353 / 26",
        "(-20, -50.0, 15.0)",
        "4,236 / 39",
        "4,094 / 5",
        "(142, 2.0, 320.0)",
        "(18091, 62.8, 7.39, 0)",
        "[[8569, 0, 0], [0, 70, 0], [103, 22, 20036]]",
        "156,151 / 588",
        "30,396 / 249",
        "159,340 / 590",
        "33,386 / 259",
        "(62.88, 0.17)",
        "(62.98, 0.17)",
        "[2.56, 0.04, 1.02, 6.93]",
        "[0.93, 0.27, 3.07, 12.4]",
        "[1.33, 0.11, 1.36, 8.49]",
        "[1.8, 0.1, 1.46, 8.38]",
        "[3.31, 1.82, 3.1, 10.93]",
        "[3.44, 2.31, 3.06, 10.81]",
        "[3.19, 1.33, 3.15, 11.05]",
        "[4.07, 0.01, 0.85, 6.78]",
        "[4.1, 0.01, 0.83, 6.84]",
        "(64, 46, 5, 4)",
        "-158, 1.075",
        "204, 0.765",
        "206, 0.765",
    ),
    ("f4_onesided_direction.py",): (
        "OneFit: (4, 1.4, 0.5, 3.5, 10, 0.8)",
        "fixed 1.453: (15, 5.2, 3.2, 8.5, 23, 1.9)",
        "within-fold: (54, 18.9, 14.8, 23.8, 97, 8.0)",
        "Nadeau-Bengio: (18, 6.3, 4.0, 9.7, 25, 2.1)",
        "(17, 5.9, 3.7, 9.3, 22, 1.8)",
        "(29, 10.1, 7.2, 14.2, 42, 3.5)",
        "same guarantee: (1, 0.3, 0.1, 2.0, 1, 0.1)",
        "(865, 9047, 9.6, 0.43)",
        "(641, 654, 98.0, 0.32)",
    ),
    ("nested_cv_comparison.py",): (
        "[(477, 1, 29), (481, 1, 21), (629, 1, 65)]",
        "[(195, 0, 20), (128, 0, 7), (222, 0, 33)]",
        "[(0, 1, 2), (1, 1, 5), (0, 1, 7)]",
        "[(282, 0, 7), (352, 0, 9), (407, 0, 25)]",
        "(176, 19, 46)",
        "in %: 79.3",
        "in %: 87.8",
        "(67, 94, 71.3)",
        "(142.672, 0.544, 248.2)",
        "(200.7, 0.803, 244.6)",
        "3 against 5 learners, NOT comparable",
        "groups and trials: (4, 400)",
        "ratios of the seconds, three decimals: 248.223",
        "ratios of the seconds, three decimals: 244.61 ",
        "lossless round-trip of per-trial ratios: True",
        "three decimals: 248.223",
        "three decimals: 244.61 ",
        "(142.672, 0.544, 248.223, 100, 2850)",
        "(200.7, 0.803, 244.61, 100, 2850)",
    ),
    ("xu2026_same_data_comparison.py",): (
        "83.50%",
        "95.30%",
        "98.10%",
        "0.995652",
        "0.923612",
        "1.184123",
        "83.36%",
        "98.35%",
        "19 / 146",
        "1.544854",
        "1.265130",
        "1.106342",
        "1.066434",
        "94.68%",
        "95.72%",
        "238 / 190",
        "1.047139",
        "85.25%",
        "95.25%",
        "94.95%",
        "3 paired designs, 5 sizes of the signal and 4 published coverages",
    ),
    ("paper_figures.py", "--verify-data"): (
        "4.516494",
        "ten folds: 11",
        "(64, 46, 5, 4)",
        "(64, 3147, 10.93)",
        "(46, 2739, 9.51)",
        "(5, 1117, 3.88)",
        "(4, 954, 3.31)",
        "(5, 894, 3.1)",
        "(4, 524, 1.82)",
        "(2541, 762, 70.0, 60, 58)",
        "(1.231, 0.689, 2.542)",
        "(0.129, 0.096, 0.19)",
        "(0.129, 0.095, 0.189)",
        "(818, 0, 28)",
        "(1388, 1, 62)",
        "(1389, 1, 61)",
        "(96, 8584, 55, 8872, 115)",
        "(68, 28)",
        "[-240, -60, -48, 0]",
        "[0.428, 0.93, 3.12]",
    ),
}


@pytest.mark.parametrize("command", SCRIPTS, ids=lambda command: command[0])
def test_the_script_prints_the_numbers_of_the_paper(command, tmp_path):
    text = run(tmp_path, *command)
    for number in SCRIPTS[command]:
        assert number in text, number


def test_the_stored_files_have_only_numbers_and_ascii_names():
    for name in _calls.SHA256:
        path = _calls.frozen(name)
        if path.suffix == ".csv":
            text = path.read_text(encoding="ascii")
            rows = list(csv.reader(text.splitlines()))
            assert len({len(row) for row in rows}) == 1 and "/" not in text
        else:
            for key, values in _calls.arrays(name).items():
                assert key.isascii() and values.dtype.kind in "iufU"
                if values.dtype.kind == "U":
                    assert all(value.isascii() and "/" not in value for value in np.unique(values))


def test_a_changed_file_is_refused(tmp_path, monkeypatch):
    data = (_calls.FROZEN / "nested_cv_timing.csv").read_bytes()
    (tmp_path / "nested_cv_timing.csv").write_bytes(data.replace(b"142.672", b"142.673"))
    monkeypatch.setattr(_calls, "FROZEN", tmp_path)
    with pytest.raises(ValueError, match="not the stored file"):
        _calls.table("nested_cv_timing.csv")


def test_perturbation_of_pertrial_timing_is_refused(tmp_path, monkeypatch):
    name = "nested_cv_timing_pertrial.csv"
    data = (_calls.FROZEN / name).read_bytes()
    assert len(_calls.table(name)) == 400
    changed = bytearray(data)
    at = data.index(b"143.484024")  # one digit of one trial
    changed[at] = ord("2")
    assert sum(a != b for a, b in zip(data, changed, strict=True)) == 1
    (tmp_path / name).write_bytes(changed)
    monkeypatch.setattr(_calls, "FROZEN", tmp_path)
    with pytest.raises(ValueError, match="not the stored file"):
        _calls.table(name)


def test_the_time_ratios_come_from_the_single_trials(monkeypatch, capsys):
    """With other seconds the script fails, although the stored summary is unchanged."""
    times = nested_cv_comparison.trial_times()
    assert {key: len(t["nested_sec"]) for key, t in times.items()} == dict.fromkeys(
        nested_cv_comparison.STATED_TIMES, 100
    )
    times["flights", 1000]["nested_sec"] = times["flights", 1000]["nested_sec"] * 1.01
    monkeypatch.setattr(nested_cv_comparison, "trial_times", lambda: times)
    assert nested_cv_comparison.main() == 1
    assert "FAIL median of the 100 ratios of the seconds" in capsys.readouterr().out


@pytest.mark.parametrize("change", [("trial_id", "13"), ("nested_fits", "2849")])
def test_a_repeated_trial_or_another_number_of_fits_is_refused(change, monkeypatch):
    table = _calls.table

    def changed(name):
        rows = table(name)
        if name == "nested_cv_timing_pertrial.csv":
            assert rows[0]["trial_id"] == "12" and rows[1]["trial_id"] == "13"
            rows[0][change[0]] = change[1]
        return rows

    monkeypatch.setattr(_calls, "table", changed)
    with pytest.raises(ValueError, match="flights"):
        nested_cv_comparison.trial_times()


def run_xu2026_copy(tmp_path, data):
    """The script as a file beside other stored results; returns its exit code and output."""
    (tmp_path / "frozen").mkdir()
    shutil.copy(xu2026.__file__, tmp_path)
    (tmp_path / "frozen" / "xu2026_same_data.json").write_text(json.dumps(data), encoding="utf-8")
    script = tmp_path / Path(xu2026.__file__).name
    done = subprocess.run([sys.executable, "-B", str(script)], capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def test_xu2026_transition_perturbation_exits_nonzero(tmp_path, monkeypatch, capsys):
    data = xu2026.load()
    row = data["transition"]["rows_by_h"][0]
    assert row["h"] == 0
    row["OneFit"]["mean_length"] *= 2
    bad = tmp_path / "bad_xu.json"
    bad.write_text(json.dumps(data), encoding="utf-8")
    assert xu2026.main(bad) == 1
    assert "FAIL: h = 0" in capsys.readouterr().out
    monkeypatch.setattr(xu2026, "ARCHIVE", bad)
    assert xu2026.main() == 1
    text = capsys.readouterr().out
    assert "FAIL" in text and "PASS" not in text
    code, text = run_xu2026_copy(tmp_path, data)
    assert code != 0 and "FAIL: h = 0" in text and "PASS" not in text


def test_the_copy_of_the_xu2026_script_passes_with_the_stored_results(tmp_path):
    code, text = run_xu2026_copy(tmp_path, xu2026.load())
    assert code == 0 and "PASS: " in text and "FAIL" not in text


@pytest.mark.parametrize("index", range(5))
@pytest.mark.parametrize("change", ["length", "tails", "coverage", "sum", "plain"])
def test_every_row_of_the_transition_is_compared(index, change, tmp_path, capsys):
    data = xu2026.load()
    row = data["transition"]["rows_by_h"][index]
    one = row["OneFit"]
    if change == "length":
        one["mean_length"] *= 1.00001
    elif change == "tails":
        one["target_below"], one["target_above"] = one["target_below"] + 1, one["target_above"] - 1
    elif change == "coverage":
        one["covered"], one["target_below"] = one["covered"] + 1, one["target_below"] - 1
    elif change == "sum":
        one["covered"] += 1
    else:
        plain = row["within-fold Wald"]
        plain["covered"], plain["target_above"] = plain["covered"] - 1, plain["target_above"] + 1
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps(data), encoding="utf-8")
    assert xu2026.main(bad) == 1
    assert "FAIL" in capsys.readouterr().out


@pytest.mark.parametrize("index", range(3))
@pytest.mark.parametrize("change", ["tails", "paired counts", "length variance"])
def test_every_paired_design_is_compared(index, change, tmp_path, capsys):
    data = xu2026.load()
    setting = data["paired"][index]
    pair = setting["onefit_against_plugin"]
    if change == "tails":
        for entry in setting["methods"].values():
            entry["target_below"] += 1
            entry["target_above"] -= 1
    elif change == "paired counts":
        pair["only_onefit_covers"] += 200
        pair["only_plugin_covers"] += 200
    else:
        setting["methods"]["OneFit"]["length_variance"] *= 2
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps(data), encoding="utf-8")
    assert xu2026.main(bad) == 1
    assert "FAIL" in capsys.readouterr().out


def test_a_missing_row_or_another_published_coverage_fails(tmp_path, capsys):
    short, other = xu2026.load(), xu2026.load()
    del short["transition"]["rows_by_h"][4]
    other["published"]["covered"]["Plug-in path"] += 1
    for data in (short, other):
        bad = tmp_path / "bad.json"
        bad.write_text(json.dumps(data), encoding="utf-8")
        assert xu2026.main(bad) == 1
        assert "FAIL" in capsys.readouterr().out


def test_the_certificate_script_accepts_its_tables_and_refuses_a_changed_bound(
    tmp_path, monkeypatch, capsys
):
    """The recorded blocks take the place of the minute of computation; all else is computed:
    the hashes of the tables, the cover of [0, 64], the tail and the bound for the multiple 2.77."""
    recorded = json.loads((certificate.HERE / "bounds.json").read_text(encoding="utf-8"))
    segments = recorded["segments"]
    monkeypatch.setattr(certificate, "compile_integer", lambda directory: None)
    monkeypatch.setattr(certificate, "run_integer", lambda tables, jobs, program: segments)
    assert certificate.main(["--method", "integer", "--jobs", "1"]) == 0
    text = capsys.readouterr().out
    for number in ("74 blocks", "0.0435706368", "0.0421613916", "0.05038696126", "4.358%"):
        assert number in text, number
    assert text.endswith("PASS\n") and "3211329828f64753" in text
    segments[2]["blocks"][0][2] = 0.0436
    assert certificate.main(["--method", "integer", "--jobs", "1"]) == 1
    done = capsys.readouterr()
    assert "FAIL" in done.err and "PASS" not in done.out


def test_a_wrong_number_makes_a_script_fail(monkeypatch, capsys):
    stated = {**f4_onesided_direction.STATED, "OneFit": (5, 1.7, 0.7, 4.0, 10, 0.8)}
    monkeypatch.setattr(f4_onesided_direction, "STATED", stated)
    assert f4_onesided_direction.main() == 1
    assert "FAIL OneFit" in capsys.readouterr().out


def test_a_fraction_of_the_mechanism_is_not_rounded_to_the_stated_integer(monkeypatch):
    half, exact = Fraction(1, 2), paper_figures.half_variance
    monkeypatch.setattr(paper_figures, "parity_flip", lambda: (1 + half, 2 + half, 1 + half))
    monkeypatch.setattr(paper_figures, "half_variance", lambda changes: exact(changes) + half)
    check = _calls.Checks()
    paper_figures.mechanism(check)
    assert check.failed == 3


def test_the_two_archives_of_the_seven_pairs_agree():
    data, older = paired_decisions.seven_pairs(), _calls.arrays("paired_decisions.npz")
    at = np.flatnonzero(paired_decisions.primary(data))
    assert (data["pair"][at] == older["pairs_name"]).all() and (
        data["rows"][at] == older["pairs_rows"]
    ).all()
    for name in ("estimate", "target", "target_error", "within", "reading"):  # it has 8 digits
        np.testing.assert_allclose(older[f"pairs_{name}"], data[name][at], rtol=1.5e-7, atol=1e-12)


def test_the_interval_is_the_one_of_the_package():
    from cvtrace import onefit_from_losses, planned_fold

    draw = np.random.default_rng(3)
    fold = np.repeat(np.arange(10), 20)
    rows = planned_fold(fold)
    a, b = draw.normal(size=200), draw.normal(size=200) + 0.3
    bar = onefit_from_losses(a, b, fold, a[rows] + draw.normal(size=len(rows)), b[rows], rows)
    half = paired_decisions.half_lengths(
        np.array([bar.within]), np.array([bar.reading]), np.array([10]), np.array([200])
    )
    assert half["OneFit"][0] == pytest.approx(bar.half) and bar.reading > 0
    assert half["within-fold"][0] == pytest.approx(1.959964 * np.sqrt(bar.within / 200))


def test_the_pool_interval_is_the_limit_of_the_resampling():
    sums = np.array([-100.0, -40, -10, 0, 5, 20, 60, 140])
    low, high = _calls.pool_interval(sums)
    totals = np.random.default_rng(1).multinomial(8, np.full(8, 1 / 8), 400_000) @ sums
    assert np.mean(totals < low) <= 0.0265 and np.mean(totals <= low) >= 0.0235
    assert np.mean(totals < high) <= 0.9765 and np.mean(totals <= high) >= 0.9735


def test_rates_are_rounded_from_the_counts():
    assert _calls.per100(590, 200_000) == 0.30 and _calls.per100(249, 200_000) == 0.12
    assert _calls.per100(-342, 4500) == -7.6 and _calls.per100(0, 5) == 0


def test_the_slides_have_no_bitmap_and_no_name(tmp_path, capsys):
    pytest.importorskip("pptx")
    assert paper_figures.main(["--render-pptx", str(tmp_path)]) == 0
    files = sorted(tmp_path.glob("*.pptx"))
    assert [file.stem for file in files] == sorted(paper_figures.FILES.values())
    for file in files:
        with zipfile.ZipFile(file) as archive:
            assert not any(name.startswith("ppt/media/") for name in archive.namelist())
            slide = archive.read("ppt/slides/slide1.xml").decode()
            about = archive.read("docProps/core.xml").decode()
        assert "<p:pic>" not in slide and "<dc:creator></dc:creator>" in about.replace(
            "<dc:creator/>", "<dc:creator></dc:creator>"
        )
