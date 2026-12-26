"""The tutorials run and check themselves, and their page quotes what they print."""

import os
import re
import runpy
import subprocess
import sys
from pathlib import Path

import pytest

TUTORIALS = Path(__file__).resolve().parents[1] / "tutorials"
NAMES = sorted(path.name for path in TUTORIALS.glob("0*.py"))
REPORT = "05_pandas_summary_report.py"


def run(name, *options):
    environment = os.environ | {"OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1"}
    source = TUTORIALS.parent / "src"
    if source.is_dir() and "site-packages" not in __import__("cvtrace").__file__:
        environment["PYTHONPATH"] = str(source)  # tests of a checkout that is not installed
    return subprocess.run([sys.executable, str(TUTORIALS / name), *options], capture_output=True,
                          text=True, timeout=600, env=environment)


def shape(line):
    """A printed line without its numbers, which depend on the version of scikit-learn."""
    return re.sub(r"[-+]?\d[\d.,]*", "#", " ".join(line.split()))


def test_there_are_five():
    assert len(NAMES) == 5 and NAMES[-1] == REPORT


@pytest.mark.slow
@pytest.mark.parametrize("name", NAMES)
def test_workflow_checks_itself(name):
    if name == REPORT:
        pytest.importorskip("pandas")
    done = run(name, "--test")
    assert done.returncode == 0, done.stderr[-2000:]
    printed = done.stdout.splitlines()
    assert printed[-1] == "all checks passed" and "skipped" not in done.stdout
    page = (TUTORIALS / "README.md").read_text(encoding="utf-8")
    block = page.split(f"**{name[:2]}.**")[1].split("```text\n")[1].split("```")[0].splitlines()
    assert 2 <= len(block) and {shape(line) for line in block} <= {shape(line) for line in printed}


def test_the_report_without_pandas_says_so(monkeypatch, capsys):
    monkeypatch.setitem(sys.modules, "pandas", None)  # import pandas now fails, installed or not
    monkeypatch.setattr(sys, "argv", [REPORT, "--test"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(TUTORIALS / REPORT), run_name="__main__")
    assert not stop.value.code
    printed = capsys.readouterr().out
    assert printed.startswith("skipped:") and "pip install pandas" in printed
    assert "all checks passed" not in printed and len(printed.splitlines()) == 1


@pytest.mark.parametrize("name", NAMES)
def test_only_the_report_needs_more_than_the_package(name):
    needed = {line.split()[1].split(".")[0] for line in
              (TUTORIALS / name).read_text(encoding="utf-8").splitlines()
              if re.match(r"\s*(?:import|from) \w", line)}
    comes_along = {"cvtrace", "numpy", "scipy", "sklearn", "threadpoolctl"}
    extra = needed - comes_along - set(sys.stdlib_module_names)
    assert extra == ({"pandas"} if name == REPORT else set())
