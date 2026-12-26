"""What the source says about itself: files that it names, and how far its promises go."""

import re
from pathlib import Path

import pytest

import cvtrace

ROOT, SOURCE = Path(__file__).resolve().parents[1], Path(cvtrace.__file__).resolve().parent
TEXTS = {path: path.read_text(encoding="utf-8") for path in sorted(SOURCE.rglob("*.py"))}


def test_documents_that_the_source_names_exist():
    named = {name for text in TEXTS.values() for name in re.findall(r"[\w/.]*\w\.md\b", text)}
    places = ROOT, ROOT / "docs"
    assert named and not [n for n in named if not any((place / n).exists() for place in places)]
    assert not [path.name for path, text in TEXTS.items() if re.search(r"\bREADME\b", text)]


def test_no_interval_is_called_wide_enough():
    """The theorems for every number of rows are about the variance on average, not coverage."""
    assert not [path.name for path, text in TEXTS.items() if "wide enough" in text]
    for name in ("cross_val_ci", "onefit_bar", "swap_bar"):
        words = " ".join(getattr(cvtrace, name).__doc__.split())
        assert "on average not below" in words, name


def test_help_of_the_command_line(capsys):
    from cvtrace.cli import main

    with pytest.raises(SystemExit) as stop:
        main(["--help"])
    assert stop.value.code == 0
    words = " ".join(capsys.readouterr().out.split())
    assert "account for the covariance between folds" in words
