"""The examples run, and their notebooks hold the same code and real output."""

import json
import runpy
import sys
from importlib.machinery import ModuleSpec
from importlib.util import module_from_spec
from pathlib import Path

import numpy as np
import pytest

from cvtrace import swap_bar

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
tools = runpy.run_path(str(EXAMPLES / "make_notebooks.py"))


@pytest.mark.parametrize("name", tools["SCRIPTS"])
def test_example_runs(name, capsys):
    runpy.run_path(str(EXAMPLES / f"{name}.py"), run_name="__main__")
    assert "95% interval" in capsys.readouterr().out


def test_trainer_example_runs_with_transformers_but_without_accelerate(capsys, monkeypatch):
    pytest.importorskip("torch")

    class TrainingArguments:
        def __init__(self, **options):
            raise ImportError("Using the `Trainer` with `PyTorch` requires `accelerate>=1.1.0`")

    transformers = module_from_spec(ModuleSpec("transformers", None))
    transformers.Trainer, transformers.TrainingArguments = object, TrainingArguments
    monkeypatch.setitem(sys.modules, "transformers", transformers)
    monkeypatch.setitem(sys.modules, "accelerate", None)
    runpy.run_path(str(EXAMPLES / "torch_3_trainer.py"), run_name="__main__")
    assert "95% interval" in capsys.readouterr().out


@pytest.mark.parametrize("name", tools["SCRIPTS"])
def test_notebook_is_the_script(name):
    script = EXAMPLES / f"{name}.py"
    assert tools["same_code"](script), "run python examples/make_notebooks.py"
    data = json.loads(script.with_suffix(".ipynb").read_text(encoding="utf-8"))
    assert data["nbformat"] == 4
    code = [cell for cell in data["cells"] if cell["cell_type"] == "code"]
    assert [cell["execution_count"] for cell in code] == list(range(1, len(code) + 1))
    printed = "".join("".join(out["text"]) for cell in code for out in cell["outputs"])
    assert "95% interval" in printed and "Error" not in printed


def test_archived_predictions(tmp_path, capsys, monkeypatch):
    """The files of the archive, with its two ways to quote and the lines in any order."""
    rng = np.random.default_rng(0)
    folds = np.stack([rng.permutation(np.arange(60) % 5) for _ in range(5)])
    wrong = [rng.random((5, 60)) < share for share in (0.1, 0.4)]
    names, words = [], (("'good, very'", "'it\\'s bad'"), ("good", "bad"))
    for table, (yes, no), data in zip(wrong, words, ("@data", "@DATA"), strict=True):
        lines = [f"{r},{folds[r, i]},{i + 7},0.5,{no if table[r, i] else yes},{yes}"
                 for r, i in rng.permutation([(r, i) for r in range(5) for i in range(60)])]
        head = ["% comment", "@relation 'predictions'", "@attribute repeat NUMERIC",
                "@ATTRIBUTE fold NUMERIC", '@attribute "row_id" NUMERIC',
                "@attribute 'confidence.good, very' NUMERIC", "@attribute prediction {a, b}",
                "@attribute correct {a, b}", "", data]
        names.append(tmp_path / f"{len(names)}.arff")
        names[-1].write_text("\n".join(head + lines) + "\n", encoding="utf-8")
    script = EXAMPLES / "reread_openml.py"
    losses, read = runpy.run_path(str(script))["tables"](names[0].read_text(encoding="utf-8"))
    assert np.array_equal(losses, wrong[0]) and np.array_equal(read, folds)

    monkeypatch.setattr(sys, "argv", [script.name, "--file", *map(str, names)])
    runpy.run_path(str(script), run_name="__main__")
    out, bar = capsys.readouterr().out, swap_bar(wrong[0] * 1.0 - wrong[1], folds)
    assert f"95% interval [{-100 * bar['high']:.1f}, {-100 * bar['low']:.1f}]" in out
    assert "the first run is better" in out


def test_simulation_of_the_front_page():
    pytest.importorskip("joblib")
    figure = runpy.run_path(str(EXAMPLES / "readme_figure.py"))
    ends = figure["one_run"](0)
    assert ends.shape == (len(figure["METHODS"]), 2)
    length = ends[:, 1] - ends[:, 0]
    assert length[3] > 1.2 * length[0] and (ends[:, 0] < ends[:, 1]).all()
