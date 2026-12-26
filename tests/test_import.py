"""``import cvtrace`` is fast, loads no optional package, and offers every public name."""

import ast
import os
import subprocess
import sys
from pathlib import Path

import pytest

import cvtrace

SOURCE = Path(cvtrace.__file__).resolve().parent


def run(code):
    return subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=True,
                          env={**os.environ, "PYTHONPATH": str(SOURCE.parent)}).stdout.split()


def test_import_is_light_and_fast():
    code = ("import sys, time; t = time.perf_counter(); import cvtrace;"
            "s = time.perf_counter() - t; print(min(s, 9), *(m for m in "
            "('torch', 'sklearn', 'pandas', 'scipy') if m in sys.modules))")
    seconds, *loaded = min((run(code) for _ in range(3)), key=lambda out: float(out[0]))
    assert loaded == [] and float(seconds) < 0.5


def test_main_functions_do_not_load_torch():
    found = "print('torch' in sys.modules, 'pandas' in sys.modules)"
    loaded = run("import sys; from cvtrace import audit, compare, cross_val_ci, selfcheck;" + found)
    alone = run("import sys, sklearn, scipy.stats;" + found)  # scikit-learn may load pandas itself
    assert loaded == ["False", alone[1]]


@pytest.mark.parametrize("name", cvtrace.__all__)
def test_every_public_name_has_a_description(name):
    item = getattr(cvtrace, name)
    assert item.__doc__ and name in dir(cvtrace)


def test_type_checkers_see_the_same_names():
    tree = ast.parse((SOURCE / "__init__.py").read_text(encoding="utf-8"))
    block = next(node for node in tree.body if isinstance(node, ast.If))
    names = [alias.asname for node in block.body for alias in node.names]
    assert sorted(names) == cvtrace.__all__
    assert (SOURCE / "py.typed").exists()


def test_unknown_names_raise_the_usual_error():
    with pytest.raises(AttributeError, match="no attribute 'cross_val_cl'"):
        _ = cvtrace.cross_val_cl
    assert not hasattr(cvtrace, "torch_module_that_does_not_exist")
    for module in ("core", "echo", "units", "api", "bridge", "paired_score"):
        assert getattr(cvtrace, module).__name__ == f"cvtrace.{module}"
