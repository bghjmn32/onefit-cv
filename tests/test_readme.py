"""The code blocks of the research guide run as written."""

import re
from pathlib import Path

README = Path(__file__).resolve().parents[1] / "docs" / "RESEARCH_GUIDE.md"


def test_python_blocks_run_in_order(capsys):
    blocks = re.findall(r"```python\n(.*?)```", README.read_text(encoding="utf-8"), re.S)
    assert len(blocks) == 5
    assert len(blocks[0].strip().splitlines()) == 5
    scope = {}
    for block in blocks:
        exec(compile(block, "README.md", "exec"), scope)
    assert (scope["forest"].n_base_fits, scope["forest"].n_extra_fits) == (5, 0)
    assert (scope["network"].n_base_fits, scope["network"].n_extra_fits) == (5, 5 * 4 * 2)
    assert scope["errors"].interval_report().branch == "zero_bridge"
    assert scope["result"].interval()[0] < scope["result"].estimate
    assert abs(scope["kernel_result"].C - scope["result"].C) < 1e-6
    assert 0 <= scope["test"].p_value <= 1


def test_names_in_the_theorem_table_exist():
    import cvtrace
    from cvtrace import baselines, core, models
    from cvtrace.models import lasso, neural, selection

    text = README.read_text(encoding="utf-8")
    table = text.split("| Result | Statement implemented | Function |")[1].split("\n\n")[0]
    places = (cvtrace, core, models, lasso, neural, selection, baselines)
    for name in re.findall(r"`([\w.]+)(?:\([^`]*\))?`", table):
        first, *rest = name.removeprefix("core.").removeprefix("models.").split(".")
        item = next((getattr(p, first) for p in places if hasattr(p, first)), None)
        assert item is not None, name
        for part in rest:
            item = getattr(item, part)
