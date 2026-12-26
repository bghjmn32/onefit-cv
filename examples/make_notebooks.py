"""Turn the example scripts into notebooks of the same name, with their printed output.

    python examples/make_notebooks.py          write all of them, about ten seconds
    python examples/make_notebooks.py --check  only compare their code with that of the scripts

A line ``# %%`` starts a cell and ``# %% [markdown]`` a cell of text. Jupyter is not needed.
"""

import contextlib
import io
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = ("compare_boosted_trees", "one_more_fit", "grouped_patients", "audit_old_predictions",
           "repeated_cross_validation", "custom_training_function", "all_fits_at_once")


def cells(script: Path) -> list[tuple[str, str]]:
    """Kind and text of every cell of a script."""
    found = []
    for line in script.read_text(encoding="utf-8").splitlines():
        if line.startswith("# %%"):
            found.append(("markdown" if "[markdown]" in line else "code", []))
        else:
            found[-1][1].append(line)
    out = []
    for kind, lines in found:
        if kind == "markdown":
            lines = [line.removeprefix("#").removeprefix(" ") for line in lines]
        out.append((kind, "\n".join(lines).strip("\n")))
    return out


def notebook(script: Path, run: bool = True) -> dict:
    """The notebook of a script, with the output of its cells if ``run`` is true."""
    out, scope, count = [], {"__name__": "__main__"}, 0
    for i, (kind, text) in enumerate(cells(script)):
        cell = {"cell_type": kind, "id": f"cell-{i:02d}", "metadata": {},
                "source": text.splitlines(keepends=True)}
        if kind == "code":
            count += 1
            printed = io.StringIO()
            if run:
                with contextlib.redirect_stdout(printed):
                    exec(compile(text, script.name, "exec"), scope)
            stream = {"name": "stdout", "output_type": "stream",
                      "text": printed.getvalue().splitlines(keepends=True)}
            cell |= {"execution_count": count, "outputs": [stream] if printed.getvalue() else []}
        out.append(cell)
    kernel = {"display_name": "Python 3", "language": "python", "name": "python3"}
    return {"cells": out, "metadata": {"kernelspec": kernel, "language_info": {"name": "python"}},
            "nbformat": 4, "nbformat_minor": 5}


def same_code(script: Path) -> bool:
    """Whether the notebook next to a script has the same cells."""
    stored = json.loads(script.with_suffix(".ipynb").read_text(encoding="utf-8"))["cells"]
    return [(cell["cell_type"], "".join(cell["source"])) for cell in stored] == cells(script)


def main():
    scripts = [HERE / f"{name}.py" for name in SCRIPTS]
    if "--check" in sys.argv[1:]:
        stale = [script.stem for script in scripts if not same_code(script)]
        sys.exit(f"run examples/make_notebooks.py, these are out of date: {stale}" if stale else 0)
    for script in scripts:
        text = json.dumps(notebook(script), indent=1, ensure_ascii=False)
        script.with_suffix(".ipynb").write_text(text + "\n", encoding="utf-8")
        print(script.with_suffix(".ipynb").name)


if __name__ == "__main__":
    main()
