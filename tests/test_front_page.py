"""The front page and the guides: the code runs, printed results are current, links work."""

import contextlib
import io
import re
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PAGES = [ROOT / name for name in (
    "README.md", "CHANGELOG.md", "CONTRIBUTING.md", "docs/API_REFERENCE.md",
    "docs/DEEP_LEARNING.md", "docs/MATHEMATICAL_GUARANTEES.md", "docs/ONE_MODEL.md",
    "docs/RESEARCH_GUIDE.md",
    "docs/README.md", "docs/REPRODUCIBILITY.md", "docs/USER_GUIDE.md", "examples/README.md",
    "reproduce/README.md", "tutorials/README.md",
    "reproduce/data_licences.md", "reproduce/five_intervals.md",
    "reproduce/lower_bound_certificate.md",
    "reproduce/nested_ols_uniform_certificate.md", "reproduce/xu2026_same_data_comparison.md")]


def shape(text):
    """Printed text without its numbers, which depend on the version of scikit-learn."""
    return [re.sub(r"[-+]?\d[\d.,]*", "#", line).rstrip() for line in text.strip().splitlines()]


@pytest.mark.parametrize("name, blocks", [
    ("README.md", 1), ("docs/ONE_MODEL.md", 1), ("docs/USER_GUIDE.md", 4)])
def test_code_runs_and_prints_what_the_page_shows(name, blocks):
    text = (ROOT / name).read_text(encoding="utf-8")
    code = re.findall(r"```python\n(.*?)```", text, re.S)
    shown = re.findall(r"```text\n(.*?)```", text, re.S)
    assert len(code) == len(shown) == blocks
    scope = {}
    for block, expected in zip(code, shown, strict=True):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            exec(compile(block, name, "exec"), scope)
        first, *rest = shape(out.getvalue())
        assert first == shape(expected)[0]
        assert [line[:19] for line in rest] == [line[:19] for line in shape(expected)[1:]]


def test_front_page_compares_two_learners_first():
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    top = "\n".join(text.splitlines()[:52])
    blocks = re.findall(r"```(python|py|bash|text)\n(.*?)```", top, re.S)
    assert [kind for kind, _ in blocks] == ["bash", "python", "text"]
    assert "pip install" in blocks[0][1] and "cv=10" in blocks[1][1]
    assert len([line for line in blocks[1][1].splitlines() if line.strip()]) <= 16
    assert "## When it applies" in text and "## When it does not" in text


def test_the_verdict_of_the_front_page_follows_from_the_interval():
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    shown = re.search(r"```text\n(.*?)```", text, re.S).group(1).splitlines()
    assert len(shown) == 2
    for line in shown:
        estimate, low, high = map(float, re.findall(r"[-+]\d\.\d+", line))
        verdict = "A is ahead" if low > 0 else "B is ahead" if high < 0 else "undecided"
        assert low < estimate < high and line.endswith(verdict)


def test_the_page_on_one_model_starts_with_the_point():
    lines = (ROOT / "docs" / "ONE_MODEL.md").read_text(encoding="utf-8").splitlines()
    top = "\n".join(lines[:55])
    assert "images/repeated-cv.png" in top
    blocks = re.findall(r"```(python|py|bash)\n(.*?)```", top, re.S)  # one for every reader
    assert [kind for kind, _ in blocks] == ["python", "py", "bash"]
    for kind, block in blocks:
        assert len([line for line in block.splitlines() if line.strip()]) <= 11, kind
    page = "\n".join(lines)
    assert "| 95% error bar | contains the true error | extra fits | length |" in page
    assert "images/coverage-dark.svg" in page and "images/coverage-light.svg" in page


def test_the_other_code_of_the_page_on_one_model_runs(tmp_path):
    """The loop over ``RepeatedKFold``, and a file of predictions as it is described."""
    import numpy as np

    from cvtrace.cli import main

    text = (ROOT / "docs" / "ONE_MODEL.md").read_text(encoding="utf-8")
    first = re.search(r"```python\n(.*?)```", text, re.S).group(1)
    loop = re.search(r"```py\n(.*?)```", text, re.S).group(1)
    scope = {}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile(first, "ONE_MODEL.md", "exec"), scope)
        exec(compile(loop.replace("RandomForestRegressor()", "RandomForestRegressor(5)"),
                     "ONE_MODEL.md", "exec"), scope)
    assert scope["bar"]["low"] < scope["bar"]["estimate"] < scope["bar"]["high"]
    assert scope["bar"]["method"] == "read"
    file, y = tmp_path / "predictions.csv", scope["y"]
    guess = y + np.random.default_rng(0).normal(size=len(y))
    lines = [f"{i % 5},{a},{b}" for i, (a, b) in enumerate(zip(y, guess, strict=True))]
    file.write_text("\n".join(["fold,y_true,y_pred", *lines]), encoding="utf-8")
    assert "cvtrace audit predictions.csv" in text and main(["audit", str(file)]) == 0


def test_the_table_of_the_quickstart_names_what_it_returns():
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    section = text.split("## Quickstart")[1].split("\n## ")[0]
    code = re.search(r"```python\n(.*?)```", section, re.S).group(1)
    scope = {}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile(code, "README.md", "exec"), scope)
    table = section.split("| Key | Content |")[1].split("\n\n")[0].splitlines()[2:]
    named = [name for line in table for name in re.findall(r"`(\w+)`", line.split("|")[1])]
    assert sorted(named) == sorted(scope["bar"])
    assert scope["bar"]["low"] < scope["bar"]["estimate"] < scope["bar"]["high"]


def anchors(text):
    """Anchors that the headings of a page get on the usual hosting sites."""
    heads = re.findall(r"^#+ (.+)$", re.sub(r"```.*?```", "", text, flags=re.S), re.M)
    return {re.sub(r"[^\w\- ]", "", head.lower()).strip().replace(" ", "-") for head in heads}


@pytest.mark.parametrize("page", PAGES, ids=lambda p: str(p.relative_to(ROOT)))
def test_links(page):
    text = page.read_text(encoding="utf-8")
    links = re.findall(r"\]\(([^)\s]+)\)", text) + re.findall(r'(?:src|srcset)="([^"]+)"', text)
    for link in links:
        if link.startswith(("https://", "http://")):
            continue
        path, _, anchor = link.partition("#")
        target = (page.parent / path).resolve() if path else page
        if ROOT / "lean" in target.parents:
            continue  # the proofs are a separate part of the repository
        assert target.exists(), f"{page.name}: {link}"
        if anchor:
            assert anchor in anchors(target.read_text(encoding="utf-8")), f"{page.name}: {link}"


def test_contributing_names_files_that_exist():
    text = (ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8")
    known = {path.name for folder in ("src", "tests", "examples", "reproduce")
             for path in (ROOT / folder).rglob("*.py")}
    named = {Path(name).name for name in re.findall(r"`([\w./]+\.py)`", text)}
    assert named and named <= known


def test_the_lists_of_pages_and_of_examples_are_complete():
    for folder, kind in (("docs", "*.md"), ("examples", "*.py"), ("tutorials", "*.py")):
        text = (ROOT / folder / "README.md").read_text(encoding="utf-8")
        names = {path.name for path in (ROOT / folder).glob(kind)} - {"README.md"}
        assert len(names) >= 5 and not {name for name in names if name not in text}


def test_no_text_is_left_to_fill():
    for page in PAGES:
        assert "@@" not in page.read_text(encoding="utf-8")


def test_scores_of_the_guide_are_the_supported_ones():
    from cvtrace import supported_scores

    text = (ROOT / "docs" / "USER_GUIDE.md").read_text(encoding="utf-8")
    table = text.split("| Kind | Names |")[1].split("\n\n")[0]
    named = set(re.findall(r"`(\w+)`", table))
    assert named == {name for name in supported_scores() if not name.startswith("neg_")}


def test_attributes_of_the_guide_exist():
    from sklearn.datasets import load_iris
    from sklearn.neighbors import KNeighborsClassifier

    from cvtrace import cross_val_ci

    text = (ROOT / "docs" / "USER_GUIDE.md").read_text(encoding="utf-8")
    table = text.split("| Attribute | Content |")[1].split("\n\n")[0]
    result = cross_val_ci(KNeighborsClassifier(), *load_iris(return_X_y=True))
    names = [name for line in table.splitlines()[2:]
             for name in re.findall(r"`(\w+)(?:\(\))?`", line.split("|")[1])]
    assert len(names) > 15
    for name in names:
        assert hasattr(result, name), name


def test_the_table_comes_from_the_script():
    """Rows, extra fits and order of the methods are those that ``readme_figure.py`` prints."""
    pytest.importorskip("joblib")
    run = subprocess.run(
        [sys.executable, str(ROOT / "examples" / "readme_figure.py"), "--runs", "8", "--jobs", "1"],
        capture_output=True, text=True, check=True, timeout=120, cwd=ROOT,
        env={"PYTHONPATH": str(ROOT / "src"), "PATH": "", "OMP_NUM_THREADS": "1",
             "SYSTEMROOT": __import__("os").environ.get("SYSTEMROOT", "")})
    printed = [(line[:45].strip(), line[45:].split()) for line in run.stdout.splitlines()[2:]]
    text = (ROOT / "docs" / "ONE_MODEL.md").read_text(encoding="utf-8")
    table = text.split("| 95% error bar |")[1].split("\n\n")[0].splitlines()[2:]
    cells = [[cell.strip(" *") for cell in line.strip("|").split("|")] for line in table]
    assert len(cells) == len(printed) == 7
    for (name, values), row in zip(printed, cells, strict=True):
        assert values[1] == row[2]
        assert name.split(",")[0].split("(")[0].split()[0] in row[0].replace("**", "")


def test_the_maximal_factors_in_the_texts():
    from math import sqrt

    from cvtrace import mu_limit

    text = (ROOT / "docs" / "USER_GUIDE.md").read_text(encoding="utf-8")
    assert f"{sqrt(1 + mu_limit(5)):.2f}" == "1.64" and f"{sqrt(1 + mu_limit(10)):.1f}" == "2.1"
    assert "1.64 times the usual length, 2.1 times for 10 folds" in text
    assert f"{mu_limit(5):.2f} D for five folds" in text
