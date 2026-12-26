"""``docs/CLAIM_TO_CODE_MAP.md`` names only what exists; its short commands print what it says.

``lean/THEOREM-MAP.md`` has one row for every theorem of ``lean/Headline.lean``.
"""

import pkgutil
import re
import shlex
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PAGE = (ROOT / "docs" / "CLAIM_TO_CODE_MAP.md").read_text(encoding="utf-8")
COMMANDS = sorted({command.split("  #")[0].strip()
                   for command in re.findall(r"^python .+|(?<=`)python [^`]+", PAGE, re.M)})
OUTPUTS = re.findall(r"^(python -c .+)\n# (.+)$", PAGE, re.M)
NUMBER = re.compile(r"\d+(?:\.\d+)?")


@pytest.mark.parametrize("command", COMMANDS)
def test_every_command_has_a_target(command):
    _, first, *rest = shlex.split(command)
    if first == "-c":
        assert command in dict(OUTPUTS)
    elif first == "-m" and rest[0] == "pytest":
        names = re.findall(r"^def (test_\w+)", (ROOT / rest[1]).read_text(encoding="utf-8"), re.M)
        assert rest[2:] == [] or rest[2] == "-k" and any(rest[3] in name for name in names)
    elif first == "-m":
        script = ROOT / (rest[0].replace(".", "/") + ".py")
        if not script.exists():  # a directory
            script = script.with_suffix("") / "__main__.py"
        source = script.read_text(encoding="utf-8") + (ROOT / "reproduce/_common.py").read_text()
        assert all(f'"{option}"' in source for option in rest[1:])
    else:
        assert (ROOT / first).is_file() and not rest


@pytest.mark.parametrize("command, output", OUTPUTS)
def test_the_short_commands_print_what_the_page_says(command, output, capsys):
    exec(compile(shlex.split(command)[2], "map", "exec"), {})
    printed = capsys.readouterr().out.strip()
    assert NUMBER.sub("", printed) == NUMBER.sub("", output)
    assert [float(x) for x in NUMBER.findall(printed)] == pytest.approx(
        [float(x) for x in NUMBER.findall(output)], abs=0.02)  # forests can differ by version


def test_every_name_exists():
    pytest.importorskip("torch")  # for cvtrace.cvprobe
    names = set(re.findall(r"`(cvtrace(?:\.\w+)+)`", PAGE))
    assert len(names) >= 6
    for name in names:
        pkgutil.resolve_name(name)
    theorems = set(re.findall(r"`(Headline\.\w+)`", PAGE))
    headline = (ROOT / "lean" / "Headline.lean").read_text(encoding="utf-8")
    assert len(theorems) >= 20
    assert theorems <= set(re.findall(r"^theorem _root_\.(Headline\.\w+)", headline, re.M))


def test_every_link_leads_somewhere():
    slugs = {re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-")
             for title in re.findall(r"^## (.+)$", PAGE, re.M)}
    for path, anchor in re.findall(r"\]\(([^)#]*)(?:#([^)]*))?\)", PAGE):
        assert (ROOT / "docs" / path).exists() if path else anchor in slugs, (path, anchor)


def test_the_table_of_theorems_is_complete():
    pytest.importorskip("torch")  # for cvtrace.cvprobe
    page = (ROOT / "lean" / "THEOREM-MAP.md").read_text(encoding="utf-8")
    source = (ROOT / "lean" / "Headline.lean").read_text(encoding="utf-8")
    lines = [(match[1], number) for number, line in enumerate(source.splitlines(), 1)
             if (match := re.match(r"theorem _root_\.Headline\.(\w+)", line))]
    modules = re.findall(r"In\s+the\s+library:\s+`[\w.]+`\s+in\s+`([\w.]+)`\. -/", source)
    rows = re.findall(r"^\| \[`(\w+)`\]\(Headline\.lean#L(\d+)\) \| \[`([\w.]+)`\]\((.+?)\) \|",
                      page, re.M)
    assert len(rows) >= 100 and [(name, int(line)) for name, line, *_ in rows] == lines
    assert [module for _, _, module, _ in rows] == modules
    for _, _, module, path in rows:
        assert path == module.replace(".", "/") + ".lean" and (ROOT / "lean" / path).is_file()
    for name in set(re.findall(r"`(cvtrace(?:\.\w+)+)`", page)):
        pkgutil.resolve_name(name)
    for path in set(re.findall(r"`((?:reproduce|tests)/\w+\.py)`", page)):
        assert (ROOT / path).is_file()
