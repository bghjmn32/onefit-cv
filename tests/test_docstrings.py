"""The examples in the docstrings run and print what they show."""

import doctest
import inspect
import re
from importlib import import_module
from pathlib import Path

import pytest

import cvtrace

MODULES = ["_audit", "_ci", "_compare", "_scoring", "_selfcheck", "api", "bridge", "core", "echo",
           "echo_metric", "models.paired", "models.ridge", "models.selection", "onefit",
           "paired_score", "size", "swap", "units"]
NETWORKS = ["torch.blackbox", "torch.rows", "torch.streaming"]


@pytest.mark.parametrize("name", MODULES + NETWORKS)
def test_examples_of(name):
    if name in NETWORKS:
        pytest.importorskip("torch")
    found = doctest.testmod(import_module(f"cvtrace.{name}"))
    assert found.attempted and not found.failed


def test_every_public_function_has_an_example():
    names = [name for name in cvtrace.__all__ if inspect.isfunction(getattr(cvtrace, name))]
    missing = [name for name in names if ">>>" not in getattr(cvtrace, name).__doc__]
    modules = {getattr(cvtrace, name).__module__.removeprefix("cvtrace.") for name in names}
    assert len(names) > 25 and not missing
    assert modules <= set(MODULES)


@pytest.mark.parametrize("name", [
    "onefit_bar", "onefit_from_losses", "planned_fold", "compare", "cross_val_ci", "swap_bar",
    "test_against_chance", "audit"])
def test_parameters_have_the_form_of_scikit_learn(name):
    """``name : type, default=value`` for each, with the order and the values of the signature."""
    function = getattr(cvtrace, name)
    section = inspect.getdoc(function).split("Parameters\n----------\n")[1]
    heads = re.findall(r"^(\S.*?) : (.*)$", section.split("\n\nReturns\n")[0], re.M)
    described = [(one, kind) for names, kind in heads for one in names.split(", ")]
    parameters = inspect.signature(function).parameters
    assert [one for one, _ in described] == list(parameters)
    for one, kind in described:
        default = parameters[one].default
        known = "" if default is inspect.Parameter.empty else repr(default).replace("'", '"')
        assert kind.partition("default=")[2] == known, one


def written_out(function):
    """The parameters as the page of the interface writes them."""
    words = []
    for one in inspect.signature(function).parameters.values():
        if one.kind is one.KEYWORD_ONLY and "*" not in words:
            words.append("*")
        stars = {one.VAR_POSITIONAL: "*", one.VAR_KEYWORD: "**"}.get(one.kind, "")
        words.append(stars + one.name + ("" if one.default is one.empty else f"={one.default!r}"))
    return ", ".join(word for word in words if word != "self")


@pytest.mark.parametrize("heading, place", [
    ("Running cross-validation", ""), ("Learners", ""), ("Building blocks", ""),
    ("Methods of `CVTraceResult`", "CVTraceResult"), ("`cvtrace.cvprobe`", "cvprobe"),
    ("`cvtrace.baselines`", "baselines")])
def test_signatures_on_the_page_of_the_interface(heading, place):
    """docs/API_REFERENCE.md says that the defaults are read from the source."""
    if place == "cvprobe":
        pytest.importorskip("torch")
    if place in ("cvprobe", "baselines"):
        import_module(f"cvtrace.{place}")
    page = (Path(__file__).parents[1] / "docs" / "API_REFERENCE.md").read_text(encoding="utf-8")
    block = page.split(f"\n### {heading}\n")[1].split("```text\n")[1].split("```")[0]
    lines = re.findall(r"^([\w.]+)\((.*?)\)$", block, re.S | re.M)
    assert len(lines) == len(re.findall(r"^\w", block, re.M)) > 5
    for name, options in lines:
        function = getattr(cvtrace, place) if place else cvtrace
        for step in name.split("."):
            function = getattr(function, step)
        options = re.escape(" ".join(options.split()).rstrip(","))
        assert re.fullmatch(options.replace(r"=\.\.\.", "=[^,]+"), written_out(function)), name
