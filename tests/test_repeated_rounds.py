"""Recorded results of repeated cross-validation, and the pages that quote them."""

from pathlib import Path

import pytest

from reproduce import repeated_rounds as rr

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def settings():
    return rr.load()


def page(name):
    return " ".join((ROOT / name).read_text(encoding="utf-8").split())


def test_the_file_is_complete(settings):
    kinds = {tuple(s[key] for key in ("learner", "data", "rows", "loss", "folds", "rounds"))
             for s in settings}
    assert len(settings) == len(kinds) == 464 and {s["runs"] for s in settings} == {700}
    assert [len(rr.plan(settings, *way)) for way in rr.PLANS] == [116] * 4
    for s in settings:
        assert all(0 < s[f"{bar}_coverage"] < 101 and s[f"{bar}_length"] > 0 for bar in rr.BARS)
        if s["rounds"] < s["folds"]:  # too few rounds to read: the interval is the upper bound
            assert s["cvtrace_length"] == s["cvtrace_bound_length"]


def test_the_page_on_one_model_quotes_the_file(settings):
    text = page("docs/ONE_MODEL.md")
    usual, ours = (rr.summary(settings, bar)["coverage"] for bar in ("fold_scores", "cvtrace"))
    assert f"contained it in {usual:.1f}% of the runs" in text
    assert f"that of `cvtrace` in {ours:.1f}%" in text and "one of 464 combinations" in text


def test_the_guide_quotes_the_file(settings):
    text = page("docs/USER_GUIDE.md")
    for rounds, folds in rr.PLANS:
        some = rr.plan(settings, rounds, folds)
        cells = ["{coverage:.1f}% ({lowest:.1f}%), {length:.2f}".format(**rr.summary(some, bar))
                 for bar in ("fold_scores", "nadeau_bengio", "cvtrace", "cvtrace_bound")]
        cells[3] = "the same" if rounds < folds else cells[3]
        assert f"| {rounds} × {folds} | {' | '.join(cells)} |" in text
    low = [s["rows"] for s in settings if s["cvtrace_coverage"] < 94]
    assert (f"In {len(low)} of the 464 settings cvtrace is below 94%, in {low.count(500)} of these "
            "with 500 rows") in text
    theirs, ours = (rr.summary(settings, bar, "expected") for bar in ("nadeau_bengio", "cvtrace"))
    assert ("covers {coverage:.1f}% on average and {lowest:.1f}% at worst".format(**theirs)
            + ", cvtrace {coverage:.1f}% and {lowest:.1f}%".format(**ours)) in text
    assert f"in {theirs['below 94']} settings, cvtrace in {ours['below 94']}" in text


def test_the_script_prints_and_draws(tmp_path, capsys):
    pytest.importorskip("matplotlib")
    assert rr.main(["--figure", str(tmp_path / "picture.png")]) == 0
    assert (tmp_path / "picture.png").stat().st_size > 50_000
    assert "All 464 settings" in capsys.readouterr().out
