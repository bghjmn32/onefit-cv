"""``reproduce.two_learners``: the formulas and counts, and all tables from small runs."""

import numpy as np
import pytest

from cvtrace import onefit_from_losses, planned_fold
from reproduce import five_intervals as study
from reproduce.two_learners import __main__ as command
from reproduce.two_learners import archive, benchmark, collect, draws, intervals, smoke

FIVE = ("conventional", "one more fit", "envelope read-out", "fixed inflation",
        "guaranteed inflation")
TABLES = {
    "settings", "comparison", "over_5_percent", "added_features_by_learner",
    "added_features_by_data", "benchmark_settings", "benchmark", "benchmark_pair_settings",
    "benchmark_pairs"}

#: Coverage, right verdicts and wrong ones in percent of 200,000 stored runs, in the order of FIVE.
#: They come from a program in another language.
RECORDED = {
    ("soft threshold", "near tie"): ((85.07, 20.16, 2.13), (96.03, 0.61, 0.10), (95.91, 0.81, 0.15),
                                     (96.51, 4.38, 0.71), (99.78, 0.17, 0.05)),
    ("lasso", "near tie"): ((84.93, 20.31, 2.14), (95.96, 0.58, 0.11), (95.81, 0.77, 0.14),
                            (96.44, 4.50, 0.71), (99.79, 0.16, 0.05)),
    ("ridge", "near tie"): ((94.40, 0, 0), (95.97, 0, 0), (95.97, 0, 0), (99.43, 0, 0),
                            (99.99, 0, 0)),
    ("soft threshold", "separated"): ((93.22, 92.73, 0.32), (95.93, 78.08, 0.29),
                                      (95.93, 78.08, 0.29), (99.15, 15.20, 0.12), (99.99, 0, 0)),
    ("lasso", "separated"): ((93.16, 93.59, 0.31), (95.90, 79.67, 0.30), (95.90, 79.67, 0.30),
                             (99.17, 16.69, 0.13), (99.99, 0, 0)),
}


@pytest.fixture(scope="module")
def stored(tmp_path_factory):
    directory = tmp_path_factory.mktemp("stored")
    smoke.write(directory, count=40, seed=1)
    return directory


def test_every_table_from_small_runs(stored, tmp_path, capsys):
    found = command.main(["--data-dir", str(stored), "--out", str(tmp_path)])
    printed = capsys.readouterr().out
    assert set(found) == {file.stem for file in (tmp_path / "two_learners").iterdir()} == TABLES
    assert printed.count("Two learners.") == 1 and printed.count("Public benchmark") == 2
    assert all(row["right"] + row["wrong"] + row["undecided"] == row["runs"]
               for row in found["settings"] + found["benchmark_pair_settings"])
    lines = {(row["setting"], row["interval"]): row for row in found["comparison"]}
    for setting in dict.fromkeys(setting for setting, _ in lines):
        rows = [lines[setting, interval] for interval in FIVE]
        length = [row["length"] for row in rows]
        assert length[0] == 1 and 2.05 / 1.96 <= length[2] <= length[1]
        assert 1.45 < length[3] < 1.51 < 1.63 < length[4] < 2.13
        assert rows[0]["coverage"] <= rows[3]["coverage"] <= rows[4]["coverage"]
        assert rows[0]["coverage"] <= rows[2]["coverage"] <= rows[1]["coverage"]
    # Two learners, two numbers of folds, noise or not.
    assert lines["added features, all", "one more fit"]["settings"] == 8
    assert lines["added features, all", "one more fit"]["fits"] == "6 or 11"


def test_a_second_run_is_compared_with_the_first(stored, tmp_path, capsys):
    old, call = tmp_path / "old" / "two_learners", ["--data-dir", str(stored), "--out"]
    command.main([*call, str(tmp_path / "old")])
    again = [*call, str(tmp_path / "new"), "--check", str(old)]
    command.main(again)
    assert capsys.readouterr().out.strip().endswith(", 0 differences")
    lines = (old / "benchmark_pairs.csv").read_text().splitlines()
    lines[1] = lines[1].replace("conventional,10", "conventional,11")
    (old / "benchmark_pairs.csv").write_text("\n".join(lines))
    with pytest.raises(SystemExit) as stop:
        command.main(again)
    assert stop.value.code == 1
    assert "benchmark_pairs.csv, line 2, fits: 10, not 11" in capsys.readouterr().out


def test_tables_are_not_compared_with_the_directory_that_is_written(stored, tmp_path, capsys):
    old = tmp_path / "two_learners"
    old.mkdir()
    (old / "comparison.csv").write_text("setting\nother\n", encoding="utf-8")
    with pytest.raises(SystemExit) as stop:
        command.main(["--data-dir", str(stored), "--out", str(tmp_path),
                      "--check", str(old / ".." / "two_learners")])
    assert stop.value.code == 2
    assert "--check needs a directory other than" in capsys.readouterr().err
    assert (old / "comparison.csv").read_text(encoding="utf-8") == "setting\nother\n"


def test_a_directory_without_runs_is_an_error(tmp_path, capsys):
    with pytest.raises(SystemExit) as stop:
        command.main(["--data-dir", str(tmp_path), "--out", str(tmp_path)])
    assert stop.value.code == 2
    assert "holds none of the files" in capsys.readouterr().err


@pytest.mark.slow
@pytest.mark.parametrize("setting", RECORDED)
def test_new_runs_agree_with_the_stored_ones(setting, tmp_path):
    runs = study.replicate(smoke.one_more_fit, setting, 7, 4000).T
    words = {"part": "synthetic", "data": "simulated", "learner": setting[0], "detail": setting[1],
             "folds": 10, "rows": 1000}
    rows = draws.by_setting([(words, dict(zip(smoke.RUN, runs, strict=True)))], "fresh")
    for row, recorded in zip(rows, RECORDED[setting], strict=True):
        found = 100 - row["miss"] / 40, row["right"] / 40, row["wrong"] / 40
        for a, b in zip(found, recorded, strict=True):
            assert abs(a - b) <= 4 * np.sqrt(max(b * (100 - b), 5) / 4000), (row, recorded)


# --------------------------------------------------------------------------------- the formulas
@pytest.mark.parametrize("folds", [5, 10])
def test_the_intervals_around_the_mean(folds):
    rng, rows = np.random.default_rng(folds), 200
    fold = rng.permutation(rows) % folds
    new = planned_fold(fold, seed=0)
    a, b = rng.exponential(size=(2, rows))
    losses = a, b, fold, a[new] + 0.3 * rng.normal(size=len(new)), b[new], new
    bar = onefit_from_losses(*losses)
    half = intervals.around_the_mean(bar["within"], bar["reading"], rows, folds)
    within = np.mean([(a - b)[fold == k].var(ddof=1) for k in range(folds)])
    assert half["conventional"] == pytest.approx(1.959964 * np.sqrt(within / rows), rel=1e-6)
    assert half["one more fit"] == pytest.approx((bar["high"] - bar["low"]) / 2, rel=1e-12)
    bar = onefit_from_losses(*losses, method="envelope")
    assert half["envelope read-out"] == pytest.approx((bar["high"] - bar["low"]) / 2, rel=1e-12)
    assert half["fixed inflation"] / half["conventional"] == pytest.approx(
        np.sqrt(1 + folds / (folds - 1)), rel=1e-4)
    assert half["guaranteed inflation"] / half["conventional"] == pytest.approx(
        {5: 1.639, 10: 2.123}[folds], rel=1e-4)


def test_the_earlier_methods_agree_with_the_study_of_five_intervals():
    runs = smoke.many_fits(("lasso", "near tie"), np.random.default_rng(3))
    estimate, target, _, within_a, within_b, mean, variance, *_ = runs
    expected = study.four("lasso", np.random.default_rng(3))
    assert (estimate, target) == pytest.approx(expected[:2], rel=1e-12)
    assert intervals.two_intervals(within_a, within_b, 1000) == pytest.approx(expected[3])
    assert intervals.repeated(mean, variance, 10) == pytest.approx(expected[4:6])

    rng = np.random.default_rng(3)
    X, y = study.draw(rng)
    orders = np.vstack([np.arange(1000), study.shuffles(rng, 4)])
    moments = study.nested_moments(study.lasso, X, y, orders)
    loss, _ = study.cross_validate(study.lasso, *study.by_fold(X, y, study.shuffles(rng, 1)))
    found = intervals.nested(*moments[:3], (loss[0] - loss[1]).mean(), 1000, 10)
    expected = study.nested("lasso", np.random.default_rng(3), 5)
    assert found == pytest.approx((expected[0], expected[2]), rel=1e-12)


# ----------------------------------------------------------------------------------- the counts
def test_verdicts_one_by_one():
    rng = np.random.default_rng(0)
    centre, target, half = rng.normal(size=(3, 500)) + [[0.5], [0.3], [1]]
    count = dict.fromkeys(draws.COUNTS, 0)
    for c, t, h in zip(centre, target, half, strict=True):
        sign = 1 if c - h > 0 else -1 if c + h < 0 else 0
        count["undecided" if sign == 0 else "right" if sign * t > 0 else "wrong"] += h >= 0
        count["miss"] += h >= 0 and not c - h <= t <= c + h
    real = half >= 0
    assert draws.judge(centre[real], target[real], half[real]) == count


def test_shares_and_their_errors():
    assert [draws.against(0.05, count, 100) for count in (0, 1, 10, 20)] == [
        "not above", "not above", "open", "above"]
    row = {"interval": "a", "draws": "fresh", "fits": 6, "runs": 100, "right": 40, "wrong": 0,
           "undecided": 60, "length": 1.0, "ideal": 1.0}
    alike = draws.pool([{**row, "data": name, "miss": 5} for name in "xy"])
    apart = draws.pool([{**row, "data": "x", "miss": 0}, {**row, "data": "y", "miss": 10}])
    assert alike["coverage"] == apart["coverage"] == 95
    assert alike["error"] == pytest.approx(100 * np.sqrt(0.05 * 0.95 / 200))
    assert apart["error"] == pytest.approx(5)  # the standard error of the mean of 0% and 10%


def test_the_target_is_corrected_unless_one_sample_decides():
    gap = np.random.default_rng(0).normal(0.3, 1, size=(400, 1)).repeat(2, axis=1)
    runs = {"estimate": gap, "fold_target": np.zeros((400, 2)), "target": np.ones(400)}
    assert benchmark.corrected(runs) == pytest.approx(1 + gap[:, 1].mean())
    gap[0] = 1000
    assert (benchmark.corrected(runs) == 1).all()


# ------------------------------------------------------------------------- the original files
def test_the_archive_holds_the_numbers_of_the_original_files(tmp_path):
    rng, made = np.random.default_rng(0), tmp_path / "made"
    names = "simulated", "higgs", "tables", "earlier", "earlier-higgs"
    simulated, higgs, tables, earlier, earlier_higgs = (tmp_path / name for name in names)
    for name in names:
        (tmp_path / name).mkdir()
    fresh, before = rng.normal(size=(6, 130)), rng.normal(size=(8, 60))
    fresh[:, 95], before[:, 27], before[3:, 45] = 0, 25, 200  # no failure; splits that were made
    for tag in collect.SYNTHETIC:
        fresh[:4].tofile(simulated / f"{tag}_0.bin")
        fresh[4:].tofile(simulated / f"{tag}_1.bin")
        before.tofile(earlier / f"{tag}_0.bin")
    run = {name: rng.normal(size=2) for name in ("est", "R", "Rse", "D", "KG")}
    np.savez(higgs / "higgs-10-00000.npz", fail=False, **run)
    splits = {"s_S0": (25, 2), "s_S1": (25, 2), "s_ab": (25, 10, 2), "s_o": (25, 10, 2)}
    np.savez(earlier_higgs / "higgs-10-00000.npz", s_cnt=np.full(25, 18000), **run,
             **{name: rng.uniform(1, 2, size=size) for name, size in splits.items()})
    G = rng.normal(size=(5, 2, 1, 2))
    np.savez(tables / "fps-lgbm-2000-5-0000.npz", T=[0.95, 0.0], fail=np.zeros(5, bool), G=G,
             **{name: rng.normal(size=(5, 2, 1)) for name in ("est", "R", "Rse", "D")})

    collect.main(["--out", str(made), "--synthetic", str(simulated), "--higgs", str(higgs),
                  "--tables", str(tables), "--earlier-synthetic", str(earlier),
                  "--earlier-higgs", str(earlier_higgs)])
    settings = archive.load(made / "fresh_draws.npz")
    assert len(settings) == len(collect.SYNTHETIC) + 2 + 2
    words, runs = settings[0]
    assert words == {"part": "synthetic", "data": "simulated", "learner": "soft threshold",
                     "detail": "near tie", "folds": 10, "rows": 1000}
    assert (runs["reading"] == fresh[:, 3]).all() and not runs["target_error"].any()
    assert settings[6][0]["detail"] == "0-1 error" and settings[6][1]["within"] == run["D"][1]
    assert [words["detail"] for words, _ in settings[7:]] == ["noise 0.95", "noise 0"]
    assert (settings[8][1]["reading"] == G[:, 1, 0, 0]).all()
    words, runs = archive.load(made / "earlier_draws.npz")[0]
    assert (runs["nested_25_cv"] == before[:, 25]).all()
    assert np.isnan(runs["nested_200_mse"][:3]).all()  # these runs had fewer splits
    assert (runs["nested_200_mse"][3:] == before[3:, 42]).all()


def test_the_archive_holds_the_numbers_of_the_benchmark(tmp_path):
    rng, raw, made = np.random.default_rng(0), tmp_path / "raw", tmp_path / "made"
    for name in "out", "pairs":
        (raw / name).mkdir(parents=True)
    names = "est", "PQ", "D", "rat", "c_d", "h_d", "cert"
    parts = [{name: rng.normal(size=(3, 2, 3)) for name in names} for _ in range(2)]
    for i, part in enumerate(parts):
        np.savez(raw / "out" / f"45692-ridge-500-{i}.npz", R=np.full((3, 3), i), **part)
    names = "est", "PQ", "D", "KG", "c", "h_d", "cert"
    pair = {name: rng.normal(size=(3, 2, 2)) for name in names}
    np.savez(raw / "pairs" / "45692-500.npz", pairs=["ridge-rpart", "ridge-ranger"], **pair)
    row = "diamonds,random_forest,500,0.94,"
    (raw / "pub_aggr.csv").write_text(
        f"dgp,inducer,size,cov_R,method,width_median\n{row}cort_10,2.5\n{row}other,1\n")
    for name, columns, values in (("cort", "reps,ratio", ("25,0.9", "25,0.8")),
                                  ("conz_cheap", "outer_reps,inner_reps", ("10,5", "10,2")),
                                  ("ncv_cheap", "reps_outer", ("3", "5"))):
        lines = [f"dgp,inducer,size,cov_R,{columns},median_width", *(f"{row}{v},3" for v in values)]
        (raw / f"abl_{name}_aggr.csv").write_text("\n".join(lines))

    collect.main(["--out", str(made), "--benchmark", str(raw)])
    [(words, runs)] = archive.load(made / "benchmark_single.npz")
    assert (words["data"], words["detail"], words["learner"]) == ("diamonds", "numbers", "ridge")
    assert runs["target"].tolist() == [0, 0, 0, 1, 1, 1]
    assert (runs["reading"][3:] == (parts[1]["rat"] * parts[1]["D"])[:, :, 0]).all()
    settings = archive.load(made / "benchmark_pairs.npz")
    assert [words["learner"] for words, _ in settings] == [
        "ridge - decision tree", "ridge - random forest"]
    assert (settings[1][1]["reading"] == pair["KG"][:, 1]).all()
    rows = benchmark.published(made / "benchmark_published.csv")
    assert [(row["interval"], row["fits"], row["length"]) for row in rows] == [
        ("corrected t, published", 10, 2.5), ("corrected t, published", 25, 3),
        ("conservative z, published", 105, 3), ("nested, published", 75, 3)]
    assert {(row["data"], row["learner"], row["coverage"]) for row in rows} == {
        ("diamonds", "random forest", 0.94)}
