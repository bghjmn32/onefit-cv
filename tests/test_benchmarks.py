"""Dataset registry, cache lookup and the command-line scripts."""

import csv
import dataclasses
import hashlib
import json
import re
import sys
from pathlib import Path

import numpy as np
import pytest

from benchmarks import datasets as D
from benchmarks import reproduce_paired_power, reproduce_tables, simulation
from reproduce import tab3_against_chance


@pytest.fixture
def private_dirs(tmp_path, monkeypatch):
    cache, work = tmp_path / "cache", tmp_path / "work"
    cache.mkdir()
    monkeypatch.setenv("DATA_CACHE_DIR", str(cache))
    monkeypatch.setenv("DATA_DIR", str(work))
    D._index.cache_clear()
    yield cache, work
    D._index.cache_clear()


def test_registry_is_complete():
    assert len(D.REGISTRY) == 25
    groups = [s.group for s in D.REGISTRY.values()]
    assert (groups.count("main"), groups.count("literature"), groups.count("sanity")) == (15, 7, 3)
    assert not set(D.REGISTRY) & set(D.VARIANTS)
    for name, spec in {**D.REGISTRY, **D.VARIANTS}.items():
        assert spec.task in ("classification", "regression"), name
        for item in spec.raw + spec.prepared:
            assert len(item.sha256) == 64 and set(item.sha256) <= set("0123456789abcdef"), name
        for item in spec.raw:
            assert item.url.startswith("https://"), name
        assert spec.build or name in D.VARIANTS, name
        openml = spec.build is not None and spec.build.__name__ in ("build", "_taiwan_rare")
        assert spec.raw or spec.build is None or spec.synthetic or openml


def test_every_source_has_its_terms_on_the_page():
    root = Path(__file__).resolve().parents[1]
    page = (root / "reproduce" / "data_licences.md").read_text(encoding="utf-8")
    named = re.findall(r"`(\w+)`", "".join(line for line in page.splitlines() if line[:2] == "| "))
    assert set(named) - {"finetune_two_folds"} == {*D.REGISTRY, *D.VARIANTS}


def _register(monkeypatch, sha):
    spec = D.Spec("Toy", "variant", "regression", (400, 4), (), None,
                  (D.File("toy.npz", sha),), D._read_npz)
    monkeypatch.setitem(D.VARIANTS, "toy", spec)


@pytest.fixture
def toy(private_dirs, monkeypatch):
    cache, work = private_dirs
    rng = np.random.default_rng(0)
    X = rng.normal(size=(400, 4))
    (cache / "a").mkdir()
    (cache / "b" / "deep").mkdir(parents=True)
    np.savez(cache / "a" / "toy.npz", X=X * 0, y=X[:, 0])  # same name, other content
    np.savez(cache / "b" / "deep" / "toy.npz", X=X, y=X[:, 0] + rng.normal(size=400))
    _register(monkeypatch, hashlib.sha256((cache / "b/deep/toy.npz").read_bytes()).hexdigest())
    return X


def test_cache_lookup_uses_the_hash_not_only_the_name(toy, private_dirs):
    cache, _ = private_dirs
    before = sorted(p.name for p in cache.rglob("*"))
    data = D.load("toy")
    assert np.array_equal(data.X, toy)
    assert np.abs(D.load("toy", clip=1.0).X).max() == 1.0
    assert sorted(p.name for p in cache.rglob("*")) == before  # the cache is never written


def test_wrong_hash_is_rejected(toy, monkeypatch):
    _register(monkeypatch, "0" * 64)
    with pytest.raises(RuntimeError, match="prepared arrays"):
        D.load("toy")


def test_missing_data_message(private_dirs):
    with pytest.raises(FileNotFoundError, match="DATA_CACHE_DIR"):
        D.load("wine_quality")
    with pytest.raises(KeyError, match="unknown dataset"):
        D.load("no_such_dataset")


def test_one_hot_rows():
    X = np.array([[0, 3, 0.5], [2, 4, -1.0]], dtype=np.float32)
    data = D.Dataset("x", X, np.array([1.0, -1.0]), "classification", one_hot=2, width=6)
    expected = np.array([[1, 0, 0, 1, 0, 0.5], [0, 0, 1, 0, 1, -1.0]])
    assert np.array_equal(data.rows([0, 1]), expected)


def test_cells_are_unique_and_known():
    for make in reproduce_tables.PAPER.values():
        cells = make()
        assert len({c.key for c in cells}) == len(cells)
        for cell in cells:
            spec = D._spec(cell.dataset)
            assert cell.n % cell.K == 0 and cell.n < spec.shape[0]
    used = {c.dataset for c in reproduce_tables.coverage_cells()}
    assert set(D.REGISTRY) <= used


def test_results_do_not_depend_on_worker_count(toy):
    cell = simulation.Cell("toy", "ridge", 40)
    runs = [
        simulation.run_cell(reproduce_tables.coverage_replicate, cell, 6, 1, jobs)
        for jobs in (1, 3)
    ]
    assert runs[0] == runs[1]


def test_table_script_end_to_end(toy, tmp_path, monkeypatch, capsys):
    cells = [simulation.Cell("toy", m, 40) for m in ("ridge", "grid_ridge", "low_dim_ridge")]
    monkeypatch.setitem(reproduce_tables.SMOKE, "coverage", cells)
    monkeypatch.setitem(reproduce_tables.SMOKE, "budget", cells[:1])
    out = tmp_path / "out"
    for table in ("coverage", "budget"):
        arguments = ["--preset", "smoke", "--table", table, "--replicates", "4", "--out", str(out)]
        assert reproduce_tables.main(arguments) == 0
        text = (out / f"{table}.csv").read_text()
        rows = list(csv.DictReader(text.splitlines()))
        assert "mean_cv_estimate" in rows[0] and "mean_estimate" not in rows[0]
        assert {r["target"] for r in rows} >= {"average_fitted_risk", "expected_risk"}
        assert all(0 <= float(r["coverage"]) <= 1 for r in rows)
        assert reproduce_tables.main(arguments) == 0  # resumed from the stored cells
        assert (out / f"{table}.csv").read_text() == text
    capsys.readouterr()


def test_failed_cells_are_reported(toy, tmp_path, monkeypatch, capsys):
    monkeypatch.setitem(reproduce_tables.SMOKE, "coverage", [simulation.Cell("toy", "ridge", 400)])
    arguments = ["--preset", "smoke", "--table", "coverage", "--out", str(tmp_path / "o")]
    assert reproduce_tables.main(arguments) == 1
    assert "FAILED" in capsys.readouterr().err


def test_missing_package_fails_only_the_cells_that_need_it(
    private_dirs, tmp_path, monkeypatch, capsys
):
    monkeypatch.setitem(sys.modules, "torchvision", None)
    monkeypatch.setitem(sys.modules, "torchvision.models", None)
    monkeypatch.setattr(D, "find_file", lambda item, **_: tmp_path if item.url else None)
    cells = [tab3_against_chance.Setting("cifar100", 40, 5, "ridge"),
             tab3_against_chance.Setting("gaussian", 40, 5, "ridge", 2)]
    monkeypatch.setattr(tab3_against_chance, "settings", lambda args: cells)
    out = tmp_path / "out"
    assert tab3_against_chance.main(["--full", "--replicates", "2", "--out", str(out)]) == 1
    error = capsys.readouterr().err
    assert "FAILED cifar100" in error and "ModuleNotFoundError" in error
    rows = list(csv.DictReader((out / "tab3_against_chance.csv").read_text().splitlines()))
    assert {r["data"] for r in rows} == {"gaussian-2"}


def test_paired_null_has_exactly_zero_difference():
    setting = reproduce_paired_power.settings("null")[0]
    a = reproduce_paired_power.synthetic_replicate(setting, 0, 5)
    assert a == reproduce_paired_power.synthetic_replicate(setting, 0, 5)
    assert a["truth"] == 0.0 and a["D"] > 0
    row = dataclasses.replace(setting, scenario="gaussian", d=10)
    assert reproduce_paired_power.synthetic_replicate(row, 0, 5)["truth"] != 0


def test_paper_plan_contains_all_reported_conditions():
    cells = {(c.dataset, c.model, c.n) for c in reproduce_tables.coverage_cells()}
    assert {("crop_mapping_flipped", "elastic_net", 50),
            ("crop_mapping_flipped", "elastic_net", 100),
            ("tcga_rnaseq", "ridge", 160), ("communities_crime", "lasso", 100),
            ("superconductivity", "lasso", 100)} <= cells
    moment = [c for c in reproduce_tables.coverage_cells() if c.model == "one_step_net_moment"]
    assert {c.dataset for c in moment} == {"isotropic_gaussian"}


def test_clipping_never_touches_one_hot_positions():
    spec = D.Spec("Toy", "variant", "regression", (3, 9), (), None, one_hot=1)
    X = np.array([[0, 9.0], [7, -9.0], [3, 0.5]])
    data = D._finish("toy", spec, X, np.arange(3.0), clip=1.0)
    assert np.array_equal(data.X, [[0, 1.0], [7, -1.0], [3, 0.5]])
    assert np.array_equal(data.rows([1])[0], np.r_[np.eye(8)[7], -1.0])
    assert np.array_equal(data.indicator_columns(), np.arange(8))
    with pytest.raises(RuntimeError, match="one-hot"):
        D._finish("toy", spec, X + [[0.5, 0]], np.arange(3.0), None)
    with pytest.raises(RuntimeError, match="missing"):
        D._finish("toy", spec, X, np.array([0, np.nan, 1]), None)


def test_indicator_columns():
    X = np.c_[np.arange(4.0), [0, 1, 1, 0], np.full(4, 2.0), [-0.5, 2, -0.5, 2]]
    data = D.Dataset("x", X, np.zeros(4), "regression")
    assert np.array_equal(data.indicator_columns(), [1, 2, 3])


def test_cache_key_covers_code_data_and_model(toy, private_dirs, tmp_path, monkeypatch):
    calls = []

    def function(pool, cell, replicate, seed, options):
        calls.append(replicate)
        return {"r": replicate}

    monkeypatch.setattr(simulation, "_init_worker", lambda: None)
    cell = simulation.Cell("toy", "elastic_net", 40)

    def run(cell=cell):
        calls.clear()
        simulation.run_cell(function, cell, 2, 1, 1, tmp_path)
        return len(calls)

    assert run() == 2 and run() == 0
    saved = json.loads((tmp_path / f"{cell.key}.json").read_text())["config"]
    assert len(saved["source_fingerprint"]) == len(saved["data_sha256"]) == 64
    assert saved["model"]["model"]["deletion_policy"] == "strict"
    with monkeypatch.context() as patch:
        patch.setattr(simulation, "source_fingerprint", lambda: "changed")
        assert run() == 2 and run() == 0
    assert run() == 2 and run() == 0
    other = private_dirs[0] / "a" / "toy.npz"
    np.savez(other, X=-toy, y=toy[:, 0])  # same name and shape, other arrays
    _register(monkeypatch, hashlib.sha256(other.read_bytes()).hexdigest())
    D._index.cache_clear()
    assert run() == 2 and run() == 0
    with monkeypatch.context() as patch:
        patch.setattr(simulation, "environment", dict)
        assert run() == 2
    original = simulation._learner
    with monkeypatch.context() as patch:
        patch.setattr(simulation, "_learner", lambda c, d, r: original(
            simulation.Cell("toy", "elastic_net", 40, l1_ratio=0.7), d, r))
        assert run() == 2
    assert simulation.Cell("toy", "ridge", 40, preprocess="pool").key != "toy-ridge-n40-K5"


def test_source_fingerprint_tracks_the_package():
    assert simulation.source_fingerprint() == simulation.source_fingerprint()
    assert len(simulation.source_fingerprint()) == 64


def test_evaluation_size_changes_only_the_target(toy):
    for model in ("one_step_net_regression", "decision_tree"):
        cell = simulation.Cell("toy", "ridge" if "net" in model else model, 40)
        rows = [
            simulation.run_cell(reproduce_tables.coverage_replicate, cell, 2, 1, 1, max_pool=m)
            for m in (50, 200, None)
        ]
        for a, b in zip(rows[0], rows[2], strict=True):
            assert (a["m_eval"], b["m_eval"]) == (50, 360)
            assert (a["D"], a["C"], a["intervals"]) == (b["D"], b["C"], b["intervals"])
            assert a["risk"] != b["risk"]
            name = next(k for k in a["intervals"] if k.startswith("cvtrace") and k.endswith("_z"))
            for row in (a, b):
                plain, wide = (np.diff(row[k][name])[0] / 2 for k in ("intervals", "adjusted"))
                noise = 1.959963984540054**2 * row["D"] / row["m_eval"]
                assert wide**2 - plain**2 == pytest.approx(noise)


def test_blackbox_risk_uses_the_models_of_the_run(toy, monkeypatch):
    """The scored models are the K fits whose losses form the estimate, not refits."""
    pool = simulation.Pool(D.load("toy"), simulation.Cell("toy", "decision_tree", 40))
    seen = {}
    original = simulation.cross_validate

    def spy(*args, **kwargs):
        seen["result"] = original(*args, **kwargs)
        return seen["result"]

    monkeypatch.setattr(reproduce_tables, "cross_validate", spy)
    monkeypatch.setattr(reproduce_tables, "mean_losses", lambda fits, pool, rest: (
        seen.update(fits=fits) or simulation.mean_losses(fits, pool, rest)))
    row = reproduce_tables.coverage_replicate(pool, pool.cell, 0, 1, {})
    assert seen["fits"] is seen["result"].fits and len(seen["fits"]) == 5
    assert row["fits"]["cvtrace_subsample_t"] == [5, 100]


def test_elastic_net_rows_separate_strict_and_hybrid(toy):
    cell = simulation.Cell("toy", "elastic_net", 40, l1_ratio=0.5)
    row = simulation.run_cell(reproduce_tables.coverage_replicate, cell, 1, 1, 1, hybrid=True)[0]
    assert row["fits"]["cvtrace_analytic_t"] == [5, 0]
    assert row["fits"]["cvtrace_hybrid_t"][0] == 5 and row["fits"]["cvtrace_hybrid_t"][1] > 0
    assert 0 <= row["lock_rate"] < 1


def test_score_separates_invalid_and_unbounded():
    lo, hi = [0.0, np.nan, -np.inf, 2.0], [1.0, np.nan, np.inf, 3.0]
    out = simulation.score(lo, hi, [0.5] * 4)
    assert (out["coverage"], out["valid_fraction"], out["bounded_fraction"]) == (0.5, 0.75, 0.5)
    assert out["mean_width"] == 1.0 and out["miss_high"] == 0.25


def test_folds_are_standardised_with_training_data(toy):
    cell = simulation.Cell("toy", "ridge", 40)
    pool = simulation.Pool(D.load("toy"), cell)
    model = simulation.make_model(cell, pool.d, np.random.default_rng(0), pool.indicators)
    assert type(model).__name__ == "Standardized"
    fixed = dataclasses.replace(cell, preprocess="pool")
    assert type(simulation.make_model(fixed, pool.d, np.random.default_rng(0))).__name__ == "Ridge"
    a, b = (simulation.run_cell(reproduce_tables.coverage_replicate, c, 1, 1, 1)[0]
            for c in (cell, fixed))
    assert a["D"] != b["D"] and a["estimate"] == pytest.approx(b["estimate"], rel=0.5)


def test_moment_trace_agrees_with_the_exact_one_for_gaussian_inputs(private_dirs):
    """Same samples and models; the closed form replaces squared inner products by d."""
    ratio = []
    for model in ("one_step_net", "one_step_net_moment"):
        cell = simulation.Cell("isotropic_gaussian", model, 100, preprocess="pool")
        pool = simulation.Pool(D.load("isotropic_gaussian"), cell)
        X, y = pool.rows(np.arange(100)), pool.y[:100]
        net = simulation._learner(cell, pool.d, np.random.default_rng(3))
        result = simulation.cross_validate(net, X, y, 5)
        if model.endswith("moment"):
            result = simulation.one_step_moment_result(net, result, X, y)
            assert np.std(result.q) > 0 and result.q.sum() / 100 == pytest.approx(result.C)
        ratio.append(result.C)
    assert ratio[1] == pytest.approx(ratio[0], rel=0.25)


def test_paired_summary_keeps_size_and_power_apart():
    out = {}
    for scenario in ("null", "gaussian"):
        setting = reproduce_paired_power.settings(scenario)[2]
        rows = [reproduce_paired_power.synthetic_replicate(setting, r, 5) for r in range(5)]
        out[scenario] = reproduce_paired_power.summarize(setting, rows)
        mean = np.mean([r["estimate"] for r in rows])
        assert all(r["mean_cv_estimate"] == mean for r in out[scenario])
    for row in out["null"]:
        assert row["power"] == "" and row["type1_error"] == row["noncoverage"]
    for row in out["gaussian"]:
        assert row["type1_error"] == "" and 0 <= row["power"] <= 1
    fits = {r["method"]: (r["base_fits"], r["extra_fits"]) for r in out["gaussian"]}
    assert fits["cvtrace_analytic_t"] == (10, 0) and fits["corrected_resampled_t_25"] == (10, 50)
    assert {r["target"] for r in out["null"]} == {"difference_of_average_fitted_risks"}


def test_paired_methods_follow_the_number_of_folds():
    setting = dataclasses.replace(reproduce_paired_power.settings("null")[0], K=4)
    row = reproduce_paired_power.synthetic_replicate(setting, 0, 5)
    assert "corrected_resampled_t_20" in row["intervals"]


def test_real_pairs_account_for_the_evaluation_set(toy):
    pool = simulation.Pool(D.load("toy"), simulation.Cell("toy", "ridge", 40))
    small, large = (reproduce_paired_power.real_replicate(
        pool, pool.cell, 0, 1, {"penalty": 2.0, "max_pool": m}) for m in (20, None))
    assert small["D"] == large["D"] and (small["m_eval"], large["m_eval"]) == (20, 360)
    width = [np.diff(r["intervals"]["cvtrace_analytic_z"])[0] / 2 for r in (small, large)]
    noise = 1.959963984540054**2 * small["D"] * (1 / 20 - 1 / 360)
    assert width[0] ** 2 - width[1] ** 2 == pytest.approx(noise)


@pytest.mark.skipif(not D.cache_roots(), reason="set DATA_CACHE_DIR to test on real data")
def test_every_dataset_available_in_the_cache():
    missing = [name for name in D.REGISTRY if D.status(name) == "missing"]
    if missing:
        pytest.skip(f"the cache lacks {', '.join(missing)}")
    wine = D.load("wine_quality")
    assert (len(wine), wine.n_features) == D.REGISTRY["wine_quality"].shape
