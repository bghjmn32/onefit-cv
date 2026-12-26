"""Numerical, inference and benchmark regressions."""

import hashlib
import os
from dataclasses import replace
from pathlib import Path

import numpy as np
import pytest
from sklearn.ensemble import RandomForestRegressor

import cvtrace as cv
from benchmarks import datasets, reproduce_tables, simulation
from cvtrace.models.base import class_loss, point_loss
from cvtrace.models.glm import margin_loss
from cvtrace.models.selection import joint_quantiles, truncated_quantiles


def test_lasso_inactive_gradient_roundoff_cannot_certify():
    X = np.array([
        [1.0, 2.0],
        [0.0, 0.0],
        [0.0, 1.0],
    ])
    y = np.array([1.0, 0.0, 0.0])

    fit = cv.Lasso(alpha=2.0**-60).fit(X, y)

    assert not fit.support_locked()[2]
    assert not fit.exact[2]


def test_nonunique_hybrid_matches_cold_reference_learner():
    X = np.array([
        [1.0, 1.0],
        [1.0, 1.0],
        [0.0, 1.0],
    ])
    y = np.array([2.0, 2.0, 2.0])
    Z = np.array([[1.0, 0.0]])
    u = np.array([0.0])

    hybrid = cv.Lasso(
        0.5,
        deletion_policy="hybrid",
        tol=1e-12,
    ).fit(X, y)

    reference = cv.Lasso(
        0.5, tol=1e-12
    ).fit(X[:2], y[:2], nominal_size=3)

    got = hybrid.delta(Z, u, np.array([2]))[:, 0]
    expected = hybrid.losses(Z, u) - reference.losses(Z, u)

    assert np.allclose(got, expected, atol=1e-10)
    assert hybrid.extra_fits == 1


@pytest.mark.parametrize("bounds", [
    (-1.0, 0.2),
    (-1e16, 1.0),
])
def test_bridge_covers_deterministic_upper_endpoint(bounds):
    bridge = cv.ZeroBridge(bounds)

    lo, hi = bridge.interval(
        estimate=bounds[1],
        D=0.0,
        K=2,
        b=2,
    )

    assert lo <= bounds[1] <= hi

    assert bridge.p_value(
        bounds[1], bounds[1], 0.0, 2, 2
    ) == pytest.approx(1.0)


def test_numeric_squared_loss_promotes_before_arithmetic():
    X = np.zeros((4, 1))
    y = np.array([0, 12, 0, 12], dtype=np.int8)

    def learner(A, b):
        return lambda Z: np.zeros(len(Z), dtype=np.int8)

    result = cv.cv_trace(
        learner, X, y, K=2, method="refit"
    )

    assert np.array_equal(
        result.losses,
        np.array([0.0, 144.0, 0.0, 144.0]),
    )
    assert result.estimate == 72.0


def test_numeric_absolute_loss_promotes_before_arithmetic():
    X = np.zeros((4, 1))
    y = np.array([0, 1, 0, 1], dtype=np.uint8)

    def learner(A, b):
        return lambda Z: np.zeros(len(Z), dtype=np.uint8)

    result = cv.cv_trace(
        learner, X, y, K=2,
        method="refit", loss="absolute",
    )

    assert np.array_equal(result.losses, [0, 1, 0, 1])


def test_paired_model_rejects_broadcast_aggregate():
    class Fit(cv.models.FoldFit):
        def __init__(self, aggregate):
            self.aggregate = aggregate

        def losses(self, X, y):
            if self.aggregate:
                return np.mean(y**2)
            return y**2

    class Model(cv.models.Model):
        has_deletion = False

        def __init__(self, aggregate):
            self.aggregate = aggregate

        def fit(self, X, y, nominal_size=None):
            return Fit(self.aggregate)

    X = np.arange(20.0)[:, None]
    y = np.sin(X[:, 0])

    with pytest.raises(ValueError, match="loss"):
        cv.paired_cv_test(
            Model(True), Model(False),
            X, y, m=1,
        )


def test_paired_degenerate_trace_remains_undetermined():
    first = cv.BlackBox(
        lambda A, b: lambda Z: np.zeros(len(Z))
    )
    second = cv.BlackBox(
        lambda A, b: lambda Z: np.ones(len(Z))
    )

    X = np.zeros((20, 1))
    y = np.zeros(20)
    E = np.tile([-1.0, 1.0], 50)

    result = cv.paired_cv_test(
        first, second, X, y,
        m=1,
        df="normal",
        holdout_losses=E,
    )

    assert result.trace.D == 0
    assert result.branch == "undetermined"
    assert result.p_value == 1.0
    assert result.interval == (-np.inf, np.inf)
    assert result.interval == result.trace.interval(
        df="normal", holdout_losses=E,
    )


def test_irrelevant_large_candidate_does_not_change_lock():
    a = np.tile([1.0, 2.0], 10)
    b = a + 1.0
    c = a + 1e15

    delta = np.zeros((20, 20))

    runs = [
        cv.CVTraceResult.from_table(v, delta, 5)
        for v in (a, b, c)
    ]

    pair = cv.select_winner(runs[:2])
    grid = cv.select_winner(runs)

    assert pair.winner_locked
    assert grid.winner_locked
    assert grid.winner_locked_training


def test_identical_survivors_and_near_singular_active_design():
    X = np.array([[1., 1.], [0., 0.], [0., 1.]])
    assert not cv.Lasso(2.0**-60).fit(X, [1., 0., 0.]).exact[2]
    # The third row is the only substantial distinction between active columns.
    X = np.array([[1., 1.], [0., 1e-7], [0., 1.]])
    fit = cv.Lasso(0.01).fit(X, X @ np.ones(2))
    assert fit.active.size == 2 and not fit.exact[2]


@pytest.mark.parametrize("bounds", [(-1e308, 1e308), (0., np.inf), (np.nan, 1.), (1., 1.)])
def test_bad_bridge_range(bounds):
    with pytest.raises(ValueError):
        cv.ZeroBridge(bounds)


@pytest.mark.parametrize("args", [(0, 0, 1, 2), (0, 0, 2, 1), (0, 0, 2, 2.5),
                                  (0, -1, 2, 2), (np.inf, 0, 2, 2), (0, np.nan, 2, 2)])
def test_bad_bridge_inputs(args):
    with pytest.raises(ValueError):
        cv.ZeroBridge((0, 1)).interval(*args)


def test_frozen_selection_reverses_gap_covariance_so_requires_refits():
    x = np.tile([-1., 1.], 100)
    X, y = x[:, None], 1 + x
    model = cv.Standardized(cv.Ridge(1.0))
    frozen = cv.cv_trace(model, X, y)
    exact = cv.cv_trace(model, X, y, method="refit")
    fixed = cv.cv_trace(lambda A, b: lambda Z: np.full(len(Z), 0.5), X, y, method="refit")
    np.testing.assert_allclose(frozen.losses, fixed.losses)
    assert np.mean((fixed.column_sums - frozen.column_sums) * x) == pytest.approx(0.5, abs=.02)
    assert np.mean((fixed.column_sums - exact.column_sums) * x) == pytest.approx(-1, abs=.02)
    for result in (frozen, cv.CVTraceResult.from_table(
            fixed.losses, np.zeros((len(y), len(y))), 5, frozen_preprocessing=True,
            info={"loss": "squared"})):
        selected = cv.select_winner([result, fixed])
        assert selected.frozen_preprocessing and selected.limits is None
        assert selected.winner_locked is selected.winner_locked_training is None
        for kind in ("truncated", "joint"):
            with pytest.raises(ValueError, match="refit"):
                selected.interval(kind=kind)
        with pytest.raises(ValueError, match="refit"):
            selected.median_unbiased_estimate()
        assert np.isfinite(selected.interval(kind="simultaneous")).all()
    assert np.isfinite(cv.select_winner([exact, fixed]).interval()).all()


@pytest.mark.parametrize("bad", [0.0, np.zeros((4, 1)), np.full((4, 2), np.inf)])
def test_paired_blocks_checked_before_subtraction(bad):
    class Bad(cv.models.FoldFit):
        def losses(self, X, y):
            return y

        def delta(self, X, y, cols):
            return bad

    from cvtrace.models.paired import _DifferenceFit

    X = np.arange(4.)[:, None]
    good = cv.Ridge().fit(X, X[:, 0])
    for fits in ((Bad(), good), (good, Bad())):
        with pytest.raises(ValueError, match="deletion"):
            _DifferenceFit(*fits).delta(X, X[:, 0], np.arange(2))


def _pool(model, preprocess="fold"):
    rng = np.random.default_rng(42)
    X = rng.normal(size=(100, 4))
    data = datasets.Dataset("toy", X, X[:, 0] + rng.normal(size=len(X)), "regression")
    return simulation.Pool(data, simulation.Cell("toy", model, 40, preprocess=preprocess))


@pytest.mark.parametrize("preprocess", ["fold", "pool"])
def test_grid_budget_and_refits(preprocess, monkeypatch):
    pool = _pool("grid_ridge", preprocess)
    runs = []
    original = reproduce_tables.cross_validate

    def observe(*args, **kwargs):
        runs.append(original(*args, **kwargs))
        return runs[-1]

    monkeypatch.setattr(reproduce_tables, "cross_validate", observe)
    row = reproduce_tables.coverage_replicate(pool, pool.cell, 0, 1, {})
    assert len(runs) == len(reproduce_tables.RIDGE_GRID)
    assert all(not r.frozen_preprocessing for r in runs)
    assert {base for base, extra in row["fits"].values()} == {15}
    extra = 3 * 40 * 4 if preprocess == "fold" else 0
    assert row["fits"]["selection_joint"] == [15, extra]
    assert row["intervals"]["selection_joint"] == list(cv.select_winner(runs).interval())


def test_target_specific_holdout_variance_and_summary(monkeypatch):
    pool = _pool("ridge")
    scored = []

    def spy(fits, pool, rest):
        points = np.stack([fit.losses(pool.rows(rest), pool.y[rest]) for fit in fits])
        scored.append(points.mean(axis=0))
        return simulation.mean_losses(fits, pool, rest)

    monkeypatch.setattr(reproduce_tables, "mean_losses", spy)
    row = reproduce_tables.budget_replicate(pool, pool.cell, 0, 1, {"reduced": True})
    cv_losses, full, first, ten, halves = scored
    assert not np.isclose(full.var(), cv_losses.var())
    for name, pointwise in (("full_sample_risk", full), ("dietterich_5x2", first),
                            ("five_x_two_cv", ten), ("fava_brs", halves),
                            ("bates_nested_cv", full)):
        assert row["target_noise"][name] == pytest.approx(pointwise.var(ddof=1) / len(full))
    summary = reproduce_tables.summarize(pool.cell, [row, row], len(pool), "budget")
    for method, target, key in (("dietterich_5x2", "native_target", "dietterich_5x2"),
                                ("cvtrace_analytic_z", "full_sample_risk", "full_sample_risk")):
        result = next(r for r in summary if r["target"] == target and r["method"] == method)
        lo, hi = row["target_intervals"][key][method]
        assert result["mean_width_holdout_shared"] == pytest.approx(hi - lo)
        assert [lo, hi] != row["adjusted_shared"][method]


@pytest.mark.parametrize("ends", [(1., 2.), (-2., -1.), (-np.inf, 1.)])
def test_no_reflection_of_selection_intervals(ends):
    result = cv.CVTraceResult.from_table(np.zeros(4), np.zeros((4, 4)), 2)
    record = simulation.Record(result, np.zeros(5))
    record.ends("selection", ends, result, True)
    for key in ("adjusted", "adjusted_shared"):
        assert record.data[key]["selection"] == list(ends)
    record = simulation.Record(result, np.arange(5.) / 100)
    record.ends("selection", ends, result, True)
    lo, hi = record.data["adjusted_shared"]["selection"]
    assert lo <= ends[0] and hi >= ends[1]
    assert np.sign([lo, hi]).tolist() == np.sign(ends).tolist()


@pytest.mark.parametrize("outputs", [1, 3])
def test_kernel_ridge_exact_dual_deletions(outputs):
    rng = np.random.default_rng(11)
    X, y = rng.normal(size=(20, 4)), rng.normal(size=(20, outputs))
    if outputs == 1:
        y = y.ravel()
    model = cv.KernelRidge(kernel=lambda a, b: (1 + a @ b.T)**2, lam=0.07)
    exact = cv.cv_trace(model, X, y)
    brute = cv.cv_trace(model, X, y, method="refit")
    assert exact.n_extra_fits == 0 and brute.n_extra_fits == 80
    for field in ("losses", "column_sums", "q", "C"):
        np.testing.assert_allclose(getattr(exact, field), getattr(brute, field), atol=1e-10)



@pytest.mark.parametrize("bad", [np.nan, np.inf, -np.inf])
def test_nonfinite_inputs_and_statistics(bad):
    y = np.arange(4.)
    for model in (cv.Ridge, cv.Logistic, cv.Lasso):
        with pytest.raises(ValueError):
            model(bad)
    result = cv.CVTraceResult.from_table(y, np.zeros((4, 4)), 2)
    for key in ("D", "C", "column_sums", "losses", "q"):
        with pytest.raises(ValueError):
            replace(result, **{key: bad if key in ("D", "C") else np.full(4, bad)})
    for call in (lambda: result.expected_risk_variance(population=bad),
                 lambda: cv.within_fold_variance([0, 0, 1, bad], 2),
                 lambda: cv.satterthwaite_df(y, [0, bad, 0, 0], 2),
                 lambda: cv.satterthwaite_df(y, y, 2, variance=bad),
                 lambda: cv.studentized_interval(0, bad, 2),
                 lambda: cv.studentized_interval(0, 1, bad)):
        with pytest.raises(ValueError):
            call()


def test_shape_and_overflow_checks():
    # An unrepresentable upper endpoint on the log scale is unbounded.
    assert cv.studentized_interval(1., 1e3, 10., "log") == (0., np.inf)
    y = np.arange(4.)
    for call in (lambda: cv.within_fold_variance(y * 1e200, 2),
                 lambda: cv.satterthwaite_df(y, y * 1e200, 2),
                 lambda: cv.satterthwaite_df(y, y.reshape(2, 2), 2),
                 lambda: cv.studentized_interval(1., 1e308, 10.),
                 lambda: cv.CVTraceResult(y, 2, 1., 0., y[:3]),
                 lambda: cv.CVTraceResult(y, 2, 1., 0., y, y[:3])):
        with pytest.raises(ValueError):
            call()


@pytest.mark.parametrize("bad", [np.nan, np.inf])
def test_nonfinite_scores_and_labels(bad):
    for call in (lambda: margin_loss("zero_one", np.array([bad])),
                 lambda: class_loss("zero_one", [[bad, 0]], ["a", "b"], ["a"]),
                 lambda: point_loss("zero_one", [bad], [1]),
                 lambda: point_loss("zero_one", [1], np.array([bad], dtype=object)),
                 lambda: point_loss("absolute", [bad], [0]),
                 lambda: cv.NearestNeighbors(loss="zero_one").fit([[0], [1]], [1, bad])):
        with pytest.raises(ValueError):
            call()
    labels = np.array(["a", "b"], dtype=object)
    np.testing.assert_array_equal(point_loss("zero_one", labels, labels), [0, 0])
    assert point_loss("brier", np.array([0], dtype=np.uint8), np.array([1], dtype=np.uint8)) == 1


def test_logistic_deleted_scores_enforce_leverage():
    fit = cv.Logistic().fit([[0.], [1.]], [0, 1])
    fit.unstable[0] = True
    with pytest.raises(ValueError, match="leverage"):
        fit.deleted_scores([[0.]], np.array([0]))


def test_foreign_tiny_ridge_and_invalid_penalty_rejected():
    X = np.tile([0., 1.], 10)[:, None]
    y = X.ravel()
    fits = cv.cv_trace(cv.Ridge(1e-12), X, y, keep_fits=True).fits
    for lam in (1e-11, -1e-12, 0, np.inf, np.nan):
        with pytest.raises(ValueError):
            cv.fixed_risk_variance(X, y, lam=lam, fits=fits)


def test_custom_loss_scale_requires_explicit_opt_in():
    X = np.tile([0., 1.], 10)[:, None]
    y = X.ravel()
    custom = cv.BlackBox(lambda A, b: lambda Z: Z[:, 0], lambda z, y: abs(z - y))
    known = cv.Ridge()
    runs = [cv.cv_trace(m, X, y, method="refit") for m in (custom, known)]
    with pytest.raises(ValueError, match="allow_custom_loss_mismatch"):
        cv.select_winner(runs)
    with pytest.raises(ValueError, match="allow_custom_loss_mismatch"):
        cv.paired_cv_test(custom, known, X, y)
    assert cv.select_winner(runs, allow_custom_loss_mismatch=True).winner == 0
    assert cv.paired_cv_test(custom, known, X, y, allow_custom_loss_mismatch=True).difference < 0


def test_black_box_refit_uses_actual_training_rows():
    sizes = []

    def learn(X, y):
        sizes.append(len(y))
        return lambda Z: np.full(len(Z), np.mean(y))

    cv.cv_trace(cv.BlackBox(learn), np.ones((4, 1)), np.zeros(4), K=2, method="refit")
    assert sizes == [2, 2, 1, 1, 1, 1]


def test_fresh_digest_and_listing_after_metadata_preserving_edit(tmp_path, monkeypatch):
    monkeypatch.setenv("DATA_CACHE_DIR", str(tmp_path))
    monkeypatch.setenv("DATA_DIR", str(tmp_path))
    f = next(iter(datasets.REGISTRY["wine_quality"].prepared))
    item = replace(f, sha256=hashlib.sha256(b"old").hexdigest())
    assert datasets.find_file(item) is None
    path = tmp_path / item.name
    path.write_bytes(b"old")
    assert datasets.find_file(item, fresh=True) == path
    stamp = path.stat()
    assert datasets._digest(str(path), fresh=False) == item.sha256
    path.write_bytes(b"new")
    os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
    assert datasets.find_file(item, fresh=True) is None
    assert datasets._digest(str(path)) == hashlib.sha256(b"new").hexdigest()


def test_finite_pool_complement_and_documentation():
    rest = simulation.held_out(np.random.default_rng(42), 6, np.array([4, 0, 1]), None)
    assert list(rest) == [2, 3, 5]
    assert "independent-holdout" in simulation.__doc__.lower()
    text = (Path(__file__).resolve().parents[1] / "README.md").read_text()
    assert "finite pool" in text and "source checkout" in text


@pytest.mark.parametrize("bad", [True, np.bool_(False), 1.5, 2.5])
def test_integer_counts_are_strict(bad):
    for call in (lambda: cv.NearestNeighbors(bad), lambda: cv.TrajectoryNet(width=bad),
                 lambda: cv.TrajectoryNet(steps=bad),
                 lambda: cv.within_fold_variance(np.arange(10.), bad),
                 lambda: joint_quantiles(1, 2, bad), lambda: joint_quantiles(0, 0, bad)):
        with pytest.raises(ValueError):
            call()


def test_extreme_levels_use_survival_quantiles():
    level = np.nextafter(1., 0.)
    r = cv.CVTraceResult.from_table(np.arange(20.), np.zeros((20, 20)), 5)
    for df in ("normal", 10, "satterthwaite"):
        assert np.isfinite(r.interval(level=level, df=df)).all()
    for left, right in ((np.inf, np.inf), (1., 2.), (0, 0)):
        assert np.isfinite(joint_quantiles(left, right, 2, level)).all()
    assert np.isfinite(truncated_quantiles(np.inf, np.inf, level)).all()


def test_one_point_ensemble_refit_needs_no_oob_mean():
    model = cv.BaggedEnsemble(RandomForestRegressor(10, random_state=0), oob_missing="mean")
    with np.errstate(divide="raise", invalid="raise"):
        fit = model.fit([[0.]], [1.], nominal_size=2)
        assert fit.losses(np.array([[0.]]), [1.])[0] == 0.
        with pytest.raises(ValueError, match="only training point"):
            fit.delta(np.array([[0.]]), [1.], np.array([0]))
