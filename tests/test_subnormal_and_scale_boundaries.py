"""Numerical boundaries for hard decisions, variance estimates and resampling."""

from unittest.mock import patch

import numpy as np
import pytest

import cvtrace as cv
from cvtrace import baselines as B
from cvtrace.models import neural


@pytest.fixture(autouse=True, params=[False, True], ids=["native", "binary64"])
def precision(request, monkeypatch):
    if request.param:
        monkeypatch.setattr(np, "longdouble", np.float64)
    with np.errstate(over="raise", invalid="raise"):
        yield


@pytest.mark.parametrize("weight,tau", [(1., 4.), (2.**600, 2.**-598), (2.**600, 4.)])
def test_subnormal_margin_matches_cold_deletion(weight, tau):
    X = 2.**-537 * np.array([[9 / 8], [1 / 4]] * 2)
    y = np.ones(4)
    model = cv.OneStepNet(tau=tau, loss="zero_one", init=(np.zeros((1, 1)), np.array([weight])))
    with patch.object(model, "fit", wraps=model.fit) as fit:
        analytic = cv.cv_trace(model, X, y, K=2)
        assert fit.call_count == analytic.n_base_fits == 2
    exact = cv.cv_trace(model, X, y, K=2, method="refit")
    assert analytic.n_extra_fits == 0
    assert analytic.C == exact.C
    if weight * tau == 4:
        assert analytic.C == .5
    for name in ("losses", "column_sums", "q"):
        np.testing.assert_array_equal(getattr(analytic, name), getattr(exact, name))


@pytest.mark.parametrize("base,shift,rebuild", [
    (2.**-1022, -1., True), (1., 2.**-1022, True),
    (6 * 2.**-1022, 5 * 2.**-1022, True), (2e-300, 1e-300, False),
])
def test_hidden_operand_selects_cached_reconstruction(base, shift, rebuild):
    model = cv.OneStepNet(loss="zero_one", init=(np.zeros((1, 1)), np.array([2.**600])))
    fit = model.fit(np.array([[shift], [base - shift]]), np.ones(2))
    # Isolate the operand test from the relative cancellation bound.
    fit.W[:] = base
    fit._dW[0] = shift
    fit._abs_W[:] = abs(base)
    with patch.object(neural, "_forward", wraps=neural._forward) as forward:
        fit.deleted_predictions(np.ones((1, 1)), np.array([0]))
    assert forward.call_count == int(rebuild)


@pytest.mark.parametrize("loss_unit", [1., 2.**-220])
def test_constant_trace_offset_retains_loss_spread(loss_unit):
    z = np.tile([-1., 1., -1., 1.], 2)
    e = np.tile([0., 0., 0., 1.], 2) * loss_unit
    delta = (.75 * 2.**330) * (np.outer(z, z) - 1.)
    r = cv.CVTraceResult.from_table(e, delta, 2)
    assert r.D == loss_unit**2 / 4 and r.C == 2.**662
    assert np.all(r.q == r.C)
    assert cv.clip_variance(r.D, r.C, 2, 4) == r.variance() == 2 * r.D
    assert r.variance("proved") == 2 * r.D
    assert r.standard_error() / loss_unit == pytest.approx(.25)
    assert r.df() == pytest.approx(42.)
    report = r.interval_report()
    assert report.truncated == "upper" and report.variance == 2 * r.D
    assert report.df == pytest.approx(42.)
    assert np.isfinite(report.interval).all()
    assert cv.select_winner([r, r]).standard_error == r.standard_error()
    assert cv.clip_variance(r.D, -r.C, 2, 4, lower=.25) == r.D / 4
    assert cv.clip_variance(r.D, -r.C, 2, 4) == 0.
    assert cv.clip_variance(0., r.C, 2, 4) == 0.


def test_influence_uses_centered_trace_scale():
    e = np.tile([0., 0., 0., 1.], 2)
    variation = np.tile([-1., 1., 1., -1.], 2)
    for exponent in (-530, 305, 510):
        losses = np.ldexp(e, exponent)
        q = np.ldexp(variation, 2 * exponent)
        variance = np.ldexp(.5, 2 * exponent)
        ref = cv.satterthwaite_df(e, variation, 2, .5, truncate=False)
        if exponent == 305:
            q += 2.**660
        assert cv.satterthwaite_df(losses, q, 2, variance, truncate=False) == pytest.approx(ref)
    assert cv.satterthwaite_df(e, 2.**660 + 2.**610 * variation, 2, .5) == 1.
    assert cv.satterthwaite_df(e * 8e153, variation * 6.4e307, 2, 3.2e307,
                              truncate=False) == pytest.approx(ref)


def test_sampling_error_restores_units_after_root():
    X = np.arange(8.)[:, None] / 8

    def run(scale):
        def learner(train, y):
            return lambda test: scale * test[:, 0] * train.mean()

        result = cv.cv_trace(learner, X, np.zeros(8), loss=lambda f, y: f, K=2, m=2, seed=3)
        return result.info["C_subsample_se"]

    unit = run(1.)
    assert unit > 0
    for scale in (8e153, 1e-145):
        assert run(scale) / scale / scale == pytest.approx(unit)


def test_reference_intervals_at_transition_scale():
    e = np.array([1., -1., 1., 1., -1., -1., -1., 1.])
    scale = 8e153

    def check(method, *args, **kwargs):
        def run(multiplier):
            values = multiplier * e
            if args:
                return method(lambda tr, te: values[te], *args, rng=0, **kwargs)
            return method(values.reshape(4, 2))

        ref, big = run(1.), run(scale)
        assert ref.n_fits == big.n_fits
        np.testing.assert_allclose(np.array(big.interval) / scale, ref.interval, atol=1e-14)

    for method in (B.bayle_within, B.bayle_all_pairs, B.naive_point_z, B.naive_fold_z,
                   B.naive_fold_t, B.austern_zhou_within, B.nadeau_bengio_t,
                   B.table_only_worst_case_mu):
        check(method)
    check(B.bates_nested_cv, 8, K=4, repeats=1)
    check(B.corrected_resampled_t, 8, K=4, repeats=2)
    check(B.dietterich_5x2, 8)
    check(B.five_x_two_cv, 8)
    check(B.austern_zhou_half_sample, 8, K=2)
    check(B.fava_brs, 8, repeats=4)


@pytest.mark.parametrize("mode", ["pairs", "pooled", "ring"])
def test_probe_error_preserves_large_contrasts(mode):
    pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe

    error = CVProbe._monte_carlo_error
    assert error([1.28e308, -1.28e308], 2, mode) == 1.28e308
    assert error([10**16 + 1, 10**16 - 1], 2, mode) == 1.
    assert error([1e16, 1e16 + 2.], 2, mode) == 1.
    assert error([1e16 + 1., 1e16 - 1.], 2, mode) == 0.
    assert error([0., 0.], 2, mode) == 0.
    assert np.isnan(error([1., np.inf], 2, mode))


def test_score_floor_and_inactive_hidden_unit():
    for weight, expected in ((2.**-1070, 1), (1., 0)):
        model = cv.OneStepNet(width=2, loss="zero_one",
                              init=(np.zeros((2, 1)), np.array([weight, 0.])))
        fit = model.fit(np.ones((2, 1)), np.ones(2))
        fit.W[0] = 1.
        fit._dW[0, 0] = .25
        with patch.object(neural, "_forward", wraps=neural._forward) as forward:
            fit.deleted_predictions(np.ones((1, 1)), np.array([0]))
        assert forward.call_count == expected


def test_constant_folds_and_extreme_covariance():
    losses = np.repeat([1., 3.], 2)
    for c in (2.**-1074, 2.**662):
        result = cv.CVTraceResult(losses, 2, 0., c, np.full(4, c))
        assert result.truncation() == "upper"
        assert result.standard_error() == 0.
        assert result.interval_report().branch == "undetermined"
        assert result.interval() == (-np.inf, np.inf)


def test_log_loss_floor_applies_only_to_wrapped_probabilities():
    from cvtrace.models.base import class_loss
    from cvtrace.models.glm import margin_loss

    wrapped = class_loss("log_loss", [[1., 0.]], [0, 1], [1])
    assert wrapped[0] == -np.log(np.finfo(float).eps)
    assert margin_loss("log_loss", np.array([-1000.]))[0] == 1000.
