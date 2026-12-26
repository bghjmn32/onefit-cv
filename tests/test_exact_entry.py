"""Cross-component tests for loss formation, fitting and inference boundaries."""

import math
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction
from statistics import NormalDist

import numpy as np
import pytest
from sklearn.base import BaseEstimator
from sklearn.ensemble import RandomForestRegressor

import cvtrace as cv
from cvtrace import baselines as B
from cvtrace.core import _UNIT, _Dyadic, _dyadic
from cvtrace.models import BaggedEnsemble, LossDifference
from cvtrace.models.base import FoldFit, Model

ROWS = np.array([[-1., 0.], [1., 0.], [-1., 1.], [1., 1.]])
ZERO = np.zeros(4)


@pytest.fixture(autouse=True, params=["native", "binary64"])
def precision(request, monkeypatch):
    if request.param == "binary64":
        monkeypatch.setattr(np, "longdouble", np.float64)


@pytest.mark.parametrize("model", [
    cv.Ridge(2.**999, "primal"), cv.Ridge(2.**999, "dual"),
    cv.KernelRidge(lambda x, z: x @ z.T, 2.**999),
])
def test_gain_underflows_before_displacement(model):
    X, y = np.array([[2.**-100], [0.]]), np.array([2.**1000, 0.])
    Z, u = np.ones((1, 1)), np.zeros(1)
    fit = model.fit(X, y)
    cold = model.fit(X[1:], y[1:], nominal_size=2)
    assert fit.inverse.dtype == np.float64
    assert (fit.losses(Z, u) - cold.losses(Z, u))[0] == 2.**-200
    assert fit.delta(Z, u, np.array([0]))[0, 0] == 2.**-200


@pytest.mark.parametrize("form", ["primal", "dual"])
def test_inverse_exceeds_display_range(form):
    tiny = 2.**-530
    fit = cv.Ridge(tiny*tiny, form).fit([[tiny], [0.]], [3., 0.])
    assert np.isinf(fit.inverse[0, 0])
    assert fit.delta([[tiny]], [0.], np.array([0]))[0, 0] == pytest.approx(1.)


def test_all_binary_exponents_share_one_exact_unit():
    powers = np.ldexp(np.ones(2098), np.arange(-1074, 1024))
    x = np.r_[powers, -powers, np.finfo(float).max, -np.finfo(float).max, -0.]
    units = _dyadic(x)
    assert all(v * d == n * _UNIT for v, (n, d) in
               zip(units, (z.as_integer_ratio() for z in x), strict=True))
    np.testing.assert_array_equal(_Dyadic(units).rounded(), x)


def test_amplified_subnormal_margin():
    X = 2.**-474 * np.array([[5.5], [1.5]])
    Z, y = np.array([[2.**300]]), np.ones(2)
    model = cv.OneStepNet(tau=2.**-600, loss="zero_one", init=(np.zeros((1, 1)), np.ones(1)))
    fit, cold = model.fit(X, y), model.fit(X[1:], y[1:], nominal_size=2)
    assert fit.deleted_predictions(Z, np.array([0]))[0, 0] == cold.predict(Z)[0] == 0.
    assert cold.losses(Z, y[:1])[0] == 1.
    assert fit.delta(Z, y[:1], np.array([0]))[0, 0] == -1.
    assert fit.extra_fits == 0


def test_deleted_gradient_at_accepted_nonstationary_fit():
    X, y = np.full((2, 1), 1e-10), np.ones(2)
    fit = cv.Logistic().fit(X, y)
    assert fit.gradient[0] == -1e-10
    score = fit.deleted_scores([[1e10]], np.array([0]))[0, 0]
    assert score == pytest.approx(1.)


@pytest.mark.parametrize("shape", [(5, 2), (3, 5)])
def test_deleted_newton_matches_direct_step(shape):
    rng = np.random.default_rng(16)
    X = rng.normal(size=shape)
    y = rng.choice([-1., 1.], len(X))
    fit = cv.Logistic(tol=.03).fit(X, y)
    w = fit.coef
    ridge = .25 * len(X)
    direct = []
    for j in range(len(X)):
        z, t = np.delete(X, j, 0), np.delete(y, j)
        s = 1 / (1 + np.exp(t * (z @ w)))
        H = (z.T * (s * (1 - s))) @ z + ridge * np.eye(len(w))
        direct.append(w - np.linalg.solve(H, ridge * w - z.T @ (t * s)))
    actual = fit.deleted_scores(np.eye(len(w)), np.arange(len(X)))
    np.testing.assert_allclose(actual, np.array(direct).T, atol=1e-14)


def _large_offset(train, y):
    p = train[:, 0].sum()

    def predict(Z):
        x = Z[:, 0]
        return np.where(Z[:, 1] == 1, 2.**60 * (1 - p*p) + p*x, (1 + p)*x)
    return predict


@pytest.mark.parametrize("options", [dict(method="refit"), dict(method="subsample", m=1)])
def test_center_exact_refits(options):
    r = cv.cv_trace(_large_offset, ROWS, ZERO, 2, loss=lambda p, y: p, **options)
    assert (r.D, r.C, r.variance()) == (1., 8., 2.)
    assert r.standard_error() == pytest.approx(math.sqrt(.5))


def _candidate(e, s):
    delta = np.zeros((4, 4))
    delta[:2, 2:] = delta[2:, :2] = np.asarray(s) / 2
    return cv.CVTraceResult.from_table(np.tile(e, 2), delta, 2)


def test_correct_before_centering():
    A = 2.**200
    assert _candidate([A, 0.], [-A, 1.]).expected_risk_variance() == .5
    first = _candidate([1., 0.], [-A, 0.])
    second = _candidate([1., 1.], [-A, -2.])
    grid = cv.select_winner([first, second])
    assert grid.winner == 0
    assert grid.limits == pytest.approx((math.sqrt(2.), math.inf))


def test_exact_column_totals_survive_display_rounding():
    A = 2.**200
    delta = np.zeros((4, 4))
    delta[:2, 2:] = delta[2:, :2] = [[-A, 0.], [1., 0.]]
    r = cv.CVTraceResult.from_table([A, 0., A, 0.], delta, 2)
    assert r.column_sums[0] == -A
    assert r.expected_risk_variance() == .5


def test_refit_columns_survive_display_rounding():
    A = 2.**200

    def fit(X, y):
        changed = len(X) == 1 and X[0, 0] > 0
        return lambda Z: np.array([2*A, -1.]) if changed else np.array([A, 0.])

    r = cv.cv_trace(fit, ROWS, ZERO, 2, method="refit", loss=lambda prediction, y: prediction)
    assert r.column_sums[0] == -A
    assert r.expected_risk_variance() == .5


class _Diamond(BaseEstimator):
    def __init__(self, a, b, c):
        self.a, self.b, self.c = a, b, c

    def __sklearn_clone__(self):
        x, y = [], []
        return type(self)((x,), (y,), y)

    def fit(self, X, y):
        pytest.fail("invalid clone reached training")

    def predict(self, X):
        return np.zeros(len(X))


def test_clone_rechecks_both_paths_through_tuple():
    shared = ([],)
    with pytest.raises(ValueError, match="shared parameter"):
        cv.BlackBox(_Diamond(shared, shared, [])).fit(ROWS, ZERO)


def test_valid_clone_preserves_cycles_and_large_collections():
    from cvtrace.models.base import _clone_estimator

    class Good(_Diamond):
        def __sklearn_clone__(self):
            return deepcopy(self)

    cycle = []
    cycle.append(cycle)
    shared = (cycle,)
    cloned = _clone_estimator(Good(shared, dict.fromkeys(range(1500), shared), set(range(1500))))
    assert cloned.a[0] is cloned.b[1499][0] is cloned.a[0][0]
    assert cloned.a[0] is not cycle


def test_repeated_frozenset_cannot_merge_public_slots():
    from cvtrace.models.base import _clone_estimator

    class Item:
        __slots__ = ("payload",)

        def __init__(self, value):
            self.payload = value

    class Bad(_Diamond):
        def __sklearn_clone__(self):
            x, y = Item([]), Item([])
            return type(self)(frozenset([x]), frozenset([y]), y.payload)

    shared = frozenset([Item([])])
    with pytest.raises(ValueError, match="structure"):
        _clone_estimator(Bad(shared, shared, []))


def test_clone_rejects_replaced_container_and_cycle():
    class Changed(_Diamond):
        def __sklearn_clone__(self):
            return type(self)([1], (1, 2), [])

    loop = []
    loop.append(loop)
    with pytest.raises(ValueError, match="structure"):
        cv.BlackBox(Changed((1,), (1,), loop)).fit(ROWS, ZERO)


@pytest.mark.parametrize("scale,d", [(2.**-600, 1), (2.**600, 4), (1e155, 2), (1., 5)])
def test_exact_neighbor_ranking(scale, d):
    X = np.full((3, d), scale)
    X[1:] = 0.
    fit = cv.NearestNeighbors().fit(X, [1., 0., 2.])
    Z = np.zeros((1, d))
    assert fit.losses(Z, [0.])[0] == 0.
    np.testing.assert_array_equal(fit._neighbors(Z), [[1, 2]])
    np.testing.assert_array_equal(fit.delta(Z, [0.], [1, 2]), [[-4., 0.]])


def test_near_tie_uses_all_coordinates():
    fit = cv.NearestNeighbors().fit([[1., 2.**-40], [1., 0.]], [1., 0.])
    assert fit.losses([[0., 0.]], [0.])[0] == 0.


class _Linear(Model):
    loss = "squared"

    def __init__(self, offset):
        self.offset = offset

    def fit(self, X, y, nominal_size=None):
        offset = self.offset
        p = 1 + X[:, 0].sum() / 2

        class Fit(FoldFit):
            def losses(self, Z, u):
                return np.full(len(Z), offset) if offset else p * Z[:, 0]

            def delta(self, Z, u, cols):
                effect = np.outer(Z[:, 0], X[cols, 0]) / 2
                return effect * (not offset)
        return Fit()


@pytest.mark.parametrize("method", ["analytic", "refit", "subsample"])
def test_paired_held_out_contrasts(method):
    a, b = _Linear(2.**60), _Linear(0.)
    r = cv.paired_cv_test(a, b, ROWS, ZERO, 2, method=method, m=1)
    assert r.difference == 2.**60
    assert (r.trace.D, r.trace.C, r.trace.standard_error()) == (2., 2., 1.)
    assert r.trace.df() == 1e6
    assert r.trace.n_base_fits == 4
    if method != "subsample":
        assert r.trace.expected_risk_variance() == 2.


def test_paired_contrast_mean_and_influence_use_both_vectors():
    A = 2.**60
    design = np.array([[A, -1.], [0., 0.], [-A, 0.], [0., 0.]])
    models = [cv.BlackBox(lambda X, y, i=i: lambda Z: Z[:, i], loss=lambda p, y: p)
              for i in range(2)]
    result = cv.cv_trace(LossDifference(*models), design, ZERO, 2, method="refit")
    assert result.estimate == .25
    assert result.df(truncate=False) == pytest.approx(6 * A**2)


def _probe(start, rate, score):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, sgd

    x, y = torch.tensor(ROWS.T)
    return CVProbe(x.new_tensor(start), lambda p, x, y: -p*x, score, sgd(rate), x, y, 1, 2)


def test_probe_refits():
    torch = pytest.importorskip("torch")

    def score(p, x, y):
        return torch.where(y == 1, 2.**60 * (1 - p*p) + p*x, (1 + p)*x)

    probe = _probe(0., 2., score)
    assert probe.refit_cross_term(2) == probe.refit_cross_term(1) == 8.


def test_live_and_recorded_pairs():
    pytest.importorskip("torch")
    from cvtrace.cvprobe import PairedProbe, compare

    a = _probe(1., 1., lambda p, x, y: 2.**60 + 0*p*x)
    b = _probe(1., 1., lambda p, x, y: p*x)
    live = PairedProbe(a, b)
    options = dict(h=1, rounds=2, check=0)
    stored = compare(a.record(0, **options), b.record(0, **options))
    for result in (live.run(**options), stored):
        assert (result.D, result.C_raw, result.C, result.se) == (2., 2., 2., 1.)
        assert result.effective_errors > 0
    assert live.refit_cross_term(2) == 2.


def test_nonfinite_blocks(monkeypatch):
    probe = _probe(1., 1., lambda p, x, y: p*x)
    huge = Fraction(10**400)
    for blocks in ([huge, math.nan], [huge, 2 * huge]):
        monkeypatch.setattr(probe, "cross_term", lambda *args, data=blocks: data)
        result = probe.run(h=1, rounds=2, check=0)
        if blocks[1] is math.nan or np.longdouble is np.float64:
            assert not np.isfinite(result.C_raw)
            assert result.method == "bound" and result.C == result.C_max
        if blocks[1] is math.nan:
            assert math.isnan(result.C_se)
        elif np.longdouble is np.float64:
            assert result.C_se == math.inf
        else:
            assert result.C_se > 0


@pytest.mark.parametrize("options", [
    dict(finite_holdout=0), dict(finite_holdout=1.5), dict(finite_holdout=np.inf),
    dict(loss_bounds=(1., 0.)), dict(loss_bounds=(0., np.nan)), dict(clip="bad"),
    dict(holdout_losses=np.zeros((3, 4))), dict(holdout_losses=np.zeros((2, 1))),
    dict(finite_holdout=4, holdout_losses=np.zeros(5)),
])
def test_invalid_options_precede_fits(options):
    def stop(X, y):
        pytest.fail("unexpected training")
    with pytest.raises(ValueError):
        cv.paired_cv_test(stop, stop, ROWS, ZERO, 2, **options)
    with pytest.raises(ValueError):
        cv.cv_trace(stop, ROWS, ZERO, 2, **options)


def test_inference_defaults_are_applied_and_owned():
    raw = cv.cv_trace(_large_offset, ROWS, ZERO, 2, loss=lambda p, y: p, method="refit")
    holdout = np.array([0., 1., 2.])
    opts = dict(clip=False, holdout_losses=holdout, finite_holdout=3)
    r = cv.cv_trace(_large_offset, ROWS, ZERO, 2, loss=lambda p, y: p, method="refit", **opts)
    expected = raw.standard_error(**opts)
    holdout[:] = 0.
    assert r.standard_error() == expected
    assert r.variance() == raw.raw_variance
    assert r.interval_report().evaluation_source == "holdout_losses"
    assert r.standard_error(True, 10) == raw.standard_error(True, 10)


def test_numeric_brier_preflight():
    def stop(X, y):
        pytest.fail("unexpected training")
    for args, call in [((stop,), cv.cv_trace), ((stop, stop), cv.paired_cv_test)]:
        with pytest.raises(ValueError, match="brier"):
            call(*args, ROWS, ROWS[:, 0], 2, loss="brier")


@pytest.mark.parametrize("model", [
    cv.Logistic(), cv.ElasticNet(), cv.Lasso(), cv.OneStepNet(), cv.TrajectoryNet(),
    BaggedEnsemble(RandomForestRegressor()), cv.NearestNeighbors(loss="zero_one"),
    cv.NearestNeighbors(), cv.Ridge(), cv.KernelRidge(lambda a, b: a @ b.T),
    LossDifference(cv.Ridge(), cv.Ridge()), cv.Standardized(cv.Ridge()),
])
def test_training_shapes(model):
    for y in (np.empty((4, 0)), np.ones(3), np.ones(5)):
        with pytest.raises(ValueError):
            model.fit(ROWS, y)
    with pytest.raises(ValueError):
        model.fit(ROWS[:0], ZERO[:0])
    if isinstance(model, (cv.Logistic, cv.ElasticNet, cv.TrajectoryNet, BaggedEnsemble)) or (
        isinstance(model, cv.NearestNeighbors) and model.loss == "zero_one"
    ):
        for d in (1, 2):
            with pytest.raises(ValueError, match="scalar response"):
                model.fit(ROWS, np.ones((4, d)))
    else:
        assert model.fit(ROWS, ZERO[:, None]).losses(ROWS, ZERO[:, None]).shape == (4,)


def test_log_coordinates():
    r = 1e-100
    expected = math.exp(math.log(r) + 720)
    assert cv.studentized_interval(r, 720*r, 1., "log") == pytest.approx((0., expected))
    assert cv.studentized_interval(1., 1000., 1., "log") == (0., math.inf)
    probe = _probe(1., 1., lambda p, x, y: p*x)
    base = probe.run(check=0)
    se = 720*r / -NormalDist().inv_cdf((1 - .95) / 2)
    result = replace(base, estimate=r, nonnegative=True, D=4*se**2, C=0.)
    assert result.interval(log=True) == pytest.approx((0., expected))


@pytest.mark.parametrize("x", [2., np.full(100, 2.), np.r_[-1., np.ones(99)]])
def test_bridge_rejects_incompatible_observations(x):
    bridge = cv.ZeroBridge((0., 1.))
    for call in (lambda: bridge.applies(x, 0., 100), lambda: bridge.interval(x, 0., 2, 50),
                 lambda: bridge.p_value(-1., x, 0., 2, 50)):
        with pytest.raises(ValueError, match="outside"):
            call()
    assert bridge.applies(1. + 1e-10, 0., 100)


def test_exact_baseline_contrasts():
    A = 2.**200
    table = np.array([[A, 0.], [A, 2.]])
    for method, se in ((B.naive_fold_z, .5), (B.naive_fold_t, .5),
                       (B.nadeau_bengio_t, math.sqrt(.75))):
        out = method(table)
        assert out.half_width / out.quantile == pytest.approx(se)
    for method in (B.dietterich_5x2, B.five_x_two_cv, B.corrected_resampled_t):
        rows = iter(list(table) * 5)
        options = dict(K=2, repeats=1) if method == B.corrected_resampled_t else {}
        out = method(lambda tr, te, it=rows: next(it), 4, **options)
        se = math.sqrt(.75 if options else .5)
        assert out.half_width / out.quantile == pytest.approx(se)


def test_replacement_baseline_and_resampled_correlation():
    def evaluate(tr, te):
        return np.resize([2.**200, float(te[-1])], len(te))

    def control(tr, te):
        return np.resize([0., float(te[-1])], len(te))

    out = B.austern_zhou_half_sample(evaluate, 8, 2)
    assert out.half_width == B.austern_zhou_half_sample(control, 8, 2).half_width > 0
    values = np.array([2.**200, 1., -2.**200, 3.])
    assert B.fava_brs(lambda tr, te: values, 8, repeats=2).center == 1.
