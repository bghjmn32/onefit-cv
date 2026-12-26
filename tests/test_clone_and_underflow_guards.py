"""Numerical range, clone independence and validation at public entry points."""

import re
from copy import deepcopy
from dataclasses import dataclass
from decimal import Decimal
from enum import Enum, IntEnum
from fractions import Fraction

import numpy as np
import pytest
from sklearn.base import BaseEstimator
from sklearn.ensemble import RandomForestClassifier, RandomForestRegressor

import cvtrace as cv
from cvtrace.bridge import bridge_threshold
from cvtrace.models import one_step_trace
from cvtrace.models.base import class_loss

SCALE = 8e153
SIGNS = np.array([-1., 1., -1., 1.])


@pytest.fixture(params=[False, True], ids=["host", "binary64"])
def binary64(request, monkeypatch):
    if request.param:
        monkeypatch.setattr(np, "longdouble", np.float64)
    with np.errstate(over="raise", invalid="raise"):
        yield request.param


def test_one_step_underflow():
    x = 2.**-550
    X, y = np.array([[x], [0.], [x], [0.]]), np.ones(4)
    net = cv.OneStepNet(tau=2.**202, loss="zero_one", init=(np.zeros((1, 1)), np.ones(1)))
    analytic = cv.cv_trace(net, X, y, K=2)
    refit = cv.cv_trace(net, X, y, K=2, method="refit")
    np.testing.assert_array_equal(analytic.q, refit.q)
    np.testing.assert_array_equal(analytic.q, [1, 0, 1, 0])
    assert analytic.C == refit.C == .5 and analytic.zero_retrain


class _Option(Enum):
    DEFAULT = 1


@dataclass(slots=True)
class _Config:
    payload: object


class _Parent:
    __slots__ = "payload"


class _Mixed(_Parent):
    __slots__ = ("__weakref__", "__dict__", "missing", "cycle")

    def __init__(self):
        self.payload = []
        self.extra = {}
        self.cycle = self


class _Configured(BaseEstimator):
    def __init__(self, config, mode="independent", option=_Option.DEFAULT):
        self.config, self.mode, self.option = config, mode, option

    def __sklearn_clone__(self):
        config = deepcopy(self.config)
        if self.mode == "same":
            config = self.config
        elif self.mode == "cached":
            if not hasattr(self, "_cache"):
                self._cache = []
            config.payload = self._cache
        elif self.mode == "view":
            config.payload = self.config.payload[::-1]
        elif self.mode != "independent":
            setattr(config, self.mode, getattr(self.config, self.mode))
        return type(self)(config, self.mode, self.option)

    def fit(self, X, y):
        if isinstance(self.config.payload, list):
            self.config.payload.append(len(y))
        return self

    def predict(self, X):
        return np.zeros(len(X))


@pytest.mark.parametrize(("config", "mode"), [
    (_Config([]), "same"), (_Config([]), "payload"), (_Config({}), "payload"),
    (_Config(np.arange(4)), "view"), (_Config(BaseEstimator()), "payload"),
    (_Mixed(), "payload"), (_Mixed(), "extra"),
])
def test_shared_config_rejected_before_fit(config, mode):
    with pytest.raises(ValueError, match="clone"):
        cv.cv_trace(_Configured(config, mode, None), SIGNS[:, None], SIGNS, K=2, method="refit")
    if isinstance(config.payload, list):
        assert config.payload == []


@pytest.mark.parametrize("config", [_Mixed(), _Config([]), _Config(np.arange(4))])
def test_independent_config_and_shared_enum(config):
    result = cv.cv_trace(_Configured(config), SIGNS[:, None], SIGNS, K=2, method="refit")
    assert result.n_extra_fits == 4
    if isinstance(config.payload, list):
        assert config.payload == []


def test_distinct_clones_cannot_share_a_cached_list():
    model = _Configured(_Config([]), "cached")
    with pytest.raises(ValueError, match="previous fit"):
        cv.cv_trace(model, SIGNS[:, None], SIGNS, K=2, method="refit")
    assert model._cache == [2]


def test_nonconstant_influence(binary64):
    delta = np.array([[0, 0, 1, 1], [0, 0, 0, 0], [1, -1, 0, 0], [0, 0, 0, 0]])
    result = cv.CVTraceResult.from_table(SIGNS * SCALE, delta * SCALE, 2)
    np.testing.assert_allclose(result.q / SCALE / SCALE, [0, 0, 2, -2])
    assert result.df() == cv.satterthwaite_df(result.losses, result.q, 2) == 3.
    assert np.isfinite(result.interval()).all()
    with pytest.raises(ValueError, match="spread"):
        cv.satterthwaite_df(SIGNS, result.q, 2)


def test_selection_with_large_variance(binary64):
    result = cv.CVTraceResult.from_table(SIGNS * SCALE, np.outer(SIGNS, SIGNS) * (SCALE / 2), 2)
    chosen = cv.select_winner([result, result])
    if binary64:
        assert np.isinf(chosen.variance_used)
    assert chosen.standard_error == result.standard_error()
    assert chosen.standard_error / SCALE == pytest.approx(1.)
    assert np.isfinite(chosen.interval()).all()
    other = cv.CVTraceResult.from_table((1. - SIGNS) * SCALE, np.zeros((4, 4)), 2)
    scaled = cv.select_winner([result, other])
    assert scaled.limits == pytest.approx((np.inf, 1.))


def test_record_and_live_reductions(binary64, monkeypatch):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, compare, sgd

    x = torch.tensor(SIGNS, dtype=torch.float64)
    probe = CVProbe(x.new_tensor(1.), lambda p, x, y: -p * x, lambda p, x, y: SCALE * p * x,
                    sgd(.5), x, torch.zeros_like(x), steps=1, K=2)
    monkeypatch.setattr(probe, "_draw_signs", lambda h: x[:h])
    rec = probe.record(0, h=2, rounds=1, check=0)
    for key in ("alpha", "beta"):
        assert torch.all(rec[key].abs() == SCALE)
    result = compare(rec)
    assert result.method == "records"
    assert result.C_raw / SCALE / SCALE == pytest.approx(1.)
    assert result.se / SCALE == pytest.approx(np.sqrt(3) / 2)
    # Two products of this size overflow before even the per-fold normalization.
    larger = CVProbe(x.new_tensor(1.), lambda p, x, y: -p * x, lambda p, x, y: SCALE * p * x,
                     sgd(.75), x, torch.zeros_like(x), steps=1, K=2)
    monkeypatch.setattr(larger, "_draw_signs", lambda h: x[:h])
    for mode in ("pairs", "pooled"):
        blocks = larger.cross_term(h=2, rounds=1, mode=mode)
        assert sum(blocks) / SCALE / SCALE == pytest.approx(2.25)


def test_moment_scaling(binary64):
    folds, a = cv.fold_indices(6, 3), np.ones((6, 1))
    for psi, v, tau, expected in [
        (a, a, SCALE, 1.6e307), (a, a, 2e154, 1e308),
        (a * 1e100, a * 1e100, 1e-200, .25),
        (a * 1e-100, a * 1e-100, 1e200, .25),
    ]:
        C, q = one_step_trace(psi, v, tau, 1, folds, return_q=True)
        assert C == pytest.approx(expected)
        np.testing.assert_allclose(q, expected)
    with pytest.raises(ValueError, match="float64"):
        one_step_trace(a, a, 1e155, 1, folds)


def test_mixed_moment_scales(binary64):
    psi = np.array([[1e200], [1e200], [1e-200], [1e-200]])
    C, q = one_step_trace(psi, np.ones_like(psi), 1., 1, cv.fold_indices(4, 2), return_q=True)
    assert C == pytest.approx(.5)
    np.testing.assert_allclose(q, .5)


def test_object_scalar_arithmetic():
    folds = cv.fold_indices(4, 2)
    for scalar in (np.uint8(128), np.float16(128)):
        a = np.array([[scalar]] * 4, dtype=object)
        assert one_step_trace(a, a, 1, 1, folds) == 128**4 / 2
        assert type(a[0, 0]) is type(scalar)
    psi = np.full((4, 1), Fraction(1, 3))
    v = np.array([[np.uint8(128)]] * 4, dtype=object)
    assert one_step_trace(psi, v, Fraction(1, 7), 1, folds) == Fraction(128**2, 2 * 21**2)


def test_narrow_scalars():
    assert cv.instability_ratio(1., np.int8(-128)) == 128.


def test_optimizer_scalars():
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import adam, sgd, zero_one

    g = torch.tensor([1., 2.], dtype=torch.float64)
    p = torch.zeros_like(g)

    def derivative(smoothing):
        opt = adam(np.float32(.5), smoothing=smoothing)
        return torch.func.jvp(lambda x: opt.smooth_update(p, opt.init(p), x, 0)[0],
                              (g,), (torch.ones_like(g),))[1]

    torch.testing.assert_close(derivative(np.uint8(128)), derivative(128.))
    opt = sgd(np.uint8(128), np.float32(.5), np.uint8(128))
    assert type(opt.momentum) is type(opt.step_size(0)) is float
    assert type(zero_one(lambda p, x, y: p, np.uint8(128)).bandwidth) is float
    for factory in (sgd, adam):
        with pytest.raises(ValueError):
            factory(True)


def test_public_boundaries():
    for value in (-1, np.inf, np.nan):
        with pytest.raises(ValueError):
            cv.overlap_floor(value, 100)
    for n in (False, 0, -1, 1.5):
        for fn in (bridge_threshold, cv.ZeroBridge((0., 1.)).error):
            with pytest.raises(ValueError):
                fn(n)
    for p in ([2., -1.], [.4, .4], [1. + 2e-12, 0.], [-2e-12, 1.]):
        with pytest.raises(ValueError, match="probabilit"):
            class_loss("brier", [p], [0, 1], [1])
    assert class_loss("brier", [[-1e-13, 1. + 1e-13]], [0, 1], [0])[0] <= 1.


@pytest.mark.parametrize("model", [
    cv.Ridge(), cv.KernelRidge(lambda X, Y: X @ Y.T), cv.Logistic(), cv.ElasticNet(),
    cv.Lasso(), cv.NearestNeighbors(), cv.OneStepNet(), cv.TrajectoryNet(),
    cv.BaggedEnsemble(RandomForestRegressor()), cv.BlackBox(BaseEstimator()),
    cv.Standardized(cv.Ridge()), cv.models.LossDifference(cv.Ridge(), cv.Ridge()),
])
def test_invalid_nominal_size(model):
    for size in (0, -1, False, 1.5):
        with pytest.raises(ValueError, match="nominal_size"):
            model.fit(SIGNS[:, None], SIGNS, nominal_size=size)


def test_single_replicate_table(capsys, tmp_path):
    from benchmarks.reproduce_tables import main
    from benchmarks.simulation import split_half_target

    with pytest.raises(SystemExit) as exc:
        main(["--preset", "smoke", "--replicates", "1", "--out", str(tmp_path)])
    assert exc.value.code == 2 and "--replicates must be at least 2" in capsys.readouterr().err
    assert not list(tmp_path.iterdir())
    with pytest.raises(ValueError, match="replicates"):
        split_half_target(np.array([1.]))


def test_enum_payloads_and_extra_state(binary64):
    class Option(Enum):
        DEFAULT = []
        NESTED = ("key", {"a": bytearray()})
        OBJECT = _Config([])
        SAFE = ("l2", 1.)
        READ_ONLY = ("array", np.ones(2))

    class Mode(IntEnum):
        FAST = 1
        OTHER = 2

    Mode.OTHER._cache = set()
    Option.READ_ONLY.value[1].flags.writeable = False
    for option in (Option.DEFAULT, Option.NESTED, Option.OBJECT, Option.READ_ONLY, Mode.OTHER):
        with pytest.raises(ValueError, match="mutable.*Enum"):
            cv.cv_trace(_Configured(_Config([]), option=option), SIGNS[:, None], SIGNS, K=2)
    for option in (Option.SAFE, Mode.FAST):
        result = cv.cv_trace(_Configured(_Config([]), option=option), SIGNS[:, None], SIGNS, K=2)
        assert result.n_fits == 6


def test_bound_method_must_not_share_owner(binary64):
    class Provider:
        def method(self):
            return 0.

    for method in (Provider().method, [].append):
        with pytest.raises(ValueError, match="mutable"):
            cv.cv_trace(_Configured(_Config([]), option=method), SIGNS[:, None], SIGNS, K=2)


class _SlottedEstimator:
    __slots__ = ("config", "cache")

    def __init__(self, config, cache=None):
        self.config, self.cache = config, cache

    def get_params(self, deep=False):
        return {"config": self.config}

    def __sklearn_clone__(self):
        return type(self)(self.config if self.cache is None else self.cache)

    def fit(self, X, y):
        return self

    def predict(self, X):
        return np.zeros(len(X))


def test_slotted_estimators_and_immutable_parameters(binary64):
    immutable = (Decimal(".25"), Fraction(1, 4), re.compile("a"), list.append,
                 int.__add__, int.real, _SlottedEstimator.config)
    result = cv.cv_trace(_SlottedEstimator(immutable), SIGNS[:, None], SIGNS, K=2, method="refit")
    assert result.n_fits == 6
    with pytest.raises(ValueError, match="previous fit"):
        cv.cv_trace(_SlottedEstimator([], []), SIGNS[:, None], SIGNS, K=2)


def test_false_callable_is_a_custom_loss(binary64):
    class Loss:
        calls = 0

        def __bool__(self):
            return False

        def __call__(self, prediction, y):
            self.calls += 1
            return np.full(len(y), 7.)

    learner, loss = RandomForestRegressor(n_estimators=2, random_state=0), Loss()
    assert isinstance(cv.as_model(learner, None), cv.BaggedEnsemble)
    assert isinstance(cv.as_model(learner, loss), cv.BlackBox)
    result = cv.cv_trace(learner, SIGNS[:, None], SIGNS, K=2, loss=loss)
    assert loss.calls == result.n_fits == 6
    assert result.info["loss"] is None and result.n_extra_fits == 4
    np.testing.assert_array_equal(result.losses, 7.)
    for invalid in (False, 0, ""):
        with pytest.raises(ValueError, match="loss"):
            cv.cv_trace(learner, SIGNS[:, None], SIGNS, K=2, loss=invalid)


def test_multivariate_squared_errors_are_not_brier_scores(binary64):
    labels = np.tile([0, 1, 2], 4)
    X = np.arange(12.)[:, None]
    assert cv.Ridge().loss_scale(np.eye(3)) == "squared"
    assert cv.Ridge().loss_scale(np.eye(3)[:, :1]) == "brier"
    a = cv.cv_trace(cv.Ridge(), X, np.eye(3)[labels], K=2)
    b = cv.cv_trace(RandomForestClassifier(n_estimators=64, random_state=0), X, labels, K=2)
    assert (a.info["loss"], b.info["loss"]) == ("squared", "brier")
    with pytest.raises(ValueError, match="different losses"):
        cv.select_winner([a, b])


def test_scalar_and_boolean_contracts(binary64):
    losses = np.array([[0., 1.], [1., 2.], [3., 4.]])
    small = np.float16(2.**-24)
    interval = cv.baselines.nadeau_bengio_t
    assert interval(losses, inflation=small) == interval(losses, inflation=float(small))
    assert interval(losses, inflation=small).half_width > 0
    for invalid in (True, np.bool_(False), np.inf, np.nan, -1., 0.):
        with pytest.raises(ValueError, match="inflation"):
            interval(losses, inflation=invalid)
    for factory in (cv.ElasticNet, cv.Lasso):
        model = factory(leverage=np.bool_(True), refit_leverage=np.float16(.2),
                        deletion_policy="hybrid_leverage")
        assert model.leverage is True and type(model.refit_leverage) is float
        assert model.fit(SIGNS[:, None], SIGNS).exact.dtype == bool
        for invalid in (1, 2, 0, "yes", None):
            with pytest.raises(ValueError, match="leverage"):
                factory(leverage=invalid)
        with pytest.raises(ValueError, match="refit_leverage"):
            factory(deletion_policy="hybrid_leverage", refit_leverage=False)


@pytest.mark.parametrize("mode", ["pairs", "pooled"])
def test_distinct_source_refit_counts(binary64, mode):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, PairedProbe, compare, sgd

    x = torch.tensor(SIGNS, dtype=torch.float64)
    opt = sgd(.5)

    class Smooth:
        def __bool__(self):
            return False

        def __call__(self, *args):
            return opt.update(*args)

    smooth = Smooth()
    probe = CVProbe(x.new_tensor(1.), lambda p, x, y: -p * x, lambda p, x, y: p * x,
                    opt._replace(smooth_update=smooth), x, torch.zeros_like(x), steps=1, K=2)
    assert probe._smooth is smooth
    for units, learner in enumerate((probe, PairedProbe(probe, probe)), 1):
        record = learner.record(0, h=1, rounds=1, check=2, mode=mode)
        assert compare(record).n_extra_fits == 4 * units
        record["learner"]["refits"] = 3 * units
        with pytest.raises(ValueError, match="fit counts"):
            compare(record)


def test_cli_filters_reject_unknown_and_empty_selections(binary64, tmp_path):
    from benchmarks import reproduce_paired_power, reproduce_tables

    for command in (reproduce_tables.main, reproduce_paired_power.main):
        for args in (["--datasets", "magic", "typo"], ["--models", "ridge", "typo"]):
            with pytest.raises(SystemExit) as exc:
                command(["--out", str(tmp_path), *args])
            assert exc.value.code == 2
    for command, args in (
        (reproduce_tables.main, ["--preset", "smoke", "--datasets", "magic", "--models", "ridge"]),
        (reproduce_tables.main, ["--max-n", "1"]),
        (reproduce_paired_power.main, ["--scenario", "null", "--datasets", "magic"]),
        (reproduce_paired_power.main, ["--scenario", "real", "--models", "mirrored_ridge"]),
    ):
        with pytest.raises(SystemExit) as exc:
            command(["--out", str(tmp_path), *args])
        assert exc.value.code == 2
    assert not list(tmp_path.iterdir())


def test_truncated_influence_list_can_contain_one_source(binary64, monkeypatch):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, compare, sgd

    x = torch.tensor(SIGNS, dtype=torch.float64)
    probe = CVProbe(x.new_tensor(1.), lambda p, x, y: -p * x, lambda p, x, y: p * x,
                    sgd(.5), x, torch.zeros_like(x), steps=1, K=2)
    # Force the same source to dominate all 64 retained entries.
    monkeypatch.setattr(probe, "_draw_sources", lambda fold, h: probe.rows[fold, :h])
    original = probe._remember

    def remember(effect, fold, rows, removed):
        original(torch.arange(len(x), dtype=x.dtype), fold, rows, removed)

    monkeypatch.setattr(probe, "_remember", remember)
    record = probe.record(0, h=1, rounds=64, check=2)
    assert compare(record).n_extra_fits == 3
