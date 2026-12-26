"""Regression cases for deletion ties, fit accounting and variance aggregation."""

from dataclasses import replace
from fractions import Fraction

import numpy as np
import pytest
from sklearn.base import BaseEstimator, ClassifierMixin
from sklearn.ensemble import RandomForestRegressor

import cvtrace as cv
from benchmarks import datasets, reproduce_paired_power, reproduce_tables
from cvtrace import baselines
from cvtrace.models import FoldFit, Model, one_step_trace, subsample_trace
from cvtrace.models.base import class_loss

HAS_EXTENDED_LONGDOUBLE = np.finfo(np.longdouble).maxexp > np.finfo(float).maxexp
SCALE = 8e153
SIGNS = np.array([-1., 1., -1., 1.])


@pytest.mark.parametrize("survivor", [0., 1e-12, 1e-12 / .03, 1e-18])
def test_deleted_zero_and_tiny_positive_margins(survivor):
    X = np.array([[.3], [0.], [.2], [survivor]])
    y = np.ones(4)
    net = cv.OneStepNet(width=1, tau=.4, loss="zero_one", init=(np.zeros((1, 1)), np.ones(1)))
    analytic = cv.cv_trace(net, X, y, K=2, keep_fits=True)
    refit = cv.cv_trace(net, X, y, K=2, method="refit")
    assert analytic.zero_retrain and refit.n_extra_fits == 4
    for name in ("losses", "column_sums", "q", "C", "D"):
        np.testing.assert_array_equal(getattr(analytic, name), getattr(refit, name))
    assert analytic.variance() == refit.variance()
    if not survivor:
        assert analytic.C == .5 and analytic.variance() == 1.
    held = X[:2]
    score = analytic.fits[0].deleted_predictions(held, np.array([0]))[0, 0]
    assert (score > 0) == bool(survivor)
    assert score == pytest.approx(np.tanh(.3 * (.1 * survivor)), abs=1e-17)


@pytest.mark.parametrize("dtype", [np.uint8, np.int8, np.uint16, np.int64, np.uint64, int])
def test_narrow_counts_against_actual_calls(dtype):
    count = 64 if dtype is np.int8 else 128
    m = dtype(count)
    n = 2 * count
    calls = []

    def learn(X, y):
        calls.append(len(y))
        return lambda Z: np.zeros(len(Z))

    result = subsample_trace(cv.BlackBox(learn), np.zeros((n, 1)), np.zeros(n),
                             cv.fold_indices(n, dtype(2)), m=m)
    assert result.n_base_fits == 2 and result.n_extra_fits == n
    assert type(result.n_fits) is int and result.n_fits == len(calls) == n + 2
    assert not result.zero_retrain

    def evaluate(train, test):
        calls.append(len(train))
        return test

    evaluate.fit_units = dtype(2)
    for method, options, fits in (
        (baselines.fava_brs, dict(repeats=m), 2 + 2 * count),
        (baselines.corrected_resampled_t, dict(K=dtype(4), repeats=m), 4 * count),
        (baselines.bates_nested_cv, dict(K=dtype(4), repeats=m), 10 * count),
        (baselines.austern_zhou_half_sample, dict(K=dtype(4)), 24),
    ):
        calls.clear()
        interval = method(evaluate, dtype(8), **options)
        assert type(interval.n_fits) is int
        assert interval.n_fits == 2 * len(calls) == 2 * fits


def test_manual_narrow_counts():
    result = cv.CVTraceResult(SIGNS, 2, 2., 0., np.zeros(4), n_base_fits=np.uint8(200),
                              n_extra_fits=np.uint8(200))
    assert type(result.n_base_fits) is type(result.n_extra_fits) is int
    assert result.n_fits == 400
    assert type(baselines.BaselineInterval(0., 0., np.int8(1), "example").n_fits) is int


class _LinearFit(FoldFit):
    def __init__(self, train):
        self.train = train[:, 0]

    def losses(self, X, y):
        return SCALE * X[:, 0] * (1 + self.train.sum() / 2)

    def delta(self, X, y, cols):
        return (SCALE / 2) * np.outer(X[:, 0], self.train[cols])


class _Linear(Model):
    def fit(self, X, y, nominal_size=None):
        return _LinearFit(X)


@pytest.fixture(params=[False, True], ids=["host", "binary64"])
def binary64(request, monkeypatch):
    # Exercise the actual reduction paths with binary64 intermediates even on x86.
    if request.param:
        monkeypatch.setattr(np, "longdouble", np.float64)
    return request.param


def test_transition_core(binary64):
    X = SIGNS[:, None]
    outer = np.outer(SIGNS, SIGNS)
    ref = cv.CVTraceResult.from_table(SIGNS, outer / 2, 2)
    with np.errstate(over="raise", invalid="raise"):
        table = cv.CVTraceResult.from_table(SCALE * SIGNS, (SCALE / 2) * outer, 2)
        for r in (table, cv.cv_trace(_Linear(), X, SIGNS, K=2),
                  cv.cv_trace(_Linear(), X, SIGNS, K=2, method="refit")):
            assert r.D == pytest.approx(1.28e308) and r.C == pytest.approx(r.D)
            if HAS_EXTENDED_LONGDOUBLE and not binary64:
                for v in (r.raw_variance, r.variance(), cv.clip_variance(r.D, r.C, 2, 2)):
                    assert isinstance(v, np.longdouble) and v / SCALE / SCALE == pytest.approx(4)
                assert r.holdout_variance(2) / SCALE / SCALE == pytest.approx(8.)
                assert r.evaluation_variance(2) / SCALE / SCALE == pytest.approx(4.)
                shifted = replace(r, column_sums=r.losses)
                assert shifted.expected_risk_variance() / SCALE / SCALE == pytest.approx(8.)
            assert r.df() == pytest.approx(ref.df())
            assert cv.satterthwaite_df(r.losses, r.q, 2) == pytest.approx(ref.df())
            for clip in (False, True, "proved"):
                assert r.standard_error(clip) / SCALE == pytest.approx(1.)
            for df in ("normal", "satterthwaite", 5):
                np.testing.assert_allclose(np.array(r.interval(df=df)) / SCALE, ref.interval(df=df))
            for options, factor in ((dict(finite_holdout=2), 2.),
                                    (dict(holdout_losses=r.losses), 4 / 3)):
                assert r.standard_error(**options) / SCALE == pytest.approx(np.sqrt(factor))
                np.testing.assert_allclose(np.array(r.interval(**options)) / SCALE,
                                           np.array(ref.interval()) * np.sqrt(factor))
        worst = baselines.table_only_worst_case_mu(table.losses.reshape(2, 2))
        assert worst.half_width / SCALE == pytest.approx(worst.quantile)
        for baseline in (baselines.naive_point_z, baselines.bayle_all_pairs,
                         baselines.nadeau_bengio_t, baselines.bayle_within):
            values = np.array([[-1., 1.], [-1., -1.]])
            assert baseline(values * SCALE).half_width / SCALE == pytest.approx(
                baseline(values).half_width)


def _probe(scale=1.):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, sgd

    x = torch.tensor(SIGNS, dtype=torch.float64)
    return CVProbe(x.new_tensor(1.), lambda p, x, y: -p * x, lambda p, x, y: scale * p * x,
                   sgd(1.), x, torch.zeros_like(x), steps=1, K=np.int8(2))


def test_transition_probe(binary64):
    probe = _probe(SCALE)
    from cvtrace.cvprobe import compare

    options = dict(h=np.uint8(1), rounds=np.int8(2), check=np.uint16(0))
    with np.errstate(over="raise", invalid="raise"):
        for r in (probe.run(**options), compare(probe.record(0, **options))):
            assert r.C_raw / r.D == pytest.approx(1.)
            assert np.isfinite(r.se) and r.se / SCALE == pytest.approx(1.)
            assert r.se_upper / SCALE == pytest.approx(1.)
            unit = _probe().run(**options)
            np.testing.assert_allclose(np.array(r.interval()) / SCALE, unit.interval())
            manual = replace(r, n_base_fits=np.uint8(200), n_extra_fits=np.uint8(200))
            assert manual.n_fits == 400 and not manual.zero_retrain and r.zero_retrain


class ReverseClassifier(ClassifierMixin, BaseEstimator):
    def __init__(self, labels=(1, 0)):
        self.labels = labels

    def fit(self, X, y):
        self.classes_ = np.array(self.labels)
        return self

    def predict(self, X):
        return np.sort(self.classes_)[X[:, 0].astype(int)]

    def predict_proba(self, X):
        return (self.predict(X)[:, None] == self.classes_).astype(float)


@pytest.mark.parametrize("labels", [(1, 0), ("yes", "no"), (2, 0, 1), (True, False)])
@pytest.mark.parametrize("kind", ["squared", "brier", "absolute", "log_loss"])
def test_unsorted_probability_columns(labels, kind):
    ordered = tuple(sorted(labels))
    y = np.tile(ordered, 2)
    X = np.tile(np.arange(len(labels), dtype=float), 2)[:, None]
    for order in (labels, ordered):
        r = cv.cv_trace(ReverseClassifier(order), X, y, K=2, method="refit", loss=kind)
        np.testing.assert_array_equal(r.losses, np.zeros(len(y)))
        np.testing.assert_array_equal(r.q, 0.)


def test_log_loss_unseen_and_nontrivial_probabilities():
    p = np.array([[.2, .8], [.1, .9]])
    y = np.array([1, 3])
    np.testing.assert_array_equal(class_loss("log_loss", p, [1, 0], y),
                                  -np.log([.2, np.finfo(float).eps]))
    np.testing.assert_array_equal(class_loss("brier", p, [1, 0], y),
                                  class_loss("brier", p[:, ::-1], [0, 1], y))


class _Clone(BaseEstimator):
    def __init__(self, a, b, mode):
        self.a, self.b, self.mode = a, b, mode

    def __sklearn_clone__(self):
        if self.mode == "swap":
            return _Clone(self.b, self.a, self.mode)
        if self.mode == "views":
            return _Clone(self.b[::-1], self.a[:], self.mode)
        if self.mode == "set":
            return _Clone(set(self.a), [], self.mode)
        if self.mode == "merge":
            shared = []
            return _Clone(shared, shared, self.mode)
        if not hasattr(self, "_cached"):
            self._cached = _Clone([], [], self.mode)
        return self._cached

    def fit(self, X, y):
        return self

    def predict(self, X):
        return np.zeros(len(X))


@pytest.mark.parametrize("mode", ["swap", "views", "set", "merge", "cached"])
def test_unsafe_clone(mode):
    a, b = [], []
    if mode == "views":
        a, b = np.ones(2), np.ones(2)
    if mode == "set":
        a = {BaseEstimator()}
    with pytest.raises(ValueError, match="clone"):
        cv.cv_trace(_Clone(a, b, mode), SIGNS[:, None], SIGNS, K=2, method="refit")


def test_unknown_scale_and_native_squared_metadata():
    assert _Linear().loss_scale(SIGNS) is None
    r = cv.cv_trace(_Linear(), SIGNS[:, None], SIGNS, 2)
    assert r.info["loss"] is None
    with pytest.raises(ValueError, match="unknown loss scale"):
        cv.select_winner([r, r])
    with pytest.raises(ValueError, match="unknown loss scale"):
        cv.paired_cv_test(_Linear(), cv.Ridge(), SIGNS[:, None], SIGNS, 2)
    for model in (cv.Ridge(), cv.KernelRidge(lambda X, Y: X @ Y.T), cv.ElasticNet(), cv.Lasso(),
                  cv.NearestNeighbors(), cv.BaggedEnsemble(RandomForestRegressor()),
                  cv.OneStepNet(task="regression"), cv.TrajectoryNet(task="regression")):
        assert model.loss_scale(SIGNS) == "squared"
        assert model.loss_scale(SIGNS > 0) == "brier"


def test_invalid_record_at_source_and_nested_pair():
    a, b = _probe(), _probe()
    from cvtrace.cvprobe import PairedProbe

    pair = PairedProbe(a, b)
    for args in ((pair, b), (a, pair)):
        with pytest.raises(TypeError, match="nested"):
            PairedProbe(*args)
    with pytest.raises(ValueError, match="finite"):
        _probe(np.nan).record(0, check=0)


@pytest.mark.parametrize("rational", [True, False])
def test_moment_validation(rational):
    a = np.full((4, 1), Fraction(1, 3) if rational else 1.)
    folds = cv.fold_indices(4, 2)
    tau = Fraction(2, 3) if rational else 1.
    valid = one_step_trace(a, a, tau, 1, folds)
    if rational:
        # Two cross-fold partners per row, nominal training size two.
        expected = 2 * Fraction(1, 3)**4 * tau**2 / 2**2
        assert valid == expected and isinstance(valid, Fraction)
    for args in ((a, a, np.nan, 1, folds), (a, a, np.inf, 1, folds),
                 (a, a, tau, 0, folds), (a, a, tau, 1.5, folds),
                 (a, a, tau, 1, np.zeros_like(folds)), (a, a, tau, 1, folds[:, :1]),
                 (a.ravel(), a, tau, 1, folds), (a, a[:3], tau, 1, folds),
                 (a, np.ones((4, 2)), tau, 1, folds), (a, np.ones((4, 3, 1)), tau, 1, folds)):
        with pytest.raises(ValueError):
            one_step_trace(*args)


def test_free_row_norm_floor_and_passthrough():
    fit = cv.Standardized(cv.Ridge(), row_norm=True, passthrough=[1]).fit(
        np.array([[-1., 1.], [1., 1.]]), np.zeros(2))
    Z = fit.transform(np.array([[0., 1.], [1e-10, 1.], [1., 1.]]))
    np.testing.assert_allclose(Z, [[0., 1.], [.01, 1.], [1., 1.]])
    assert np.linalg.norm(Z[-1]) == pytest.approx(np.sqrt(2))


@pytest.mark.parametrize("module", [reproduce_tables, reproduce_paired_power])
@pytest.mark.parametrize("flag,value", [("--replicates", "0"), ("--max-pool", "1"),
                                        ("--jobs", "0"), ("--seed", "-1")])
def test_invalid_benchmark_options(module, flag, value, capsys):
    with pytest.raises(SystemExit) as exc:
        module.main([flag, value])
    assert exc.value.code == 2 and flag in capsys.readouterr().err


def test_invalid_table_size():
    with pytest.raises(SystemExit) as exc:
        reproduce_tables.main(["--max-n", "0"])
    assert exc.value.code == 2


def test_partial_openml_cache(tmp_path, monkeypatch):
    def offline(home):
        raise OSError("offline")

    monkeypatch.setenv("DATA_DIR", str(tmp_path))
    (tmp_path / "openml").mkdir()
    monkeypatch.setitem(datasets.REGISTRY, "adult", replace(datasets.REGISTRY["adult"],
                                                           build=offline))
    with pytest.raises(FileNotFoundError, match="incomplete"):
        datasets.build("adult")
