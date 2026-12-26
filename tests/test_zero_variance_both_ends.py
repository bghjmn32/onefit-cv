"""Zero within-fold variance: no row has a loss, or every row has the largest one.

A classifier that is right on every row and one that is wrong on every row both give ``D = 0``.
The interval is ``[lo, lo + (hi - lo) u]`` in the first case, ``[hi - (hi - lo) u, hi]`` in the
second, with ``u = log(4 / error) / b``.
"""

import warnings

import numpy as np
import pytest

import cvtrace as cv


def share(K, b, level=0.95):
    """``u``: the part of the range that the certificate keeps at either end."""
    return np.log(4 / cv.ZeroBridge((0, 1), level).error(K * b)) / b


def always(value):
    """A learner that predicts ``value`` whatever the training rows are."""
    return lambda X, y: lambda Z: np.full(len(Z), value)


# ------------------------------------------------------------------------------- the certificate
@pytest.mark.parametrize("bounds", [(0, 1), (2, 5), (-3, -1), (0, 1e-6), (-1e6, 1e6)])
@pytest.mark.parametrize("K, b", [(2, 8), (5, 8), (5, 40), (10, 20)])
def test_the_two_ends_of_the_range_have_mirrored_certificates(bounds, K, b):
    lo, hi = bounds
    bridge, kept = cv.ZeroBridge(bounds), (hi - lo) * share(K, b)
    none = bridge.interval(np.full(K * b, float(lo)), 0.0, K, b)
    all_rows = bridge.interval(np.full(K * b, float(hi)), 0.0, K, b)
    assert none == pytest.approx((lo, lo + kept), rel=1e-12)
    assert all_rows == pytest.approx((hi - kept, hi), rel=1e-12)
    assert none[0] == lo and all_rows[1] == hi
    assert bridge.interval(float(hi), 0.0, K, b) == all_rows  # from the mean instead of the losses


def test_tiny_folds_keep_no_more_than_the_closed_form():
    for level in (0.8, 0.95, 0.999):
        for K in (2, 5, 20):
            for b in range(2, 40):
                low, high = cv.ZeroBridge((0, 1), level).interval(0.0, 0.0, K, b)
                u = share(K, b, level)
                assert low == 0 and high <= u * (1 + 1e-12) and high < 1
                assert u > 0.8 or high == pytest.approx(u, rel=1e-12)


@pytest.mark.parametrize("bounds", [(0.0, 1.0), (-2.0, 3.0)])
def test_reflected_losses_have_the_reflected_interval_and_the_same_p_value(bounds):
    lo, hi = bounds
    bridge, rng = cv.ZeroBridge(bounds), np.random.default_rng(0)
    for rate in (0.0, 0.02, 0.1, 0.5, 1.0):
        for binary in (True, False):
            K, b = int(rng.integers(2, 11)), int(rng.integers(2, 60))
            size = 1.0 if binary else rng.random((K, b))
            e = lo + (hi - lo) * (rng.random((K, b)) < rate) * size
            D, null = e.var(axis=1, ddof=1).mean(), rng.uniform(lo, hi)
            low, high = bridge.interval(e.ravel(), D, K, b)
            mirrored = (lo + hi - e).ravel()
            expected = (lo + hi - high, lo + hi - low)
            assert bridge.interval(mirrored, D, K, b) == pytest.approx(expected, abs=1e-12)
            assert bridge.p_value(lo + hi - null, mirrored, D, K, b) == pytest.approx(
                bridge.p_value(null, e.ravel(), D, K, b), rel=1e-6)


@pytest.mark.parametrize("K, b", [(5, 20), (5, 40), (10, 30)])
def test_the_certificate_counts_the_rows_of_one_fold(K, b):
    """The folds are dependent: with the same ``b`` cases in each, ``K b`` rows say what ``b`` say.

    A model with risk ``p`` is then wrong on all rows with probability ``p ** b``.
    """
    bridge = cv.ZeroBridge((0, 1))
    lower, stated = bridge.interval(np.ones(K * b), 0.0, K, b)[0], bridge.error(K * b)
    assert 0 < lower**b <= stated  # largest probability of a miss, at a risk just below the limit
    binomial = stated ** (1 / (K * b))  # exact limit for K b independent rows
    assert binomial > lower and binomial**b > 20 * stated


# ------------------------------------------------------------------------------- cross-validation
def test_cross_validation_treats_all_right_and_all_wrong_alike():
    X, y, u = np.random.default_rng(0).normal(size=(200, 3)), np.ones(200), share(5, 40)
    for loss in ("zero_one", lambda p, y: p != y):
        right, wrong = (cv.cv_trace(always(v), X, y, loss=loss, m=1) for v in (1.0, -1.0))
        assert (right.D, right.estimate, wrong.D, wrong.estimate) == (0, 0, 0, 1)
        assert right.loss_bounds == wrong.loss_bounds == (0.0, 1.0)
        for r, expected in ((right, (0, u)), (wrong, (1 - u, 1))):
            report = r.interval_report()
            assert (report.branch, report.guarantee) == ("zero_bridge", "finite_sample")
            assert report.interval == pytest.approx(expected, rel=1e-12)


def test_any_known_range_works_at_its_upper_end():
    X, y = np.random.default_rng(0).normal(size=(100, 3)), np.zeros(100)
    r = cv.cv_trace(always(5.0), X, y, loss="absolute", m=1)
    assert r.interval_report().branch == "undetermined"  # an absolute error has no known maximum
    kept = 3 * share(5, 20)
    assert r.interval(loss_bounds=(2, 5)) == pytest.approx((5 - kept, 5), rel=1e-12)


def test_a_constant_continuous_loss_is_not_taken_for_a_binary_one():
    """The squared error of the prediction 0 is 1 for labels -1 and 1.  Its range is not [0, 1]."""
    rng = np.random.default_rng(0)
    X, y = rng.normal(size=(100, 3)), rng.choice([-1.0, 1.0], 100)
    for loss in ("squared", lambda p, y: (p - y) ** 2):
        r = cv.cv_trace(always(0.0), X, y, loss=loss, m=1)
        assert np.all(r.losses == 1) and r.loss_bounds is None
        assert r.interval_report().branch == "undetermined"
        assert r.interval() == (-np.inf, np.inf)


def test_the_range_of_boolean_losses_is_kept_with_inference_defaults():
    X, y = np.random.default_rng(0).normal(size=(100, 3)), np.ones(100)

    def wrong(p, y):
        return p != y

    r = cv.cv_trace(always(-1.0), X, y, loss=wrong, m=1, finite_holdout=50)
    assert r.loss_bounds == (0.0, 1.0)
    low, high = r.interval()
    assert high == 1 and low < 1 - share(5, 20)  # the mean over 50 further cases is noisier
    wider = cv.cv_trace(always(-1.0), X, y, loss=wrong, m=1, loss_bounds=(0, 2))
    assert wider.loss_bounds == (0, 2)  # an explicit range wins


# ------------------------------------------------------------------------------------- echo_bar
FOLD = np.random.default_rng(3).permutation(np.arange(200) % 5)


@pytest.mark.parametrize("kind, known", [(bool, {}), (float, {"loss_bounds": (0, 1)})])
def test_two_extra_fits_treat_all_right_and_all_wrong_alike(kind, known):
    u, bars = share(5, 40), []
    for value in (0, 1):
        losses = np.full(200, value, dtype=kind)  # booleans declare the range by themselves
        with warnings.catch_warnings():
            warnings.simplefilter("error")
            bars.append(cv.echo_bar(lambda w, e=losses: e, FOLD, **known))
    right, wrong = bars
    assert (right["low"], right["high"]) == pytest.approx((0, u), rel=1e-12)
    assert (wrong["low"], wrong["high"]) == pytest.approx((1 - u, 1), rel=1e-12)
    for bar in bars:
        assert bar["branch"] == "zero_bridge" and bar["conventional_half"] == 0
        assert bar["half"] == pytest.approx(u / 2, rel=1e-12)


def test_two_extra_fits_without_a_known_range_say_that_the_width_means_nothing():
    for value in (0.0, 1.0):
        with pytest.warns(RuntimeWarning, match="loss_bounds"):
            bar = cv.echo_bar(lambda w, v=value: np.full(200, v), FOLD)
        assert (bar["low"], bar["high"], bar["branch"]) == (value, value, "undetermined")


def test_folds_that_are_constant_but_differ_need_no_equal_losses():
    losses = np.array([0.0, 0, 1, 0, 0])[FOLD]
    bar = cv.echo_bar(lambda w: losses, FOLD, loss_bounds=(0, 1))
    assert bar["branch"] == "zero_bridge" and bar["estimate"] == pytest.approx(0.2)
    assert 0 < bar["low"] < 0.2 < bar["high"] < 1


def test_a_known_range_changes_nothing_when_losses_are_common():
    rng = np.random.default_rng(1)
    X, y = rng.normal(size=(200, 5)), (rng.random(200) < 0.5) * 1.0

    def fit(w):
        keep = w > 0
        coef = np.linalg.lstsq(X[keep], y[keep], rcond=None)[0]
        return np.clip(y - X @ coef, -1, 1) ** 2

    plain = cv.echo_bar(fit, FOLD)
    assert plain["branch"] == "studentized"
    assert cv.echo_bar(fit, FOLD, loss_bounds=(0, 1)) == plain


def test_a_few_errors_get_the_interval_of_the_core_library():
    losses = np.zeros(200)
    losses[[3, 77]] = 1
    bar = cv.echo_bar(lambda w: losses, FOLD, loss_bounds=(0, 1), level=0.9)
    folds = np.array([np.flatnonzero(FOLD == k) for k in range(5)])
    D = losses[folds].var(axis=1, ddof=1).mean()
    expected = cv.ZeroBridge((0, 1), 0.9).interval(losses[folds].ravel(), D, 5, 40)
    assert (bar["low"], bar["high"]) == expected and bar["branch"] == "zero_bridge"


def test_bad_ranges_are_refused():
    calls = []

    def fit(w):
        calls.append(1)
        return np.linspace(0, 2, 200)

    for bounds in ((1, 0), (0, np.inf), (0, 0)):
        with pytest.raises(ValueError, match="loss_bounds"):
            cv.echo_bar(fit, FOLD, loss_bounds=bounds)
    assert not calls  # before anything is trained
    with pytest.raises(ValueError, match="outside"):
        cv.echo_bar(fit, FOLD, loss_bounds=(0, 1))


# -------------------------------------------------------------------------------------- CVProbe
def probe_result(sign, score=None):
    torch = pytest.importorskip("torch")
    from cvtrace.cvprobe import CVProbe, sgd, zero_one

    torch.manual_seed(0)
    X, y = torch.randn(200, 4), torch.ones(200)
    cross_entropy = torch.nn.functional.binary_cross_entropy_with_logits

    def loss(p, x, y):
        return cross_entropy(x @ p["w"], y, reduction="none")

    # every margin has the same sign, so all rows are right or all rows are wrong
    margins = zero_one(lambda p, x, y: sign * (5 + 0.01 * (x @ p["w"])))
    start = {"w": torch.zeros(4)}
    return CVProbe(start, loss, score or margins, sgd(0.1), X, y, steps=3).run(check=0)


@pytest.mark.filterwarnings("ignore::FutureWarning")
def test_the_probe_of_a_network_uses_the_certificate_at_both_ends():
    u = share(5, 40)
    for sign, end, expected in ((1, 0, (0, u)), (-1, 1, (1 - u, 1))):
        r = probe_result(sign)
        assert (r.estimate, r.D) == (end, 0)
        assert r.interval() == (end, end) and any("loss_bounds" in w for w in r.warnings)
        assert r.interval(loss_bounds=(0, 1)) == pytest.approx(expected, rel=1e-12)
        wider = r.interval(0.99, loss_bounds=(0, 1))
        assert wider[1] - wider[0] > u


@pytest.mark.filterwarnings("ignore::FutureWarning")
def test_a_known_range_leaves_an_ordinary_probe_interval_alone():
    r = probe_result(1, lambda p, x, y: (x @ p["w"] - x[:, 0]).sigmoid())
    assert r.D > 0.01
    assert r.interval(loss_bounds=(0, 1)) == r.interval()
    assert r.interval(log=True, loss_bounds=(0, 1)) == r.interval(log=True)
