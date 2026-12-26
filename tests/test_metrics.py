"""Scores of a whole fold: values, pseudo-losses, and the interval of ``metric_bar``."""

import numpy as np
import pytest
from scipy.stats import norm, pearsonr
from sklearn import metrics as sk
from sklearn.base import clone
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.model_selection import PredefinedSplit, cross_val_score
from sklearn.naive_bayes import GaussianNB

from cvtrace.echo_metric import metric_bar
from cvtrace.metrics import (
    METRICS,
    ROCAUC,
    FBeta,
    effective_rows,
    get_metric,
    log_odds,
    macro_f1,
    macro_recall,
)

BINARY = {
    "accuracy": lambda y, s: sk.accuracy_score(y, s > 0.5),
    "balanced_accuracy": lambda y, s: sk.balanced_accuracy_score(y, s > 0.5),
    "f1": lambda y, s: sk.f1_score(y, s > 0.5, zero_division=0),
    "precision": lambda y, s: sk.precision_score(y, s > 0.5, zero_division=0),
    "recall": lambda y, s: sk.recall_score(y, s > 0.5, zero_division=0),
    "specificity": lambda y, s: sk.recall_score(1 - y, s <= 0.5, zero_division=0),
    "matthews_corrcoef": lambda y, s: sk.matthews_corrcoef(y, s > 0.5),
    "roc_auc": sk.roc_auc_score,
    "average_precision": sk.average_precision_score,
    "neg_log_loss": lambda y, s: -sk.log_loss(y, s),
    "neg_brier_score": lambda y, s: -sk.brier_score_loss(y, s),
}
REGRESSION = {
    "r2": sk.r2_score,
    "neg_mean_squared_error": lambda y, s: -sk.mean_squared_error(y, s),
    "neg_root_mean_squared_error": lambda y, s: -np.sqrt(sk.mean_squared_error(y, s)),
    "neg_mean_absolute_error": lambda y, s: -sk.mean_absolute_error(y, s),
    "pearson": lambda y, s: pearsonr(y, s)[0],
}


def binary_data(seed, n=80, ties=False):
    rng = np.random.default_rng(seed)
    y = np.r_[0, 1, (rng.random(n - 2) < rng.uniform(0.2, 0.6)).astype(int)]
    s = norm.cdf(rng.normal(size=n) + y - 0.5)
    return y, np.round(s, 1) * 0.98 + 0.01 if ties else s


def regression_data(seed, n=80):
    rng = np.random.default_rng(seed)
    y = rng.normal(size=n)
    return y, 0.6 * y + rng.normal(size=n)


def test_every_metric_is_compared():
    assert set(METRICS) == set(BINARY) | set(REGRESSION)


@pytest.mark.parametrize("name", sorted(METRICS))
def test_values_equal_scikit_learn(name):
    for seed in range(60):
        if name in BINARY:
            for ties in (False, True):
                y, s = binary_data(seed, n=20 + seed, ties=ties)
                assert METRICS[name].value(y, s) == pytest.approx(BINARY[name](y, s), abs=1e-12)
        else:
            y, s = regression_data(seed, n=20 + seed)
            assert METRICS[name].value(y, s) == pytest.approx(REGRESSION[name](y, s), abs=1e-10)


@pytest.mark.parametrize("name", sorted(METRICS))
@pytest.mark.parametrize("ties", [False, True])
def test_pseudo_losses_are_the_influence_function(name, ties):
    """Mean zero, and the effect of giving one row a little more weight."""
    y, s = binary_data(5, ties=ties) if name in BINARY else regression_data(5)
    metric, n, copies = METRICS[name], len(y), 60
    e = metric.pseudo_losses(y, s)
    assert abs(e.mean()) < 1e-12
    yy, ss = np.tile(y, copies), np.tile(s, copies)
    base = metric.value(yy, ss)
    slope = [(metric.value(np.r_[yy, y[i]], np.r_[ss, s[i]]) - base) * (n * copies + 1)
             for i in range(n)]
    assert np.abs(np.array(slope) - e).max() < 0.03 * max(1.0, np.abs(e).max())


def test_auc_variance_is_that_of_delong():
    y, s = binary_data(3, n=120)
    pos, neg = s[y == 1], s[y == 0]
    wins = (pos[:, None] > neg) + 0.5 * (pos[:, None] == neg)
    delong = wins.mean(axis=1).var(ddof=1) / len(pos) + wins.mean(axis=0).var(ddof=1) / len(neg)
    auc = ROCAUC()
    assert auc.variance(y, auc.pseudo_losses(y, s)) / len(y) == pytest.approx(delong, rel=1e-12)


@pytest.mark.parametrize("name", sorted(METRICS))
def test_row_loss_moves_one_row_at_a_time(name):
    """Without smoothing the row loss is the pseudo-loss up to a constant, with a little nearly."""
    y, s = binary_data(8) if name in BINARY else regression_data(8)
    metric = METRICS[name]
    shift = metric.row_loss(y, s)(s) - metric.pseudo_losses(y, s)
    assert np.ptp(shift) < 1e-12
    narrow = metric.row_loss(y, s, width=1e-9)(s)
    assert np.abs(narrow - metric.row_loss(y, s)(s)).max() < 0.05 * np.abs(narrow).max()


# --------------------------------------------------------------------------------------------------
# Relabelled and degenerate cases
# --------------------------------------------------------------------------------------------------


def test_metrics_on_the_scale_of_the_log_odds():
    odds = log_odds(np.array([0.0, 1e-3, 0.2, 0.5, 0.7, 1.0]), 100)
    assert np.isfinite(odds).all() and np.all(np.diff(odds) > 0) and odds[3] == 0
    y, score = binary_data(7)
    for name in sorted(BINARY):
        moved = METRICS[name].on_log_odds(80)
        if name in ("average_precision", "neg_log_loss", "neg_brier_score"):
            assert moved is None
        else:
            assert moved.value(y, log_odds(score, 80)) == METRICS[name].value(y, score)
            assert np.allclose(moved.pseudo_losses(y, log_odds(score, 80)),
                               METRICS[name].pseudo_losses(y, score))
    assert FBeta(threshold=2.0).on_log_odds(80) is None


def test_exchanging_the_two_classes():
    y, s = binary_data(11)
    for name in ("accuracy", "balanced_accuracy", "roc_auc", "neg_log_loss", "neg_brier_score"):
        a, b = METRICS[name].pseudo_losses(y, s), METRICS[name].pseudo_losses(1 - y, 1 - s)
        assert np.allclose(a, b, atol=1e-10)
    auc = ROCAUC()  # labels exchanged, scores kept: AUC becomes 1 - AUC
    assert auc.value(1 - y, s) == pytest.approx(1 - auc.value(y, s), abs=1e-12)
    assert np.allclose(auc.pseudo_losses(1 - y, s), -auc.pseudo_losses(y, s), atol=1e-12)


def test_rotating_the_class_labels():
    rng = np.random.default_rng(2)
    C = 4
    y = rng.integers(C, size=200)
    score = rng.normal(size=(200, C)) + 1.2 * np.eye(C)[y]
    predicted = score.argmax(axis=1)
    f1, recall = macro_f1(C), macro_recall(C)
    theirs = sk.f1_score(y, predicted, average="macro"), sk.balanced_accuracy_score(y, predicted)
    assert (f1.value(y, score), recall.value(y, score)) == pytest.approx(theirs, abs=1e-12)
    for metric in (f1, recall):
        rotated = metric.pseudo_losses((y + 1) % C, np.roll(score, 1, axis=1))
        assert np.allclose(rotated, metric.pseudo_losses(y, score), atol=1e-12)
        # every prediction is the next class: the metric is 0 and so are all pseudo-losses
        wrong = np.eye(C)[(y + 1) % C]
        assert metric.value(y, wrong) == 0
        assert np.all(np.abs(metric.pseudo_losses(y, wrong)) < 1e-15)
        assert not metric.check(y, wrong)["ok"]


@pytest.mark.parametrize("name", ["accuracy", "f1", "balanced_accuracy", "roc_auc", "recall"])
@pytest.mark.parametrize("right", [True, False])
def test_all_right_or_all_wrong_gives_no_interval(name, right):
    """With two classes the rotated label is the other class.  Zero width must not be reported."""
    n, K = 60, 3
    y, fold = np.arange(n) // 2 % 2, np.arange(n) % K
    score = np.where((y == 1) == right, 0.9, 0.1)
    assert METRICS[name].value(y, score) == (1.0 if right else 0.0)
    with pytest.warns(RuntimeWarning, match="end of its range"):
        bar = metric_bar(lambda w: score, y, fold, name)
    assert bar["branch"] == "undetermined" and np.isnan(bar["low"])
    assert bar["conventional_half"] == 0


def test_a_fold_without_one_class():
    n, K = 60, 3
    fold = np.repeat(np.arange(K), n // K)
    y = (fold == 0).astype(int)  # sorted labels: every fold holds one class
    score = np.random.default_rng(0).random(n)
    for name in ("roc_auc", "balanced_accuracy", "average_precision"):
        with pytest.raises(ValueError, match="both classes"):
            metric_bar(lambda w: score, y, fold, name)
    assert FBeta().value(y[fold == 1], score[fold == 1]) == 0


def test_multiclass_averages_over_all_declared_classes():
    rng = np.random.default_rng(0)
    y = rng.integers(2, size=60)
    score = rng.normal(size=(60, 3)) + 1.2 * np.eye(3)[y]
    predicted = score.argmax(axis=1)
    labels = [0, 1, 2]
    assert macro_f1(3).value(y, score) == pytest.approx(
        sk.f1_score(y, predicted, labels=labels, average="macro", zero_division=0), abs=1e-12)
    assert macro_recall(3).value(y, score) == pytest.approx(
        sk.recall_score(y, predicted, labels=labels, average="macro", zero_division=0), abs=1e-12)
    assert not macro_f1(3).check(y, score)["ok"]


# --------------------------------------------------------------------------------------------------
# The interval
# --------------------------------------------------------------------------------------------------


def classification(seed, n=200, p=40, K=5, share=0.4, distance=1.5):
    rng = np.random.default_rng(seed)
    y = (rng.random(n) < share).astype(int)
    X = rng.normal(size=(n, p)) + np.outer(y - 0.5, np.full(p, distance / np.sqrt(p)))
    return X, y, np.arange(n) % K


def scores_of(model, X, y):
    return lambda w: clone(model).fit(X[w > 0], y[w > 0]).predict_proba(X)[:, 1]


def logistic(X, y):
    return scores_of(LogisticRegression(max_iter=500), X, y)


@pytest.mark.parametrize("name", ["roc_auc", "f1", "balanced_accuracy", "neg_log_loss"])
def test_estimate_is_the_cross_val_score(name):
    X, y, fold = classification(1)
    scores = cross_val_score(LogisticRegression(max_iter=500), X, y, cv=PredefinedSplit(fold),
                             scoring=name)
    bar = metric_bar(logistic(X, y), y, fold, name, force=True)
    assert np.allclose(bar["fold_values"], scores, atol=1e-12)
    assert bar["estimate"] == pytest.approx(scores.mean(), abs=1e-12)
    assert bar["models"] == 7 and bar["half"] >= bar["conventional_half"] > 0
    assert (bar["low"] + bar["high"]) / 2 == pytest.approx(bar["estimate"])


@pytest.mark.parametrize("seed", [8, 9, 11])
def test_probabilities_and_decision_values_give_the_same_auc_interval(seed):
    X, y, fold = classification(seed)

    def fit(w, output):
        model = LogisticRegression(max_iter=500).fit(X[w > 0], y[w > 0])
        return getattr(model, output)(X).reshape(len(y), -1)[:, -1]

    a, b = (metric_bar(lambda w, f=f: fit(w, f), y, fold, "roc_auc")
            for f in ("predict_proba", "decision_function"))
    assert a["estimate"] == b["estimate"] and a["conventional_half"] == b["conventional_half"]
    # not equal, because log_odds() stays finite at 0 and 1
    assert a["half"] == pytest.approx(b["half"], rel=0.02)


def test_mean_of_a_loss_agrees_with_echo_bar():
    echo_bar = pytest.importorskip("cvtrace").echo_bar
    X, y, fold = classification(2)
    fit = logistic(X, y)

    def losses(w):
        s = fit(w)
        return y * np.log(s) + (1 - y) * np.log1p(-s)

    for rounds in (1, 2):
        a = metric_bar(fit, y, fold, "neg_log_loss", rounds=rounds, seed=4, force=True)
        b = echo_bar(losses, fold, rounds=rounds, seed=4)
        for key in ("estimate", "half", "conventional_half", "ratio", "noise_sd", "df", "models"):
            assert a[key] == pytest.approx(b[key], rel=1e-9)


def test_pair_of_learners():
    X, y, fold = classification(3)
    a, b = logistic(X, y), scores_of(GaussianNB(), X, y)
    ab, ba = (metric_bar(f, y, fold, "roc_auc", fit_b=g) for f, g in ((a, b), (b, a)))
    assert ab["models"] == 14
    assert ab["estimate"] == pytest.approx(-ba["estimate"])
    assert ab["conventional_half"] == pytest.approx(ba["conventional_half"])
    single = metric_bar(a, y, fold, "roc_auc")
    fixed = metric_bar(a, y, fold, "roc_auc", fit_b=X[:, 0])  # a score that was not trained here
    assert fixed["models"] == 7
    assert fixed["conventional_half"] != single["conventional_half"]
    with pytest.warns(RuntimeWarning):
        assert np.isnan(metric_bar(a, y, fold, "roc_auc", fit_b=a)["high"])


def test_pooled_average():
    X, y, fold = classification(4)
    fit = logistic(X, y)
    held = np.empty(len(y))
    for k in range(5):
        held[fold == k] = fit((fold != k).astype(float))[fold == k]
    for name in ("f1", "roc_auc"):
        bar = metric_bar(fit, y, fold, name, average="pooled")
        assert bar["estimate"] == pytest.approx(BINARY[name](y, held), abs=1e-12)


@pytest.mark.parametrize("name, share, words", [
    ("f1", 0.08, "rows carry the variance"),
    ("roc_auc", 0.2, "rows per fold in the smallest class")])
def test_few_positives_are_reported(name, share, words):
    X, y, fold = classification(5, share=share, distance=2.0)
    with pytest.warns(RuntimeWarning, match=words):
        bar = metric_bar(logistic(X, y), y, fold, name)
    assert not bar["check"]["ok"] and bar["branch"] == "too_few_rows"
    assert np.isnan([bar["low"], bar["high"], bar["half"]]).all() and bar["conventional_half"] > 0
    with pytest.warns(RuntimeWarning, match=words):
        forced = metric_bar(logistic(X, y), y, fold, name, force=True)
    assert forced["low"] < forced["estimate"] < forced["high"]


def test_effective_rows():
    assert effective_rows(np.r_[np.ones(50), -np.ones(50)]) == 100
    e = np.r_[np.full(10, 0.99), np.full(990, -0.01)]  # ten errors in a thousand rows
    assert effective_rows(e) == pytest.approx(10, rel=0.05)
    assert effective_rows(np.zeros(5)) == 0


def test_inputs_are_checked():
    X, y, fold = classification(6)
    fit = logistic(X, y)
    for bad in (dict(metric="unknown"), dict(average="mean"), dict(rounds=0), dict(level=1.0),
                dict(limit=0.5), dict(softness=-1.0)):
        with pytest.raises(ValueError):
            metric_bar(fit, y, fold, **bad)
    with pytest.raises(ValueError):
        metric_bar(fit, y, np.r_[fold[:-1], 0])
    with pytest.raises(ValueError):
        metric_bar(lambda w: np.full(len(y), np.nan), y, fold)
    with pytest.raises(ValueError):
        get_metric("f1").value(np.array([0, 2]), np.array([0.1, 0.9]))


def test_coverage_for_the_auc_of_a_discriminant_rule():
    """True AUC in closed form; the usual interval covers clearly less than its level."""
    n, p, K, replicates = 200, 80, 5, 400
    fold, ours, usual = np.arange(n) % K, [], []
    for r in range(replicates):
        rng = np.random.default_rng([11, r])
        y = (rng.random(n) < 0.4).astype(int)
        shift = np.full(p, 2.0 / np.sqrt(p))
        X = rng.normal(size=(n, p)) + np.outer(y - 0.5, shift)
        true = []

        def fit(w, X=X, y=y, shift=shift, true=true):
            x, t = X[w > 0], y[w > 0]
            m1, m0 = x[t == 1].mean(axis=0), x[t == 0].mean(axis=0)
            e = x - np.where((t == 1)[:, None], m1, m0)
            beta = np.linalg.solve(e.T @ e / len(x), m1 - m0)
            true.append(norm.cdf(beta @ shift / np.sqrt(2 * beta @ beta)))
            return X @ beta

        bar = metric_bar(fit, y, fold, "roc_auc", seed=r, limit=2.6875, force=True)
        error = abs(bar["estimate"] - np.mean(true[:K]))
        ours.append(error <= bar["half"])
        usual.append(error <= bar["conventional_half"])
    assert np.mean(usual) < 0.90 < 0.93 < np.mean(ours)


def test_r2_of_least_squares():
    X = np.random.default_rng(0).normal(size=(200, 40))
    y = X[:, 0] + np.random.default_rng(1).normal(size=200)
    fold = np.arange(200) % 5
    bar = metric_bar(lambda w: Ridge(1e-6).fit(X[w > 0], y[w > 0]).predict(X), y, fold, "r2",
                     force=True)
    scores = cross_val_score(Ridge(1e-6), X, y, cv=PredefinedSplit(fold), scoring="r2")
    assert bar["estimate"] == pytest.approx(scores.mean(), abs=1e-12)
