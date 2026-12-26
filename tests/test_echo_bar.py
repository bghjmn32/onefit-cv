"""The interval from two extra fold models per round, for any learner."""

import warnings
from functools import partial

import numpy as np
import pytest

from cvtrace import echo, echo_bar


def test_one_round_is_unbiased_when_deletions_act_additively():
    """The reading targets ``(1/n) sum dc[i, j] dc[j, i]`` over rows ``i, j`` in different folds.

    ``d[i, j]`` is the change in the loss of row ``i`` when row ``j`` leaves its model, and ``dc``
    centres ``d`` over the other rows of the fold of ``i``.
    """
    K, b, draws = 4, 10, 4000
    n = K * b
    rng = np.random.default_rng(3)
    fold = np.arange(n) % K
    base = rng.standard_normal(n) + 5
    u = rng.standard_normal((n, 3))
    d = 0.12 * u @ u.T + 0.05 * rng.standard_normal((n, n))
    peers = (fold[:, None] == fold) & ~np.eye(n, dtype=bool)
    centred = d - peers @ d / peers.sum(axis=1, keepdims=True)
    target = (centred * centred.T)[fold[:, None] != fold].sum() / n

    def fit(w):
        out = np.bincount(fold, w)[fold] == 0
        loss = np.zeros(n)
        loss[out] = base[out] - d[np.ix_(out, (w == 0) & ~out)].sum(axis=1)
        return loss

    D = np.mean([base[fold == k].var(ddof=1) for k in range(K)])
    reading = np.array([echo_bar(fit, fold, seed=s)["ratio"] * D for s in range(draws)])
    error = reading.std(ddof=1) / np.sqrt(draws)
    assert abs(reading.mean() - target) < 4 * error
    assert abs(target) > 4 * error


@pytest.mark.parametrize("rounds", [1, 2])
def test_coverage_for_linear_regression(rounds):
    n, p, K, replicates = 200, 40, 5, 600
    fold = np.arange(n) % K
    ours, usual = [], []
    for i in range(replicates):
        rng = np.random.default_rng([7, i])
        X = rng.standard_normal((n, p))
        beta = rng.standard_normal(p) / np.sqrt(p)
        y = X @ beta + rng.standard_normal(n)
        risk = []

        def fit(w, X=X, y=y, beta=beta, risk=risk):
            keep = w > 0
            coef = np.linalg.solve(X[keep].T @ X[keep], X[keep].T @ y[keep])
            risk.append(1 + ((coef - beta) ** 2).sum())
            return (y - X @ coef) ** 2

        bar = echo_bar(fit, fold, rounds=rounds, seed=i)
        assert bar["models"] == len(risk) == K + 2 * rounds
        assert bar["half"] <= np.sqrt(K) * bar["conventional_half"] * (1 + 1e-9)
        target = np.mean(risk[:K])
        ours.append(bar["low"] <= target <= bar["high"])
        usual.append(abs(bar["estimate"] - target) <= bar["conventional_half"])
    assert np.mean(ours) > 0.925
    assert np.mean(usual) < 0.90


def test_the_result_is_reproducible_and_folds_may_be_interleaved():
    rng = np.random.default_rng(1)
    X, noise = rng.standard_normal((60, 5)), rng.standard_normal(60)

    def fit(w):
        keep = w > 0
        return (noise - X @ np.linalg.lstsq(X[keep], noise[keep], rcond=None)[0]) ** 2

    fold = np.arange(60) % 3
    first = echo_bar(fit, fold, seed=4)
    assert first == echo_bar(fit, fold, seed=4)
    assert first["low"] < first["estimate"] < first["high"]
    assert echo_bar(fit, fold, seed=4, limit=1.0)["half"] <= first["conventional_half"] * (1 + 1e-9)


@pytest.mark.parametrize(
    "fold, options",
    [
        (np.array([0, 0, 1, 1, 1]), {}),
        (np.array([0, 0, 2, 2]), {}),
        (np.array([0.0, 0.0, 1.0, 1.0]), {}),
        (np.array([0, 0, 1, 1]), {"rounds": 0}),
        (np.array([0, 0, 1, 1]), {"level": 1.0}),
        (np.array([0, 0, 1, 1]), {"limit": 0.5}),
    ],
)
def test_invalid_input_is_refused(fold, options):
    with pytest.raises(ValueError):
        echo_bar(lambda w: np.arange(len(fold), dtype=float), fold, **options)


def test_a_missing_loss_is_refused():
    with pytest.raises(ValueError, match="finite loss per row"):
        echo_bar(lambda w: np.where(w > 0, 1.0, np.nan), np.arange(20) % 4)


@pytest.mark.parametrize("sign", [-1.0, 1.0])
@pytest.mark.parametrize(
    "change",
    [
        np.zeros(6),
        np.full(6, 0.25),  # all losses moved alike
        np.array([3.0, -1.0, -1.0, -1.0, 0.0, 0.0]) * 1e-310,  # size / sum(p) would overflow
    ],
)
def test_zero_weights_are_found_before_anything_is_divided(change, sign):
    """Step 2 needs c = min(size / sum(p), cap / max(p)), which does not exist for p = 0."""
    rows, rng = np.arange(12).reshape(2, 6), np.random.default_rng(0)
    before = rng.bit_generator.state
    with np.errstate(divide="raise", invalid="raise", over="raise"):
        assert echo._chase(rows, 2, 0, 1, 3, change, sign, 0.0, rng) is None
    assert rng.bit_generator.state == before


@pytest.mark.parametrize("rounds", [1, 2, 5])
def test_rounds_with_zero_weights_leave_the_usual_variance(rounds, monkeypatch):
    """Every round counts as the reading 0 with noise variance 0, and the variance is D / n."""
    losses, fold, calls = np.random.default_rng(0).exponential(size=60), np.arange(60) % 4, []

    def fit(w):
        calls.append(1)
        return losses  # no training row matters

    monkeypatch.setattr(echo, "_chase", partial(echo._chase, smooth=0.0))  # no floor under p
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        bar = echo_bar(fit, fold, rounds=rounds)
    D = np.mean([losses[fold == k].var(ddof=1) for k in range(4)])
    assert bar["half"] == bar["conventional_half"] == pytest.approx(1.959964 * np.sqrt(D / 60))
    assert (bar["ratio"], bar["noise_sd"], bar["branch"]) == (0, 0, "studentized")
    assert bar["models"] == len(calls) == 4 + rounds  # the second fit of a round is not made


def test_rounds_that_remove_no_row_or_a_whole_fold_train_nothing():
    """With b rows and probability p this happens with probability (1 - p)^b + p^b, here 1/2."""
    losses, fold = np.random.default_rng(1).exponential(size=8), np.arange(8) % 4
    skipped = 0
    for seed in range(400):
        bar = echo_bar(lambda w: losses * (1 + 0.1 * w.sum()), fold, seed=seed)
        if bar["models"] == 4:
            skipped += 1
            assert bar["half"] == bar["conventional_half"] and bar["noise_sd"] == 0
    assert abs(skipped / 400 - 0.5) < 0.1
