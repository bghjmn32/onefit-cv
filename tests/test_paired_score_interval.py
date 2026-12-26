"""The interval for 0-1 losses stays honest when two classifiers disagree on few rows."""

import numpy as np
import pytest
from scipy.stats import binom

from cvtrace import paired_score_interval

N = 400
FOLDS = np.arange(N) % 5


def test_no_disagreement_gives_the_exact_zero_count_bound():
    zero = np.zeros(N)
    low, high, info = paired_score_interval(zero, zero, FOLDS)
    bound = 1 - 0.025 ** (1 / N)
    assert info["plain_half_width"] == 0
    np.testing.assert_allclose([low, high], [-bound, bound], atol=1e-12)


def test_many_disagreements_give_the_usual_interval_and_swapping_flips_it():
    rng = np.random.default_rng(0)
    a = (rng.random(N) < 0.30).astype(float)
    b = (rng.random(N) < 0.25).astype(float)
    low, high, info = paired_score_interval(a, b, FOLDS, cross=0.02)
    usual = info["diff"] + np.array([-1, 1]) * info["plain_half_width"]
    np.testing.assert_allclose([low, high], usual, atol=1e-12)
    swapped = paired_score_interval(b, a, FOLDS, cross=0.02)[:2]
    np.testing.assert_allclose(swapped, [-high, -low], atol=1e-12)


def test_small_error_rates_are_covered_where_the_usual_interval_fails():
    ends = []
    for errors in range(61):
        loss = np.zeros(N)
        loss[:errors] = 1
        low, high, info = paired_score_interval(loss, None, FOLDS)
        half = info["plain_half_width"]
        ends.append((low, high, errors / N - half, errors / N + half))
    ends = np.array(ends)
    rate = np.linspace(0.0005, 0.06, 240)
    weight = binom.pmf(np.arange(61)[:, None], N, rate[None])

    def coverage(low, high):
        inside = (low[:, None] <= rate) & (rate <= high[:, None])
        return (weight * inside).sum(axis=0)

    assert coverage(ends[:, 0], ends[:, 1]).min() >= 0.95
    assert coverage(ends[:, 2], ends[:, 3]).min() < 0.5


@pytest.mark.parametrize(
    "loss_a, loss_b, folds",
    [
        (np.full(N, 0.5), None, FOLDS),
        (np.zeros(N), np.zeros(N - 1), FOLDS),
        (np.zeros(N), None, None),
        (np.zeros(N), None, np.minimum(np.arange(N) // 90, 3)),
    ],
)
def test_invalid_input_is_refused(loss_a, loss_b, folds):
    with pytest.raises(ValueError):
        paired_score_interval(loss_a, loss_b, folds)
