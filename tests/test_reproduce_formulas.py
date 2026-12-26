"""Closed forms used by the scripts in ``reproduce/``."""

import numpy as np
import pytest

from reproduce import figA_disagreement, figA_echo, figA_two_worlds, memorizing_networks


def test_lookup_rule_moments_equal_their_definition():
    assert memorizing_networks.check_moments() == 81


@pytest.mark.parametrize("K, largest", [(5, 1.504768), (10, 3.311326)])
def test_largest_good_turing_ratio(K, largest):
    x = memorizing_networks.worst_fill(K)
    assert memorizing_networks.limit_ratio(x, K) == pytest.approx(largest, abs=1e-6)


@pytest.mark.parametrize("K, b, V, ratio", [(5, 40, 44, 1.520759751), (10, 20, 40, 2.790849318)])
def test_predicted_ratio_of_a_wide_network(K, b, V, ratio):
    assert memorizing_networks.predicted_ratio(K, b, V, 4.0, 64) == pytest.approx(ratio, abs=1e-8)


@pytest.mark.parametrize("K", [5, 10])
def test_disagreement_envelope(K):
    q = (K - 2) / (K - 1)
    delta = np.linspace(0, 1, 501)
    worst = figA_disagreement.worst_factor(K, delta)
    assert worst.max() == pytest.approx(np.sqrt(1 + (K - 1) * q ** (K - 2)), abs=1e-4)
    assert np.all(np.diff(worst**2, 2) <= 1e-12)  # concave
    assert np.all(figA_disagreement.ridge_factor(K, delta) <= worst + 1e-9)


def test_deletions_of_the_extra_fit_figure():
    figA_echo.check_deletions()


def test_interpolating_network_price_within_four_point_four_percent_of_ceiling():
    assert figA_two_worlds.ceiling_ratio(2) == pytest.approx(1.0, abs=1e-12)
    assert figA_two_worlds.ceiling_ratio(3) == pytest.approx(1.0, abs=1e-12)
    assert figA_two_worlds.max_interp_multiplier(5) == pytest.approx(1.573503, abs=1e-5)
    assert figA_two_worlds.max_interp_multiplier(10) == pytest.approx(2.0763, abs=1e-4)
    ratios = [figA_two_worlds.ceiling_ratio(K) for K in range(2, 201)]
    assert min(ratios) >= 0.956 - 1e-4
    saved = figA_two_worlds.load_saved_summary()
    assert saved["easy"]["coverage"] > 0.93 and saved["hard"]["coverage"] < 0.84
    assert saved["easy"]["coverage_keep"] > 0.94 and saved["hard"]["coverage_keep"] > 0.94
