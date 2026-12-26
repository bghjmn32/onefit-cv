"""Two gradient steps of a small network reach the ceiling ``mu_{K,b}``, by complete enumeration.

Labels are fair signs, inputs are fixed signs, and the network ``x -> a w x`` starts from ``a = 0``
and ``w = omega``. It takes two full-batch gradient steps on ``(y - a w x)**2 / 2``, the loss that
also scores the held-out rows. All ``2**n`` label vectors are used, so nothing here is random.
"""

import itertools
import math

import numpy as np
import pytest

import cvtrace as cv


def train(x, y, eta, omega):
    """The slope ``a w`` after two steps, for every label vector in the rows of ``y``."""
    a, w = np.zeros(len(y)), np.full(len(y), omega)
    for _ in range(2):
        residual = y - (a * w)[:, None] * x
        push = (residual * x).mean(axis=1)
        a, w = a + eta * w * push, w + eta * a * push
    return a * w


def scales(L):
    """Step size and start at which the slope has no linear part: it is a sum over triples."""
    eta = L * math.sqrt(2 / (3 * L - 2))
    return eta, math.sqrt(1.5 / eta)


def moments(K, b, fit):
    """``D``, ``C`` and the reciprocal deletion trace, each an average over all label vectors."""
    n = K * b
    fold = np.arange(n) // b
    x = np.where(np.arange(n) % 3 == 0, -1.0, 1.0)
    y = np.array(list(itertools.product((-1.0, 1.0), repeat=n)))

    def centred(i, rows):  # loss at row i minus the risk of the model trained on ``rows``
        slope = fit(x[rows], y[:, rows])
        return (y[:, i] - slope * x[i]) ** 2 / 2 - (1 + slope**2) / 2

    rows = [np.flatnonzero(fold != fold[i]) for i in range(n)]
    J = [centred(i, rows[i]) for i in range(n)]
    cross = [(i, j) for i in range(n) for j in range(n) if fold[i] != fold[j]]
    change = {(i, j): J[i] - centred(i, rows[i][rows[i] != j]) for i, j in cross}
    D = np.mean([np.mean(v**2) for v in J])
    C = sum(np.mean(J[i] * J[j]) for i, j in cross) / n
    trace = sum(np.mean(change[i, j] * change[j, i]) for i, j in cross) / n
    return D, C, trace


@pytest.mark.parametrize("K, b", [(4, 2), (4, 3), (5, 2)])
def test_two_steps_of_a_two_layer_network(K, b):
    L = (K - 1) * b
    D, C, trace = moments(K, b, lambda x, y: train(x, y, *scales(L)))
    assert trace == pytest.approx(C, rel=1e-10)  # the reciprocal deletion identity
    expected = L * math.comb((K - 2) * b, 2) / math.comb(L, 3)
    assert C / D == pytest.approx(expected, rel=1e-10)
    if K == 4:
        assert C / D == pytest.approx(cv.mu_bound(K, b), rel=1e-10)
    else:  # odd K: below the ceiling at finite b, with the same limit
        assert C / D < cv.mu_bound(K, b)
    b = 10**6
    limit = (K - 1) * b * math.comb((K - 2) * b, 2) / math.comb((K - 1) * b, 3)
    assert limit == pytest.approx(cv.mu_limit(K), rel=1e-5)


@pytest.mark.parametrize("K, b", [(2, 3), (3, 3)])
def test_the_mean_is_extremal_for_two_and_three_folds(K, b):
    D, C, trace = moments(K, b, lambda x, y: (x * y).mean(axis=1))
    assert C / D == pytest.approx(1, rel=1e-12) and trace == pytest.approx(C, rel=1e-12)
    assert cv.mu_limit(K) == 1 <= cv.mu_bound(K, b)


def test_no_symmetric_learner_exceeds_the_ceiling():
    """Slopes that are random functions of the number of positive products ``x y``."""
    rng = np.random.default_rng(0)
    for K, b in ((3, 3), (4, 2), (5, 2)):
        ceiling = cv.mu_bound(K, b)
        for _ in range(25):
            table = rng.standard_normal(K * b + 1)

            def fit(x, y, table=table):
                return table[(x * y > 0).sum(axis=1)]

            D, C, trace = moments(K, b, fit)
            assert -D - 1e-12 <= C <= ceiling * D + 1e-12
            assert trace == pytest.approx(C, abs=1e-12)
