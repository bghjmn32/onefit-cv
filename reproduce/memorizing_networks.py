"""Memorizing learners: the missing variance is set by the training rows that are seen once.

Rows are of V types. A lookup rule answers correctly on every type of its training folds and gives
a default answer elsewhere. Its cross-fold covariance C is that of a Good-Turing problem and has a
closed form. Counting the types that occur exactly twice in the data estimates it without bias up
to 8/n, which corrects the interval. With x = (fold size)/V, the ratio C/D is close to

    r_K(x) = (K-1) x exp(-x) / (1 - exp(-(K-1) x)),

at most 1.505 for five folds and 3.311 for ten: there the conventional 95% interval covers 78.4%
and 65.5% in the limit of many losses (with few expected losses, see the last column of the
first table, intervals of length zero dominate). A wide two-layer network trained on such data by
gradient descent goes from about 1 to about that value; the second part predicts its whole path
from the step size, with no fitted constant. The full run uses width 2048. Below that the first
steps come out lower than predicted, by 10-20% at width 256.

The third part draws two populations whose loss tables are alike. In one no type ever repeats, in
the other types repeat; the conventional interval covers about 95% in the first and 81% in the
second.

    python -m reproduce.memorizing_networks --smoke
    python -m reproduce.memorizing_networks --full --jobs 16
"""

from __future__ import annotations

import sys
import time
import zlib
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import Z, arguments, coverage, finish, replicate, show  # isort: skip

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ndtr
from scipy.stats import binom, multinomial, norm

RATE = {2: 1.2, 3: 2.4, 5: 4.0, 10: 4.0}  # step sizes of the networks
STEPS = (2, 4, 8, 16, 32, 64)
KAPPA = quad(lambda x: (np.tanh(x) ** 2 + np.cosh(x) ** -4) * norm.pdf(x), -12, 12)[0]


@dataclass(frozen=True)
class Lookup:
    """``K`` folds of ``b`` rows, ``V`` types, probabilities ``~ rank ** -decay``."""

    K: int
    b: int
    V: int
    decay: float = 0.0
    wrong: float = 1.0  # share of the types on which the default answer is wrong


@dataclass(frozen=True)
class Network:
    K: int
    b: int
    V: int
    width: int = 2048


# ---------------------------------------------------------------------------- the lookup rule
@lru_cache(maxsize=8)
def population(s: Lookup) -> tuple[np.ndarray, np.ndarray]:
    """Probability of every type, and the loss of the default answer on it."""
    p = np.arange(1.0, s.V + 1) ** -s.decay
    order = np.random.default_rng(0).permutation(s.V)
    return p / p.sum(), (order < s.wrong * s.V).astype(float)


def lookup_moments(s: Lookup) -> tuple[float, float]:
    """Expected within-fold variance D and cross-fold covariance C of the lookup rule, exactly."""
    p, g = population(s)
    L = (s.K - 1) * s.b
    both = np.maximum(1 - p[:, None] - p, 0)  # neither type in one draw
    np.fill_diagonal(both, 0)
    D = (g**2 * p * (1 - p) * (1 - p) ** L).sum() - (g * p) @ both**L @ (g * p)
    # one row of fold k and one of fold l swap roles: each meets the other in the training folds
    q = g * p * p * (1 - p) ** (s.b - 1)
    own = (g**2 * p**2 * (1 - p) ** 2 * (1 - p) ** (2 * (s.b - 1) + (s.K - 2) * s.b)).sum()
    shared = both ** ((s.K - 2) * s.b) if s.K > 2 else np.where(np.eye(s.V) > 0, 0.0, 1.0)
    return float(D), float(L * (own + q @ shared @ q))


def limit_ratio(x: float, K: int) -> float:
    """Large-sample C/D for equally likely types, ``x`` rows per type and fold."""
    return (K - 1) * x * np.exp(-x) / -np.expm1(-(K - 1) * x)


def worst_fill(K: int) -> float:
    """The ``x`` that maximizes :func:`limit_ratio`."""
    return brentq(lambda x: 1 / x - 1 - (K - 1) / np.expm1((K - 1) * x), 1e-6, 2)


def lookup_run(s: Lookup, rng) -> list[float]:
    """Estimate, risk, D, and the estimate of C from the types seen exactly twice."""
    p, g = population(s)
    n = s.K * s.b
    count = rng.multinomial(s.b, p, size=s.K)
    alone = count.sum(axis=0) - count == 0  # not in the training rows of that fold
    wrong = ((count * alone) @ g) / s.b
    D = np.mean(wrong * (1 - wrong)) * s.b / (s.b - 1)
    twice = (g**2 * (count.sum(axis=0) == 2)).sum()
    return [wrong.mean(), np.mean((alone * p) @ g), D, 2 * (n - s.b) / (n * (n - 1)) * twice]


def lookup_row(s: Lookup, x: np.ndarray) -> dict:
    estimate, risk, D, C = x.T
    n = s.K * s.b
    exact_D, exact_C = lookup_moments(s)
    error = n * (estimate - risk) ** 2
    ratio = error.mean() / D.mean() - 1
    cover = {name: coverage(estimate, risk, Z * np.sqrt(V / n))
             for name, V in (("conventional", D), ("corrected", D + C))}
    return {"part": "lookup", "K": s.K, "n": n, "V": s.V, "decay": s.decay, "wrong": s.wrong,
            "replicates": len(x), "ratio_formula": exact_C / exact_D, "ratio_measured": ratio,
            "ratio_se": (error - (1 + ratio) * D).std(ddof=1) / np.sqrt(len(x)) / D.mean(),
            "ratio_estimated": C.mean() / D.mean(), "expected_losses": n * estimate.mean(),
            "conventional": cover["conventional"][0], "corrected": cover["corrected"][0],
            "mcse": cover["corrected"][1]}


# ---------------------------------------------------------------------------- networks
def predicted_ratio(K: int, b: int, V: int, rate: float, steps: int) -> float:
    """C/D after ``steps`` steps of an infinitely wide network, for equally likely types.

    A type that occurs N times among the L training rows keeps the share
    ``max(1 - 2 rate kappa N / L, 0) ** steps`` of its initial error.
    """
    L, p = (K - 1) * b, 1 / V
    N = np.arange(L + 1)
    loss = np.maximum(1 - 2 * rate * KAPPA * N / L, 0) ** (2 * steps)

    def pair(size, values):
        """E[values(N) values(N')] for the counts N, N' of two types in ``size`` rows."""
        top = min(size, int(size * p + 12 * np.sqrt(size * p) + 20))
        a, c = np.meshgrid(np.arange(top + 1), np.arange(top + 1), indexing="ij")
        inside = a + c <= size
        mass = np.zeros(a.shape)
        cells = np.stack([a[inside], c[inside], size - a[inside] - c[inside]], axis=-1)
        mass[inside] = multinomial.pmf(cells, size, [p, p, 1 - 2 * p])
        return values[: top + 1] @ mass @ values[: top + 1]

    D = V * p * (1 - p) * (binom.pmf(N, L, p) @ loss**2) - V * (V - 1) * p**2 * pair(L, loss)
    drop = loss[:-1] - loss[1:]
    other, private = np.arange((K - 2) * b + 1), np.arange(b)
    h = drop[other[:, None] + private] @ binom.pmf(private, b - 1, p)
    same = binom.pmf(other, (K - 2) * b, p) @ h**2
    apart = pair((K - 2) * b, h) if K > 2 else h[0] ** 2
    C = L * (V * p**2 * (1 - p) ** 2 * same + V * (V - 1) * p**4 * apart)
    return float(C / D)


def network_run(s: Network, rng) -> list[float]:
    """Estimate, risk and expected D of K networks, after each number of steps in ``STEPS``.

    Two layers, tanh, width ``m``, output scaled by ``1/sqrt(m)``, paired units that make the
    initial function zero. Types are orthonormal inputs with labels +-1; squared loss.
    """
    K, b, V, half = s.K, s.b, s.V, s.width // 2
    count = rng.multinomial(b, np.full(V, 1 / V), size=K)
    weight = (count.sum(axis=0) - count) * (2 * RATE[K] / ((K - 1) * b) / np.sqrt(s.width))
    y = np.where(np.arange(V) % 2 == 0, 1.0, -1.0).astype(np.float32)
    W = rng.standard_normal((half, V), dtype=np.float32)
    v = rng.standard_normal(half, dtype=np.float32)
    W, v = np.concatenate([W, W]), np.concatenate([v, -v])
    out = np.empty((len(STEPS), 3))
    losses = np.empty((len(STEPS), K, V))
    for k in range(K):
        A, a, w = W.copy(), v.copy(), weight[k].astype(np.float32)
        for t in range(1, STEPS[-1] + 1):
            hidden = np.tanh(A)
            pull = (a @ hidden / np.sqrt(np.float32(s.width)) - y) * w
            A -= (1 - hidden**2) * a[:, None] * pull
            a = a - hidden @ pull
            if t in STEPS:
                losses[STEPS.index(t), k] = (a @ np.tanh(A) / np.sqrt(s.width) - y) ** 2
    for i, z in enumerate(losses):
        risk = z.mean(axis=1)
        out[i] = (z * count).sum() / (K * b), risk.mean(), ((z**2).mean(axis=1) - risk**2).mean()
    return out.ravel()


def network_rows(s: Network, x: np.ndarray) -> list[dict]:
    rows = []
    for t, (estimate, risk, D) in zip(STEPS, x.reshape(len(x), -1, 3).transpose(1, 2, 0),
                                      strict=True):
        n = s.K * s.b
        error = n * (estimate - risk) ** 2
        ratio = error.mean() / D.mean() - 1
        se = (error - (1 + ratio) * D).std(ddof=1) / np.sqrt(len(x)) / D.mean()
        predicted = predicted_ratio(s.K, s.b, s.V, RATE[s.K], t)
        rows.append({"part": "network", "K": s.K, "n": n, "V": s.V, "width": s.width, "steps": t,
                     "replicates": len(x), "ratio_formula": predicted, "ratio_measured": ratio,
                     "ratio_se": se, "difference_in_se": (ratio - predicted) / se,
                     "expected_losses": n * D.mean()})
    return rows


# ---------------------------------------------------------------------------- two populations
def two_run(setting, rng) -> list[float]:
    """Estimate, risk and D when types repeat, and when every row is of a new type."""
    s, chance = setting
    repeated = lookup_run(s, rng)[:3]
    wrong = rng.binomial(s.b, chance, s.K) / s.b
    return [*repeated, wrong.mean(), chance, np.mean(wrong * (1 - wrong)) * s.b / (s.b - 1)]


def two_rows(s: Lookup, chance: float, x: np.ndarray) -> list[dict]:
    rows, n = [], s.K * s.b
    for name, (estimate, risk, D) in (("types repeat", x.T[:3]), ("no type repeats", x.T[3:])):
        cover, mcse = coverage(estimate, risk, Z * np.sqrt(D / n))
        rows.append({"part": "two populations", "population": name, "K": s.K, "n": n,
                     "V": s.V if name == "types repeat" else None, "replicates": len(x),
                     "error_rate": estimate.mean(), "within_fold_variance": D.mean(),
                     "conventional": cover, "mcse": mcse,
                     "variance_factor": n * np.mean((estimate - risk) ** 2) / D.mean()})
    return rows


# ---------------------------------------------------------------------------- checks and grid
def check_moments() -> int:
    """Compare the closed form of C and D with their definition, for every pair of rows.

    ``C`` is ``L`` times the average product of the two centred changes, averaged here over all
    data sets of a small problem.
    """
    from itertools import product

    s = Lookup(2, 2, 3, decay=1.0, wrong=0.7)
    p, g = population(s)

    def loss(row, train):
        return 0.0 if row in train else g[row]

    # (Z_i, Z_j, private row of each fold): both changes are centred in the row they evaluate
    # and in the row they lose
    total = 0.0
    for a, c in product(range(3), repeat=2):  # the private rows
        table = np.array([[loss(i, (j, a)) for j in range(3)] for i in range(3)])
        other = np.array([[loss(j, (i, c)) for j in range(3)] for i in range(3)])

        def centre(m):
            m = m - (p @ m)[None, :]
            return m - (m @ p)[:, None]

        total += p[a] * p[c] * (p @ (centre(table) * centre(other)) @ p)
    D = 0.0
    for train in product(range(3), repeat=2):
        z = np.array([loss(i, train) for i in range(3)])
        D += p[train[0]] * p[train[1]] * (p @ z**2 - (p @ z) ** 2)
    np.testing.assert_allclose(lookup_moments(s), (D, 2 * total), rtol=1e-12)
    return 81


def settings(args):
    if args.smoke:
        return [Lookup(5, 400, round(400 / worst_fill(5))), Lookup(10, 200, 400),
                Lookup(5, 100, 1000, 1.0, 0.5)], [Network(5, 40, 80, 512)]
    lookup = [Lookup(K, n // K, max(2, round(n // K / x)))
              for K in (5, 10) for n in (500, 2000) for x in (0.02, 0.1, 0.25, 0.5, worst_fill(K))]
    lookup += [Lookup(K, n // K, 3000, decay, 0.5)
               for K in (5, 10) for n in (500, 2000) for decay in (0.7, 1.0)]
    cells = ((2, 40, 80), (3, 40, 80), (5, 40, 160), (5, 40, 80), (5, 40, 44), (5, 40, 27),
             (10, 20, 40), (10, 20, 20))
    return lookup, [Network(*c) for c in cells]


def main(argv=None) -> int:
    args, start = arguments(__doc__, argv), time.time()
    print(f"closed form equals the definition on all {check_moments()} data sets of a small case")
    for K in (5, 10):
        r = limit_ratio(worst_fill(K), K)
        print(f"{K} folds: C/D at most {r:.4f}, conventional coverage at least "
              f"{2 * ndtr(Z / np.sqrt(1 + r)) - 1:.2%}")
    lookup, networks = settings(args)

    def run(function, setting, count):
        return replicate(function, setting, args.seed + zlib.crc32(repr(setting).encode()), count,
                         args.jobs)

    first = [lookup_row(s, run(lookup_run, s, args.replicates or (2000 if args.smoke else 6000)))
             for s in lookup]
    show(first, {"K": "3d", "n": "5d", "V": "6d", "decay": "5.1f", "ratio_formula": "7.3f",
                 "ratio_measured": "7.3f", "ratio_se": "6.3f", "ratio_estimated": "7.3f",
                 "conventional": "7.3f", "corrected": "7.3f", "mcse": "6.4f",
                 "expected_losses": "8.1f"})
    second = [r for s in networks
              for r in network_rows(s, run(network_run, s, args.replicates
                                           or (300 if args.smoke else 4000)))]
    show(second, {"K": "3d", "n": "5d", "V": "6d", "width": "5d", "steps": "5d",
                  "ratio_formula": "7.3f", "ratio_measured": "7.3f", "ratio_se": "6.3f",
                  "difference_in_se": "6.2f"})
    s = Lookup(5, 400, 2033)
    chance = (1 - 1 / s.V) ** (4 * s.b)
    third = two_rows(s, chance, run(two_run, (s, chance),
                                    args.replicates or (2000 if args.smoke else 20_000)))
    show(third, {"population": "<16s", "error_rate": "8.4f", "within_fold_variance": "8.4f",
                 "conventional": "7.3f", "mcse": "6.4f", "variance_factor": "7.3f"})
    finish(args.out / "memorizing_networks.csv", first + second + third, start)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
