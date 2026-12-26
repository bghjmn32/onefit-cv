"""Upper bounds of normal and chi-squared probabilities, rounded outward, for ``certv2.c``.

The functions use the integer intervals of ``reproduce.lower_bound_certificate`` and nothing but the
standard library.  Every bound is rounded up to the next double, so the four files are the same on
every machine; ``SHA256`` has their hashes.

File layout, little-endian doubles:

- ``x_g.bin``, ``y1_128.bin``: N, the nodes 0..N, a bound of the mass of every cell, a bound of the
  mass outside all cells.
- ``w2_5_128.bin``: N, the number of columns, which is 1, and then the same.
- ``F_2.bin``: M, the inverse RS of the step, and FU[0..M] with FU[k] >= P(chi2_2 <= k / RS).
"""

from __future__ import annotations

import hashlib
import math
import struct
from fractions import Fraction
from pathlib import Path

from reproduce.lower_bound_certificate import PI, UNIT, Interval, exact, exp

SHA256 = {
    "x_g.bin": "4e69e0e914bf36a54b85e28752bbeff6526ac0b30254d28ebe5b2988aa683dfd",
    "y1_128.bin": "272ff04b0237f04f3f55a0564d08740304f071c901cc9d82d927065741acab46",
    "w2_5_128.bin": "62c01245399b83542d447bd9b658f3fe176f9d452a677a19664de50b8a2d9109",
    "F_2.bin": "3211329828f64753d0989455db3fbf0d6a0aae9a0b1ddcdef6fc10ec5dd4d595",
}
ROOT_2PI = (2 * PI).root()


def number(x: float) -> Interval:
    """A double, which all callers choose so that it is a multiple of 2**-14 or larger."""
    numerator, denominator = float(x).as_integer_ratio()
    return exact(numerator) / denominator


def up(v: Interval) -> float:
    """The smallest double that is not below the interval."""
    end = Fraction(v.high, UNIT)
    f = v.high / UNIT  # correctly rounded by Python
    while Fraction(f) < end:
        f = math.nextafter(f, math.inf)
    return f


def exp_minus(t: Interval) -> Interval:
    """exp(-t) for 0 <= t < 56."""
    return 1 / exp(t / 8) ** 8


def Phi0(x: float) -> Interval:
    """P(0 <= X <= x) = phi(x) (x + x^3 / 3 + x^5 / 15 + ...) for a standard normal X, x >= 0."""
    X = number(x)
    X2 = X * X
    term = total = X
    n = 0
    while True:
        n += 1
        term = term * X2 / (2 * n + 1)
        total = total + term
        # The ratio of later terms is below x^2 / (2n + 3); from 1/2 on the rest is below the term.
        if x * x < n + 1 and term.high < 100:
            break
    total = total + Interval(0, term.high)
    return exp_minus(X2 / 2) / ROOT_2PI * total


def pack(*parts) -> bytes:
    values = [float(value) for part in parts for value in part]
    return struct.pack(f"<{len(values)}d", *values)


def xtab(segments) -> bytes:
    """X standard normal on symmetric cells; (start, end, step) describe the positive half."""
    pos = [0.0]
    for lo, hi, h in segments:
        n = round((hi - lo) / h)
        assert lo == pos[-1] and lo + n * h == hi
        pos += [lo + (i + 1) * h for i in range(n)]
    P = [Phi0(x) for x in pos]
    mass = [up(P[i + 1] - P[i]) for i in range(len(pos) - 1)]
    outside = up(1 - 2 * P[-1])
    nodes = [-x for x in pos[::-1]] + pos[1:]
    return pack([len(nodes) - 1], nodes, mass[::-1] + mass, [outside])


def down(v: Interval) -> float:
    """The largest double that is not above the interval."""
    end = Fraction(v.low, UNIT)
    f = v.low / UNIT
    while Fraction(f) > end:
        f = math.nextafter(f, -math.inf)
    return f


def chi2_bounds(d: int, nodes) -> tuple[list[float], list[float]]:
    """Lower and upper bounds of P(chi2_d <= q) for d = 1 or an even d and increasing nodes q.

    With t = q / 2 the probability is t^{d/2} e^{-t} / Gamma(d/2 + 1) times the series with terms
    t^m / ((d/2 + 1) ... (d/2 + m)).  The factor is an integer interval.  The series is summed in
    double precision with fewer than 100 terms, so its relative error is far below the margin 2e-10,
    and the rest of it is below the last term.
    """
    half = d / 2
    t = [q / 2 for q in nodes]
    term, total = [1.0] * len(t), [1.0] * len(t)
    m = 0
    while True:
        m += 1
        term = [a * (b / (half + m)) for a, b in zip(term, t, strict=True)]
        total = [a + b for a, b in zip(total, term, strict=True)]
        if max(t) / (half + m + 1) < 0.5 and all(
                a < 1e-17 * b for a, b in zip(term, total, strict=True)):
            break
    low, high = [], []
    for x, a, b in zip(t, term, total, strict=True):
        if x == 0:
            low.append(0.0)
            high.append(0.0)
            continue
        T = number(x)
        power = 2 * (T / PI).root() if d == 1 else T ** (d // 2) / math.factorial(d // 2)
        factor = power * exp_minus(T)
        low.append(max(0.0, down(factor * double(b * (1 - 2e-10)))))
        high.append(min(1.0, up(factor * double((b + a) * (1 + 2e-10)))))
    return low, high


def double(x: float) -> Interval:
    """An interval around any double."""
    value = Fraction(x) * UNIT
    return Interval(math.floor(value), math.ceil(value))


def chitab(d: int, scale: int, last: int, step: float, columns=()) -> bytes:
    """chi2_d / scale on the cells between (j step)^2, j = 0, ..., last."""
    nodes = [(j * step) ** 2 for j in range(last + 1)]
    low, high = chi2_bounds(d, [q * scale for q in nodes])
    mass = [math.nextafter(high[j + 1] - low[j], 2) for j in range(last)]
    outside = math.nextafter(high[0] + math.nextafter(1 - low[-1], 2), 3)
    return pack([last, *columns], nodes, mass, [outside])


def Ftab(n: int, RS: int = 128, rmax: int = 100) -> list[float]:
    """FU[k] >= P(chi2_n <= k / RS) for an even n.

    P(chi2_2 <= r) = 1 - e with e = exp(-r / 2), and with t = r / 2
    P(chi2_{m+2} <= r) = P(chi2_m <= r) - t^{m/2} e / Gamma(m/2 + 1).
    """
    assert n >= 2 and n % 2 == 0
    FU = [0.0]
    step = exp_minus(exact(1) / (2 * RS))
    for k in range(1, RS * rmax + 1):
        e = step**k
        F = 1 - e
        t = exact(k) / (2 * RS)
        term = t * e
        for m in range(2, n, 2):
            F = F - term
            term = term * t / (m // 2 + 1)
        FU.append(max(FU[-1], min(1.0, up(F))))
    return FU


def build() -> dict[str, bytes]:
    """The four tables, in a few seconds."""
    F = Ftab(2)
    return {
        "x_g.bin": xtab([(0.0, 1.0, 2.0**-6), (1.0, 3.75, 2.0**-9), (3.75, 5.5, 2.0**-6)]),
        "y1_128.bin": chitab(1, 1, 635, 1 / 128),
        "w2_5_128.bin": chitab(8, 4, 435, 1 / 128, columns=[1]),
        "F_2.bin": pack([len(F) - 1, 128], F),
    }


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write(directory) -> dict[str, str]:
    """Build the tables, compare them with ``SHA256`` and write them; returns the hashes."""
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    found = {}
    for name, data in build().items():
        found[name] = digest(data)
        if found[name] != SHA256[name]:
            raise ValueError(f"{name}: SHA-256 {found[name]} instead of {SHA256[name]}")
        (directory / name).write_bytes(data)
    return found


def read(path) -> list[float]:
    data = Path(path).read_bytes()
    if digest(data) != SHA256[Path(path).name]:
        raise ValueError(f"{path} is not the table that the certificate uses")
    return list(struct.unpack(f"<{len(data) // 8}d", data))
