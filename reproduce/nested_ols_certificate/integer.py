"""The bound of ``certv2.c`` once more, in 64-bit integers instead of rounded floating point.

It needs numpy and no compiler; ``int_cert74.c`` is the same calculation in C and much faster.
With B = 2^18 and P = 2^30 the nodes are integers: X = u / 512 and tau = d / 512, so t = v / 512
with v = u + d, and y - w = r / B with r = 16 (j^2 - k^2).  Then, for z = 41 / 20, R is bounded by
S / (5 B) with

    S = 8 M - 128 j^2 - 112 k^2,    M = ceil(400 (u v + r)^2 / (1681 B)) - v^2,

and M = ceil(400 r^2 / (1681 B - 400 u^2)) at a vertex inside the block.  Every quotient is rounded
up, every probability is a multiple of 1 / P that is not below the entry of the table, and the
largest product, 400 (u v + r)^2 for tau <= 64, is below 2^63.
"""

from __future__ import annotations

from fractions import Fraction
from math import ceil
from pathlib import Path

import numpy as np

from reproduce.nested_ols_certificate import gentab

B, P = 1 << 18, 1 << 30


def _whole(value: float, factor: int) -> int:
    result = Fraction(value) * factor
    if result.denominator != 1:
        raise ArithmeticError(f"{value} is not a multiple of 1/{factor}")
    return result.numerator


def _masses(values) -> np.ndarray:
    return np.array([ceil(Fraction(v) * P) for v in values], dtype=np.int64)


class Tables:
    def __init__(self, directory):
        x, y, w, f = (gentab.read(Path(directory) / name) for name in gentab.SHA256)
        nx, ny, nw = int(x[0]), int(y[0]), int(w[0])
        self.u = [_whole(v, 512) for v in x[1:nx + 2]]
        self.mx = [ceil(Fraction(v) * P) for v in x[nx + 2:]]
        for nodes, n in ((y[1:], ny), (w[2:], nw)):
            if any(_whole(nodes[j], 1 << 14) != j * j for j in range(n + 1)):
                raise ArithmeticError("the nodes are not (j / 128)^2")
        self.my = _masses(y[ny + 2:])
        self.mw = _masses(w[nw + 3:])
        self.f = _masses(f[2:])
        self.f[-1] = P
        if f[1] != 128 or f[2] != 0:
            raise ArithmeticError("the table of F has another step")
        j2 = np.arange(ny + 1, dtype=np.int64) ** 2
        k2 = np.arange(nw + 1, dtype=np.int64)[:, None] ** 2
        self.r = 16 * (j2 - k2)
        self.last = -128 * j2 - 112 * k2
        self.r2 = 400 * self.r**2
        self.largest = int(np.abs(self.r).max())
        self.g = 16 * (k2[1:] - j2[:-1])  # w - y at the corner of a cell where it is largest


def up_over(a, b: int):
    """ceil(a / b) for a >= 0 and b > 0."""
    return (a + (b - 1)) // b


def _corners(T: Tables, u: int, d1: int, d2: int, part=slice(None)) -> np.ndarray:
    """Bound of 5 B R in every cell of (y, w), at the node u and for all tau in the block."""
    v1, v2 = u + d1, u + d2
    if 400 * (max(abs(u * v1), abs(u * v2)) + T.largest) ** 2 >= 2**63 - 1681 * B:
        raise OverflowError("tau is too large for 64-bit integers")
    r = T.r[part]
    M = np.maximum(up_over(400 * (u * v1 + r) ** 2, 1681 * B) - v1 * v1,
                   up_over(400 * (u * v2 + r) ** 2, 1681 * B) - v2 * v2)
    curvature = 1681 * B - 400 * u * u
    if curvature > 0:
        place = 400 * u * r
        inside = (place >= v1 * curvature) & (place <= v2 * curvature)
        M = np.where(inside, np.maximum(M, up_over(T.r2[part], curvature)), M)
    S = 8 * M + T.last[part]
    S = np.maximum(S[:-1], S[1:])
    return np.maximum(S[:, :-1], S[:, 1:])


def _rows(T: Tables, d1: int, d2: int, first: int, last: int) -> np.ndarray:
    """Bound of E[F(R)] over X and Y for the cells first, ..., last - 1 of w."""
    rows = np.zeros(last - first, dtype=np.int64)
    nodes, corner = slice(first, last + 1), T.g[first:last]
    before = _corners(T, T.u[0], d1, d2, nodes)
    for i in range(len(T.u) - 1):
        after = _corners(T, T.u[i + 1], d1, d2, nodes)
        du2 = (T.u[i + 1] - T.u[i]) ** 2
        away = max(0, -T.u[i]) * max(0, T.u[i + 1] + d2)
        top = np.maximum(before, after)
        most = 2 * du2 + up_over(1600 * du2 * (np.maximum(corner[:, 0], 0) + away), 1681 * B)
        used = np.flatnonzero(top.max(axis=1) + most > 0)
        if len(used):
            g = np.maximum(corner[used] + away, 0)
            S = top[used] + 2 * du2 + up_over(1600 * du2 * g, 1681 * B)
            place = np.clip(up_over(np.maximum(S, 0), 10240), 0, len(T.f) - 1)
            rows[used] += T.mx[i] * up_over(T.f[place] @ T.my[:-1], P)
        before = after
    return np.minimum(up_over(rows, P) + T.mx[-1] + int(T.my[-1]), P)


def bound(T: Tables, low: float, high: float) -> int:
    """Numerator over 2^30 of an upper bound of p(tau) for low <= tau <= high."""
    d1, d2 = _whole(low, 512), _whole(high, 512)
    size, step = len(T.mw) - 1, 16  # so few rows at a time that they stay in the cache
    rows = np.concatenate([_rows(T, d1, d2, k, min(k + step, size)) for k in range(0, size, step)])
    return int(up_over(int(T.mw[:-1] @ rows), P)) + int(T.mw[-1])
