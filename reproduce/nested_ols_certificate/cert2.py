"""A second calculation that integrates in another order; it uses neither certv2.c nor its tables.

Given X, w = A / 4 and H the interval misses if y = Y^2 is above y+ or below y-, with

    y+- = w - X (X + tau) + z^2/2 +- z sqrt(tau (tau + X) + 15 w / 8 + 5 H / 8 + z^2 / 4).

Cells of (X, w, H) and blocks of tau give upper bounds.  They are computed in double precision with
the special functions of scipy and explicit margins, so this is an independent numerical check and
not a proof at the level of ``certv2.c``.
"""

from __future__ import annotations

import math

import numpy as np

Z = 41 / 20
#: (start, end, width of a block); 576 blocks together
PARTS = [(0, 4, 1 / 32), (4, 8, 1 / 32), (8, 16, 1 / 16), (16, 64, 1 / 4)]


def _up(mass):
    return mass * (1 + 1e-10) + 1e-15


class Grid:
    def __init__(self, nx=300, nw=100, nh=16):
        from scipy.special import gammainc, ndtr

        half = np.concatenate([np.linspace(0, 1, nx // 8, endpoint=False),
                               np.linspace(1, 3.5, nx, endpoint=False),
                               np.linspace(3.5, 5.5, nx // 8 + 1)])
        x = np.concatenate([-half[::-1], half[1:]])
        far = np.maximum(np.abs(x[1:]), np.abs(x[:-1]))
        near = np.minimum(np.abs(x[1:]), np.abs(x[:-1]))
        self.x1, self.x2 = x[:-1], x[1:]
        self.mx = _up(ndtr(-near) - ndtr(-far))
        w = np.linspace(0, (math.sqrt(8) + 4.6) / 2, nw + 1) ** 2
        cdf = gammainc(4, 2 * w)
        self.w1, self.w2, self.mw = w[:-1, None], w[1:, None], _up(np.diff(cdf))
        self.h = -2 * np.log1p(-np.arange(nh) / nh)[None, :]
        self.mh = np.full(nh, 1 / nh) * (1 + 1e-12)
        self.outside = 2 * ndtr(-5.5) * (1 + 1e-9) + (1 - cdf[-1]) + 1e-12


def bound(grid: Grid, a: float, b: float) -> float:
    """Upper bound of p(tau) for a <= tau <= b."""
    from scipy.special import erf, erfc

    x1, x2 = grid.x1, grid.x2
    corner = np.stack([x1 * (x1 + a), x1 * (x1 + b), x2 * (x2 + a), x2 * (x2 + b)])
    most, least = corner.max(0), corner.min(0) - (x2 - x1) ** 2 / 4
    root = np.stack([a * (a + x1), b * (b + x1)]).min(0)
    vertex = (-x1 / 2 > a) & (-x1 / 2 < b)
    root = np.where(vertex, np.minimum(root, -x1 * x1 / 4), root)
    root = np.where(x1 < 0, root, a * (a + x1))
    fixed = 15 / 8 * grid.w1 + 5 / 8 * grid.h + Z * Z / 4
    total = 0.0
    for i in range(len(x1)):
        E = fixed + root[i] - 1e-12
        always = E <= 0
        s = Z * np.sqrt(np.where(always, 0, E))
        above = grid.w1 - most[i] + Z * Z / 2 + s - 1e-9
        below = grid.w2 - least[i] + Z * Z / 2 - s + 1e-9
        p = np.where(above > 0, erfc(np.sqrt(np.maximum(above, 0) / 2)), 1.0)
        p = p + np.where(below > 0, erf(np.sqrt(np.maximum(below, 0) / 2)), 0.0)
        p = np.where(always, 1.0, np.minimum(_up(p), 1.0))
        total += grid.mx[i] * float(grid.mw @ (p @ grid.mh))
    return (total + grid.outside) * (1 + 1e-9)


def part(which: int) -> tuple[float, float, float]:
    """Largest bound on a part of ``PARTS`` and the block that has it."""
    lo, hi, width = PARTS[which]
    grid = Grid()
    return max((bound(grid, lo + i * width, lo + (i + 1) * width), lo + i * width,
                lo + (i + 1) * width) for i in range(round((hi - lo) / width)))
