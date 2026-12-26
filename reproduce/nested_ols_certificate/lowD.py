"""Lower bound of the miscoverage of ``estimate +- c sqrt(D / N)`` at tau = 0, in integers.

With s = X^2 + Y^2, chi-squared with 2 degrees of freedom, and A, chi-squared with 8, the interval
misses in the limit if |s - A/4| > c sqrt(s + A/16), that is, if s is above s+ or below s-,

    s+- = A/4 + c^2/2 +- c sqrt(5 A / 16 + c^2 / 4),

so the probability is E[exp(-s+/2) + 1 - exp(-max(s-, 0)/2)].  On a cell of A the first term is
smallest at the right end.  s- is convex and 0 at A = 0, so where it is positive it increases, and
the second term is smallest at the left end.  The part A > 60 is left out, which lowers the bound.
"""

from __future__ import annotations

from fractions import Fraction
from math import floor

from reproduce.lower_bound_certificate import UNIT, Interval, exact
from reproduce.nested_ols_certificate.gentab import exp_minus


def above_8(q: Interval) -> Interval:
    """P(chi2_8 > q)."""
    t = q / 2
    return exp_minus(t) * (1 + t + t * t / 2 + t * t * t / 6)


def lower_bound(c: str, cells: int = 4000, last: int = 60) -> Fraction:
    """``c`` is a decimal in a string."""
    c = exact(c)
    half = c * c / 2
    total = Interval(0, 0)
    left, before = exact(0), above_8(exact(0))
    for i in range(cells):
        right = exact(last * (i + 1)) / cells
        after = above_8(right)
        mass = max(0, (before - after).low)
        value = exp_minus((right / 4 + half + c * (5 * right / 16 + half / 2).root()) / 2)
        lower = (left / 4 + half - c * (5 * left / 16 + half / 2).root()).low
        if lower > 0:
            value = value + 1 - exp_minus(Interval(lower, lower) / 2)
        total = total + Interval(mass, mass) * Interval(value.low, value.low)
        left, before = right, after
    return Fraction(total.low, UNIT)


def rounded_down(value: Fraction, digits: int = 11) -> str:
    return f"0.{floor(value * 10**digits):0{digits}d}"
