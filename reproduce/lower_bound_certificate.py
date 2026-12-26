"""Certificate for a lower bound on the expected length, in integer arithmetic.

    python -m reproduce.lower_bound_certificate

It takes about fifteen seconds and nothing but the standard library.  What is certified, and under
which conditions, is in ``reproduce/lower_bound_certificate.md``.

Every number is an interval whose ends are integers in units of ``1 / UNIT``.  Every operation
rounds the lower end down and the upper end up, and every decision compares integers.  A decision
that fails raises ``ArithmeticError``, so the last line, PASS, is printed only if all of them hold.
Printed decimals are for reading; nothing depends on them.
"""

from __future__ import annotations

from fractions import Fraction
from math import ceil, comb, floor, isqrt

UNIT = 10**36


def require(holds: bool, *what) -> None:
    if not holds:
        raise ArithmeticError(what)


# ------------------------------------------------------------------------ intervals of integers
class Interval:
    """The numbers from ``low / UNIT`` to ``high / UNIT``."""

    def __init__(self, low: int, high: int):
        require(type(low) is int and type(high) is int and low <= high, low, high)
        self.low, self.high = low, high

    def __add__(self, other):
        other = exact(other)
        return Interval(self.low + other.low, self.high + other.high)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.high, -self.low)

    def __sub__(self, other):
        return self + -exact(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = exact(other)
        ends = (self.low * other.low, self.low * other.high,
                self.high * other.low, self.high * other.high)
        return Interval(min(ends) // UNIT, -(-max(ends) // UNIT))

    __rmul__ = __mul__

    def inverse(self):
        require(self.low > 0, self)
        return Interval(UNIT**2 // self.high, -(-(UNIT**2) // self.low))

    def __truediv__(self, other):
        return self * exact(other).inverse()

    def __rtruediv__(self, other):
        return exact(other) * self.inverse()

    def __pow__(self, power: int):
        require(type(power) is int and power >= 0, power)
        if power == 0:
            return exact(1)
        if power == 1:
            return self
        half = self ** (power // 2)
        return half * half if power % 2 == 0 else half * half * self

    def root(self):
        require(self.low >= 0, self)
        return Interval(isqrt(self.low * UNIT), isqrt(self.high * UNIT) + 1)

    def size(self):
        """From 0 to the largest absolute value."""
        return Interval(0, max(-self.low, self.high))

    def __repr__(self):
        return f"[{self.low / UNIT:.12g}, {self.high / UNIT:.12g}]"


def exact(value) -> Interval:
    """The smallest interval around an integer or a decimal that is given as a string."""
    if isinstance(value, Interval):
        return value
    require(type(value) in (str, int), value)
    value = Fraction(value) * UNIT
    return Interval(floor(value), ceil(value))


def error(bound: Interval) -> Interval:
    """The remainder of a series that is at most ``bound`` in absolute value."""
    return Interval(-bound.high, bound.high)


def below(a, b) -> None:
    require(exact(a).high < exact(b).low, a, "is not below", b)


# ------------------------------------------------------------------ elementary functions as series
def arctan_of_inverse(n: int) -> Interval:
    require(n >= 5, n)
    x = 1 / exact(n)
    series = sum((-1) ** i * x ** (2 * i + 1) / (2 * i + 1) for i in range(32))
    return series + Interval(0, (x**65).high)


PI = 16 * arctan_of_inverse(5) - 4 * arctan_of_inverse(239)


def log(x) -> Interval:
    """``8 artanh((r - 1) / (r + 1))`` with the fourth root ``r`` of ``x``."""
    root = exact(x).root().root()
    a = (root - 1) / (root + 1)
    below(a.size(), "0.3")
    series = exact(0)
    for j in range(31, -1, -1):
        series = 1 / exact(2 * j + 1) + series * (a * a)
    return 8 * series * a + error(10 * a.size() ** 65)


def exp(y) -> Interval:
    """For ``0 <= y < 7.1``."""
    require(y.low >= 0, y)
    below(y, "7.1")
    term = series = exact(1)
    for j in range(1, 65):
        term = term * y / j
        series += term
    return series + Interval(0, (2 * term * y / 65).high)


def erfc_of_root(y) -> Interval:
    """``erfc(sqrt(y))``; the remainder of the alternating series after term 64 is not positive."""
    term = series = exact(1)
    for j in range(1, 65):
        term = -term * y / j
        series += term / (2 * j + 1)
    return 1 - 2 * (y / PI).root() * (series + Interval(-(term.size() * y / 65).high, 0))


# ---------------------------------------------------------------- the two correlation curves
FOLDS, SIZE, COMMON, TRAIN = 10, 200, 1600, 1800  # K, b, m, L


def curve_0(i: int) -> Interval:
    """``0.724 - 1.24 arccos((m + i) / L) / pi``, and 1 if the training sets are equal."""
    if i == SIZE:
        return exact(1)
    x = (exact(SIZE - i) / (2 * TRAIN)).root()  # arccos(1 - 2 x**2) = 2 arcsin(x)
    below(x, "0.24")
    term, series = x, exact(0)
    for j in range(28):
        series = series + term / (2 * j + 1)
        term = term * x * x * (2 * j + 1) / (2 * j + 2)
    return exact("0.724") - exact("2.48") * (series + Interval(0, (2 * x**57).high)) / PI


def curve_1(i: int) -> Interval:
    """Shares of 0.166 for pairs, 0.5327 for triples, and the rest for the whole training set."""
    if i == SIZE:
        return exact(1)
    return sum(exact(share) * comb(COMMON + i, j) / comb(TRAIN, j)
               for share, j in [("0.166", 2), ("0.5327", 3)])


def four_sums(roots) -> list[Interval]:
    """Minus the mean, the variance and the third and fourth cumulant of the log likelihood ratio.

    The third one is a bound on its absolute value.
    """
    for h in roots:
        below(h.size(), "0.29")
    return [sum(-h - log(1 - h) for h in roots) / 2, sum(h * h for h in roots) / 2,
            sum(h.size() ** 3 for h in roots), sum(3 * h**4 for h in roots)]


def two_roots(r0, r1) -> list[Interval]:
    """Eigenvalues for a pair of losses with the correlation ``r0`` or ``r1``."""
    return [(r1 - r0) / (1 + r1), (r0 - r1) / (1 - r1)]


def largest_sum(cost) -> Interval:
    """Upper end of ``sum(cost[a_k])`` over all ``a_1 + ... + a_10 = 200`` with ``a_k <= 198``."""
    for value in cost:
        require(value.high >= 0, value)
    best = [0] + [-1] * SIZE  # -1: no way to reach this number of rows
    for _ in range(FOLDS):
        best = [max((best[n - j] + cost[j].high for j in range(min(n, 198) + 1)
                     if best[n - j] >= 0), default=-1) for n in range(SIZE + 1)]
    return Interval(0, best[SIZE])


#: Upper limits of the four sums without the means of the models, then with them: first for a new
#: fold with at most 198 rows from one old fold, then for one with 199 and 1.
LIMITS = [["0.128662", "0.258472", "0.024881", "0.003755"],
          ["0.124622", "0.247869", "0.042994", "0.022725"]]
WITH_MEANS = [["0.129", "0.2588", "0.0255", "0.0045"], ["0.125", "0.2482", "0.0436", "0.0235"]]


def check_covariances() -> None:
    r0, r1 = ([curve(i) for i in range(SIZE + 1)] for curve in (curve_0, curve_1))
    d0, d1 = ([r[i + 1] - r[i] for i in range(SIZE)] for r in (r0, r1))
    slope = TRAIN * d1[0]
    print("slope of the two curves", TRAIN * d0[0], slope)
    below("1.55928", slope)
    below(slope, "1.55930")
    below(TRAIN * d0[0] * exact("0.45"), "0.4")

    # Correlation of the contrasts of an old fold and of the new one, by the rows they share.
    t0, t1 = [], []
    for r, d, rho, t in [(r0, d0, exact("0.45"), t0), (r1, d1, exact(1), t1)]:
        for i in range(SIZE):
            below(r[i].size(), "0.72")
            below((rho * (SIZE - i) * d[i]).size(), "0.304")
            below(0, d[i])
            t.append((1 - exact(i) / SIZE).root() * (r[i] + i * rho * d[i]))

    # The part of the error that the losses explain.
    w = [r1[i] - (SIZE - i) * d1[i] for i in range(SIZE)]
    for i in range(199):
        below(t1[i].size(), "0.52")
        below(t0[i].size(), "0.54")
        if i > 0:
            below(0, w[i] - w[i - 1])
        q = exact(max(i, 100)) / SIZE
        below(exact("0.1") * q * (1 - q) * (w[i] - w[0]) ** 2 / (1 - exact("0.52") ** 2), "0.00183")

    # Every new fold with at most 198 rows from one old fold.
    cost = [[exact(0)] for _ in range(4)]
    for i in range(1, 199):
        pairs, contrast = four_sums(two_roots(r0[i], r1[i])), four_sums(two_roots(t0[i], t1[i]))
        for j in range(4):
            cost[j].append((i - 1) * pairs[j] + contrast[j])
    usual = [largest_sum(values) for values in cost]
    print("four sums, at most 198 rows from one fold", usual)

    # 199 rows from one old fold and one from another.  With all 200 the new fold is an old one.
    u0, u1 = ((t[199] / exact(SIZE).root(), -t[1] * (exact(199) / SIZE).root()) for t in (t0, t1))
    rest = 1 - sum(x * x for x in u1)
    below(1 - rest, exact("0.6") ** 2)
    below(exact("0.1") * exact("0.995") * exact("0.005") * (w[199] - w[1]) ** 2 / rest, "0.00183")
    change = [x - y for x, y in zip(u1, u0, strict=True)]
    h = sum(x * y for x, y in zip(u1, change, strict=True))
    s = (h * h + rest * sum(x * x for x in change)).root()
    extra = four_sums([(-h + s) / rest, (-h - s) / rest])
    pairs = four_sums(two_roots(r0[199], r1[199]))
    special = [198 * x + y for x, y in zip(pairs, extra, strict=True)]
    print("four sums, 199 rows and 1", special)
    for sums, limits in zip([usual, special], LIMITS, strict=True):
        for value, limit in zip(sums, limits, strict=True):
            below(value, limit)


# --------------------------------------------------------------------------- the dual problem
SPREAD = exact("1.5991")  # a lower limit of the conditional standard deviation of the error
CRITICAL = exact("1.96")
#: level of the misses, multiplier, coefficients of the polynomial, certified length
CASES = [
    ("0.05", "7.24", ["1.9603904", "0.3466922", "0.0300375", "0.0061059", "0.0080829"], "1.5426"),
    ("0.06", "6.24", ["1.9080735", "0.3568526", "0.0326449", "0.0076409", "0.0099491"], "1.4752"),
    ("0.07", "5.51", ["1.8630531", "0.3660794", "0.035174", "0.0094663", "0.0119046"], "1.4163"),
]


def check_polynomial(multiplier, coefficients) -> None:
    """``A + B t - C t**2 + D t**3 - E t**4`` is below the least cost at every ``t``.

    On a grid of step 1/200, with a margin that covers the second derivatives between the nodes.
    Outside the grid the polynomial is negative.
    """
    A, B, C, D, E = coefficients

    def polynomial(t):
        return A + t * (B + t * (-C + t * (D - t * E)))

    shift = log(multiplier * CRITICAL * (2 / PI).root() / SPREAD)
    below("1.67", shift)
    below(shift, "1.97")
    factor = SPREAD / CRITICAL * (PI / 2).root()
    below(factor, "1.1")
    gap = UNIT
    for i in range(-680, 1401):
        y = exact(i) / 200
        cost = (factor / exp(-y) if i < 0 else
                SPREAD / CRITICAL * (2 * y).root() + factor * exp(y) * erfc_of_root(y))
        gap = min(gap, (cost - polynomial(y - shift)).low)
    print("shift, and the smallest margin at a node", shift, gap / UNIT)
    below("0.00006", Interval(gap, gap))
    below(2 * C + 6 * D * exact("5.4") + 12 * E * exact("5.4") ** 2, 5)
    below(exact("6.1") / 320000, "0.00006")
    below((6 * D) ** 2, 96 * C * E)
    below(polynomial(exact(-5)), 0)
    below(polynomial(exact(5)), 0)


def check_length() -> None:
    # The means of the models, whose offsets have the variance 1000, change the four sums little.
    below(exact("0.72") * exact(2).root() + exact("0.304") * exact(10).root(), 2)
    below((2 + exact("1.29") * 2) / (exact("0.40") * 200000).root(), "0.0163")
    below((5 + 2 * 2 * 2 / exact("0.40") + exact("2.29") * 4 / exact("0.40")) / 200000, "0.0003")
    below(exact("1.55930") + 1, exact("1.6") ** 2)
    below(SPREAD * SPREAD, 1 + exact("1.55928") - exact("0.00183")
          - (exact("1.6") * exact(5).root() + 2 * (exact("0.00183") / exact("0.40")).root()) ** 2
          / 200000)
    e, d = exact("0.0163"), exact("0.0003")
    r = 2 * e**2 + 11 * d**2
    below(r, "0.000533")
    below(exact("0.29") + r.root(), "0.314")
    for raw, limits in zip(LIMITS, WITH_MEANS, strict=True):
        k, v, w, g = map(exact, raw)
        below(k + r / (4 * (1 - exact("0.314")) ** 2), limits[0])
        below(v + r / 2, limits[1])
        below(w + 3 * (exact("0.29") + d) * e**2 + 11 * d**3, limits[2])
        below(3 * ((g / 3).root() + e**2) ** 2 + 6 * (exact("0.29") + d) ** 2 * e**2
              + 3 * (e**2 + exact(11).root() * d**2) ** 2, limits[3])

    for misses, multiplier, coefficients, length in CASES:
        multiplier, coefficients = exact(multiplier), [exact(c) for c in coefficients]
        check_polynomial(multiplier, coefficients)
        A, B, C, D, E = coefficients
        for limits in WITH_MEANS:
            k, v, c3, c4 = map(exact, limits)
            second = k * k + v
            third = k**3 + 3 * k * v + c3
            fourth = k**4 + 6 * k * k * v + 3 * v * v + 4 * k * c3 + c4
            value = (A - B * k - C * second - D * third - E * fourth
                     - multiplier * exact(misses))
            print(f"misses at most {misses}: expected length above", value)
            below(length, value)


def main() -> None:
    check_covariances()
    check_length()
    print("PASS")


if __name__ == "__main__":
    main()
