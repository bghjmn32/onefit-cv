"""``reproduce.lower_bound_certificate``: the arithmetic, the result, and wrong inputs."""

import math
import random
import re
from fractions import Fraction

import pytest

from reproduce import lower_bound_certificate as certificate
from reproduce.lower_bound_certificate import UNIT, Interval, exact


def contains(interval, value):
    return interval.low <= value * UNIT <= interval.high


def test_every_operation_keeps_the_exact_value():
    draw = random.Random(0)
    for _ in range(300):
        a, b = (Fraction(draw.randint(-10**6, 10**6), draw.randint(1, 10**6)) for _ in range(2))
        x, y = exact(str(a)), exact(str(b))
        assert contains(x, a) and x.high - x.low <= 1
        for found, value in [(x + y, a + b), (x - y, a - b), (2 - x, 2 - a), (x * y, a * b),
                             (x**3, a**3), (x**4, a**4), (x.size(), abs(a))]:
            assert contains(found, value)
        if b > 0:
            assert contains(x / y, a / b) and contains(1 / y, 1 / b)
            root = y.root()
            assert root.low**2 <= b * UNIT**2 <= root.high**2
    wide = Interval(-2 * UNIT, 3 * UNIT)
    assert repr(wide * wide) == "[-6, 9]"
    with pytest.raises(ArithmeticError):
        wide.inverse()
    with pytest.raises(ArithmeticError):
        exact(0.1)  # a float is not a decimal


@pytest.mark.parametrize("function, reference, points", [
    (certificate.log, math.log, ["0.71", "1", "1.29", "3", "6.5"]),
    (certificate.exp, math.exp, ["0", "0.3", "1", "3.4", "7"]),
    (certificate.erfc_of_root, lambda y: math.erfc(math.sqrt(y)), ["0.005", "0.5", "2", "7"]),
])
def test_series(function, reference, points):
    for point in points:
        found = function(exact(point))
        assert found.high - found.low < UNIT // 10**15
        assert found.low / UNIT == pytest.approx(reference(float(point)), rel=1e-9, abs=1e-14)
    assert abs(certificate.PI.low / UNIT - math.pi) < 1e-15


@pytest.mark.parametrize("curve, formula", [
    (certificate.curve_0, lambda c: 0.724 - 1.24 * math.acos(c / 1800) / math.pi),
    (certificate.curve_1, lambda c: (0.166 * math.comb(c, 2) / math.comb(1800, 2)
                                     + 0.5327 * math.comb(c, 3) / math.comb(1800, 3))),
])
def test_the_curves_are_those_of_the_page(curve, formula):
    for i in (0, 1, 100, 199):
        assert curve(i).low / UNIT == pytest.approx(formula(1600 + i), rel=1e-12)
    assert curve(200).low == curve(200).high == UNIT


@pytest.mark.slow
def test_certificate(capsys):
    certificate.main()
    out = capsys.readouterr().out
    assert out.splitlines()[-1] == "PASS"
    found = re.findall(r"at most (0\.0\d): expected length above \[([\d.]+),", out)
    assert found == [("0.05", "1.54263525382"), ("0.05", "1.54423277589"),
                     ("0.06", "1.47523662792"), ("0.06", "1.4768718239"),
                     ("0.07", "1.41631753729"), ("0.07", "1.4179818233")]


def test_a_bound_that_is_too_large_is_refused(monkeypatch):
    misses, multiplier, coefficients, length = certificate.CASES[0]
    assert length == "1.5426"
    monkeypatch.setattr(certificate, "check_polynomial", lambda *_: None)
    monkeypatch.setattr(certificate, "CASES", [(misses, multiplier, coefficients, "1.5427")])
    with pytest.raises(ArithmeticError):
        certificate.check_length()


def test_a_polynomial_that_is_too_large_is_refused():
    _, multiplier, coefficients, _ = certificate.CASES[0]
    higher = [exact(c) for c in coefficients]
    higher[0] = higher[0] + "0.0001"
    with pytest.raises(ArithmeticError):
        certificate.check_polynomial(exact(multiplier), higher)
