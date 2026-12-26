"""Certificate for five-fold nested least squares with two added variables: at most 4.358%.

    python reproduce/nested_ols_uniform_certificate.py [options]

The model is one design, not a class of learners: five folds, three common and two added
independent standard normal features, independent standard normal errors, least squares without
intercept and squared loss, ``N`` a multiple of 25 and at least 50, one prespecified new fold with
``N / 25`` rows of every old one, and the full interval without early stopping.  The programs bound
the limiting probability ``p(tau)`` for all ``tau`` in ``[0, infinity)``.  By the theorem of the
paper this makes the limit superior of the largest miscoverage over the closed unit ball
``||beta||_2 <= 1`` of the added coefficients, which may change with ``N``, at most 4.358%.

It takes about a minute with a C compiler.  ``--rebuild-tables`` computes the four tables anew,
``--integer-verify`` bounds all blocks a second time in 64-bit integers, ``--method integer`` uses
the integers only, and ``--second-method`` checks the bound in another order of integration.

What is certified, and what is not, is in ``reproduce/nested_ols_uniform_certificate.md``.  The last
line, PASS, is printed only if every bound holds; otherwise the exit code is 1.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction
from math import ceil, floor, log2
from pathlib import Path

if __package__ in (None, ""):  # started as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from reproduce.lower_bound_certificate import PI, UNIT, exact
from reproduce.nested_ols_certificate import gentab, lowD

HERE = Path(__file__).resolve().parent / "nested_ols_certificate"
SEGMENTS = [("0", "5.5"), ("5.5", "7"), ("7", "11"), ("11", "64")]
ACCEPT = "0.0436"  # a block with a larger bound is halved
CLAIM = Fraction("0.04358")
FLAGS = ["-O2", "-frounding-math", "-ffp-contract=off"]


def compile_c(directory) -> Path | None:
    """The program, or None if there is no gcc or if it does not run on this machine."""
    compiler = shutil.which(os.environ.get("CC", "gcc"))
    if compiler is None:
        return None
    program = Path(directory) / "certv2"
    made = subprocess.run([compiler, *FLAGS, "-o", str(program), str(HERE / "certv2.c"), "-lm"],
                          capture_output=True, text=True)
    if made.returncode:
        return None
    # Without its tables the program ends with code 2, after its test of the rounding (code 4) and
    # of the processor (code 6).
    probe = subprocess.run([str(program), str(directory), ACCEPT, "0", "1"], capture_output=True)
    return program if probe.returncode == 2 else None


def compile_integer(directory) -> Path | None:
    """The integer program int_cert74.c, or None if there is no gcc."""
    compiler = shutil.which(os.environ.get("CC", "gcc"))
    if compiler is None:
        return None
    program = Path(directory) / "int_cert74"
    for flags in (["-O2", "-fopenmp"], ["-O2"]):
        made = subprocess.run([compiler, *flags, "-o", str(program), str(HERE / "int_cert74.c"),
                               "-lm"], capture_output=True, text=True)
        if made.returncode == 0:
            return program
    return None


def run_integer_c(program, tables, low, high, threads=None) -> int:
    """Numerator over 2**30 of the bound on one block, computed by int_cert74.c."""
    ends = [Fraction(low) * 512, Fraction(high) * 512]
    if any(end.denominator != 1 for end in ends):
        raise ArithmeticError(f"[{low}, {high}] does not end at multiples of 1/512")
    env = {**os.environ, "OMP_NUM_THREADS": str(threads)} if threads else None
    done = subprocess.run([str(program), str(tables), *(str(end.numerator) for end in ends)],
                          capture_output=True, text=True, env=env)
    if done.returncode:
        raise ArithmeticError(f"[{low}, {high}]: {done.stderr.strip()}")
    return int(done.stdout)


def run_c(program, tables, low, high) -> dict:
    """The accepted blocks of a segment."""
    done = subprocess.run([str(program), str(tables), ACCEPT, str(low), str(high)],
                          capture_output=True, text=True)
    if done.returncode:
        raise ArithmeticError(f"[{low}, {high}]: {done.stderr.strip()}")
    return json.loads(done.stdout)


def first_partition(low: float, high: float) -> list[tuple[float, float]]:
    edges = [low]
    while edges[-1] < high:
        width = 0.25 if edges[-1] < 4 else 2.0 ** floor(log2(edges[-1] / 12))
        edges.append(min(high, edges[-1] + width))
    return list(zip(edges, edges[1:], strict=False))


_tables = None


def _integer_block(task):
    from reproduce.nested_ols_certificate import integer

    global _tables
    directory, low, high = task
    if _tables is None:
        _tables = integer.Tables(directory)
    return integer.bound(_tables, low, high)


def run_integer(tables, jobs: int, program=None) -> list[dict]:
    """All segments; ``max_upper_bound`` is a multiple of 2**-30.

    With ``program``, the compiled int_cert74.c, otherwise with numpy, which takes much longer.
    """
    if program is None:
        print("no usable C compiler: the integer bounds are computed with numpy, which takes much "
              "longer", file=sys.stderr)
    result = [{"interval": [float(a), float(b)], "blocks": [], "evaluations": 0}
              for a, b in SEGMENTS]
    todo = [(i, block) for i, segment in enumerate(result)
            for block in first_partition(*segment["interval"])]
    with (ThreadPoolExecutor(jobs) if program else ProcessPoolExecutor(jobs)) as pool:
        while todo:
            if program:
                found = pool.map(lambda task: run_integer_c(program, tables, *task[1], 1), todo)
            else:
                found = pool.map(_integer_block, [(str(tables), *block) for _, block in todo])
            again = []
            for (i, (a, b)), value in zip(todo, found, strict=True):
                result[i]["evaluations"] += 1
                if Fraction(value, 1 << 30) <= Fraction(ACCEPT):
                    result[i]["blocks"].append([a, b, value / (1 << 30)])
                elif b - a <= 1 / 4096:
                    raise ArithmeticError(f"no bound near {a}")
                else:
                    again += [(i, (a, (a + b) / 2)), (i, ((a + b) / 2, b))]
            todo = again
    for segment in result:
        segment["blocks"].sort()
        worst = max(segment["blocks"], key=lambda block: block[2])
        segment["max_upper_bound"], segment["attained_on"] = worst[2], worst[:2]
    return result


def check_cover(segments) -> tuple[int, Fraction]:
    """The blocks fill [0, 64] without a gap; returns their number and the largest bound."""
    blocks = [block for segment in segments for block in segment["blocks"]]
    if blocks[0][0] != 0 or blocks[-1][1] != 64:
        raise ArithmeticError("the blocks do not reach from 0 to 64")
    for before, after in zip(blocks, blocks[1:], strict=False):
        if before[1] != after[0] or not before[0] < before[1]:
            raise ArithmeticError(f"a gap at {before[1]}")
    return len(blocks), max(Fraction(block[2]) for block in blocks)


def tail_bound() -> Fraction:
    """Bound for every tau >= 64.

    With r = Y^2 - A / 4, E r^2 = 4.  For X >= -4 the drifted variable t = X + tau is at least 60,
    and a miss implies |X + r / t| > z, which moves one normal tail by at most |r| / 60:
    p <= Q(4) + 2 Q(z) + 2 phi(z) / 60 + 4 / (8 60^2), where Q is the upper tail and |phi'| < 1/4.
    """
    z = exact("2.05")
    phi = gentab.exp_minus(z * z / 2) / gentab.ROOT_2PI
    series = term = z
    for n in range(1, 60):
        term = term * z * z / (2 * n + 1)
        series = series + term
    upper = exact(1) / 2 - phi * (series + gentab.Interval(0, term.high))
    total = (exact(1) / 2 - gentab.Phi0(4.0)) + 2 * upper + 2 * phi / 60 + exact(4) / (8 * 60**2)
    return Fraction(total.high, UNIT)


def rounded_up(value: Fraction, digits: int = 10) -> str:
    return f"0.{ceil(value * 10**digits):0{digits}d}"


def verify_in_integers(tables, jobs=None) -> tuple[int, int]:
    """Number of blocks on [0, 64] and the numerator over 2**30 of the largest integer bound."""
    with tempfile.TemporaryDirectory() as directory:
        segments = run_integer(tables, jobs or min(8, os.cpu_count() or 1),
                               compile_integer(directory))
    count, most = check_cover(segments)
    if not most < CLAIM:
        raise ArithmeticError("the integer bound on [0, 64] does not hold")
    return count, int(most * (1 << 30))


def certify(tables, method="auto", jobs=None) -> dict:
    """All bounds; raises ArithmeticError if one of them does not hold."""
    jobs = jobs or min(8, os.cpu_count() or 1)
    with tempfile.TemporaryDirectory() as directory:
        program = None if method == "integer" else compile_c(directory)
        if program is None and method == "c":
            raise RuntimeError("certv2.c cannot be compiled or run here; use --method integer")
        if program is None:
            segments = run_integer(tables, jobs, compile_integer(directory))
        else:
            with ThreadPoolExecutor(min(jobs, len(SEGMENTS))) as pool:
                segments = list(pool.map(lambda s: run_c(program, tables, *s), SEGMENTS))
    count, most = check_cover(segments)
    tail = tail_bound()
    null = lowD.lower_bound("2.77")
    for holds, what in [(most < CLAIM, "the bound on [0, 64]"), (tail < CLAIM, "the tail bound"),
                        (null > Fraction("0.05"), "the bound for the multiple 2.77"),
                        (Fraction(205, 277) < Fraction("0.7401"), "the ratio of the lengths")]:
        if not holds:
            raise ArithmeticError(f"{what} does not hold")
    return {"method": "integer" if program is None else "c", "segments": segments, "blocks": count,
            "max_upper_bound": rounded_up(most), "tail_upper_bound": rounded_up(tail),
            "fixed_multiple_2.77_miscoverage_lower_bound": lowD.rounded_down(null)}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--rebuild-tables", action="store_true",
                        help="compute the four tables anew and compare their SHA-256")
    parser.add_argument("--method", choices=["auto", "c", "integer"], default="auto",
                        help="auto: C with rounding upward, integers if that is not possible")
    parser.add_argument("--integer-verify", action="store_true",
                        help="bound all blocks once more in 64-bit integers")
    parser.add_argument("--second-method", action="store_true",
                        help="integrate in another order as well, needs scipy")
    parser.add_argument("--jobs", type=int, help="processes (default: up to 8)")
    parser.add_argument("--out", type=Path, help="write all blocks and bounds to a JSON file")
    args = parser.parse_args(argv)
    assert PI.low < PI.high
    try:
        with tempfile.TemporaryDirectory() as directory:
            tables = HERE / "tab"
            if args.rebuild_tables:
                tables = Path(directory)
                gentab.write(tables)
            for name in gentab.SHA256:
                gentab.read(tables / name)  # compares the hash
                state = "rebuilt" if args.rebuild_tables else "read"
                print(f"{state} {name:14} SHA-256 {gentab.SHA256[name]}", flush=True)
            result = certify(tables, args.method, args.jobs)
            integers = verify_in_integers(tables, args.jobs) if args.integer_verify else None
    except (ArithmeticError, ValueError, RuntimeError) as problem:
        print(f"FAIL: {problem}", file=sys.stderr)
        return 1
    print(f"\nbounds by {result['method']}, blocks of tau:")
    for segment in result["segments"]:
        low, high = segment["interval"]
        a, b = segment["attained_on"]
        print(f"  [{low:g}, {high:g}]: {len(segment['blocks'])} blocks, at most "
              f"{rounded_up(Fraction(segment['max_upper_bound']))}, on [{a:g}, {b:g}]")
    print(f"tau in [0, 64], {result['blocks']} blocks without a gap: "
          f"p <= {result['max_upper_bound']} < 0.04358")
    if integers:
        count, most = integers
        print(f"64-bit integers: {count} blocks without a gap, p <= {most:,} / 2^30 = "
              f"{rounded_up(Fraction(most, 1 << 30))} < 0.04358")
    print(f"tau >= 64: p <= {result['tail_upper_bound']} < 0.04358")
    print("estimate +- 2.77 sqrt(D / N) at tau = 0: miscoverage >= "
          f"{result['fixed_multiple_2.77_miscoverage_lower_bound']} > 0.05")
    print("so a fixed multiple that is valid here is above 2.77, and 2.05 / 2.77 < 0.7401")
    print("model: five folds, N(0, 1) features and errors, 3 common and 2 added variables; with "
          "the theorem of the\npaper, limsup over N of the worst miscoverage over "
          "||beta||_2 <= 1 is at most 4.358%")
    if args.second_method:
        from reproduce.nested_ols_certificate import cert2

        with ProcessPoolExecutor(args.jobs or 4) as pool:
            parts = list(pool.map(cert2.part, range(len(cert2.PARTS))))
        value, a, b = max(parts)
        print(f"second method: p <= {value:.6f} on [0, 64], largest on [{a:g}, {b:g}]")
        if not value < 0.05:
            return 1
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    print("PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
