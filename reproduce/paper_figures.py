"""The figures of the paper: their numbers, and the figures as editable vector slides.

    python reproduce/paper_figures.py                                  # check every plotted number
    python reproduce/paper_figures.py --render-pptx OUT                # and write four .pptx files
    python reproduce/paper_figures.py --render-pptx OUT --export-pdf   # and four .pdf files

It trains nothing.  The first command needs numpy and scipy only.  It computes the plotted numbers
from the files of ``frozen/``, whose SHA-256 is checked, and compares them with the paper:

- Figure 1, the mechanism: the factor 4.52, the two numerical examples, and Appendix C.2 parity
  counterexample ratio 11;
- Figure 2: 96 fresh settings 2x2 miscoverage attribution (64/96 to 4/96) and H2 loss-smoothness
  comparison across 0-1, Brier and log losses;
- the figure of the length against Q / D in the appendix, which is a formula;
- the figure of the 96 fresh settings, by the size of the lead, in the appendix.

Drawing needs python-pptx.  ``--export-pdf`` also needs LibreOffice and pdfcrop, and gives the look
of the paper if the font Liberation Sans is installed.
"""

from __future__ import annotations

import argparse
import itertools
import math
import shutil
import subprocess
import sys
import tempfile
import zipfile
from fractions import Fraction
from pathlib import Path

import numpy as np

if __package__ in (None, ""):  # started as a file
    sys.path[:0] = [str(Path(__file__).resolve().parents[1] / name) for name in ("", "src")]

from cvtrace.core import mu_bound, mu_limit
from reproduce import _calls, paired_decisions
from reproduce._calls import CRITICAL, Z

FIXED = math.sqrt(1 + 10 / 9)  # the fixed multiple for ten folds, 1.453
FILES = {
    "figure_1": "fig1-overlap-mechanism",
    "figure_2": "fig2-coverage-and-smoothness",
    "figure_3": "figA3-width-against-reading",
    "figure_4": "figA4-fresh-96-settings",
}


def half_variance(changes) -> Fraction:
    """v: half the sample variance of the changes on the shared rows of a fold."""
    mean = Fraction(sum(changes), len(changes))
    return sum((x - mean) ** 2 for x in changes) / (2 * (len(changes) - 1))


def whole(value: Fraction) -> int | Fraction:
    return int(value) if value == int(value) else value


def parity_flip() -> tuple[Fraction, Fraction, Fraction]:
    """Means of D, of Q and of N times the squared error over all 2^16 data sets with two folds of
    four rows, for two learners that predict the parity s of their training rows and its opposite.
    The loss difference of a row is -s y, and the target is zero."""
    folds, new = ((0, 1, 2, 3), (4, 5, 6, 7)), (0, 1, 4, 5)
    labels = list(itertools.product((-1, 1), repeat=8))
    totals = [Fraction(0)] * 3
    # given the three parities, the features do not matter: count them first
    signs: dict[tuple[int, ...], int] = {}
    for x in labels:
        key = (
            math.prod(x[4:]),
            math.prod(x[:4]),
            math.prod(x[i] for i in range(8) if i not in new),
        )
        signs[key] = signs.get(key, 0) + 1
    for (first, second, extra), times in signs.items():
        for y in labels:
            old = [-(first if i < 4 else second) * y[i] for i in range(8)]
            within = sum(2 * half_variance([old[i] for i in fold]) for fold in folds) / 2
            reading = sum(
                half_variance([-extra * y[i] - old[i] for i in fold if i in new]) for fold in folds
            )
            for i, value in enumerate((within, reading, Fraction(sum(old) ** 2, 8))):
                totals[i] += times * value
    return tuple(total / 4**8 for total in totals)


def mechanism(check) -> dict:
    print("Figure 1 mechanism and Appendix C.2 parity counterexample")
    factor = 1 + mu_bound(10, 200)
    check("1 + mu for ten folds of 200 rows", round(factor, 6), 4.516494)
    check(
        "v for the changes (+2, +2) and (+1, +3)",
        tuple(map(whole, (half_variance([2, 2]), half_variance([1, 3])))),
        (0, 1),
    )
    check(
        "an additive shift changes all rows by the same number: v",
        whole(half_variance([7] * 20)),
        0,
    )
    within, reading, variance = parity_flip()
    check(
        "parity flip, all 65,536 data sets with K = 2 and b = 4: means of D, Q and N error^2",
        tuple(map(whole, (within, reading, variance))),
        (1, 2, 1),
    )
    # the parities differ with probability 1/2, then a change is +-2, variance 4: E v = 1, E Q = K
    folds = 10
    parity = 1 + folds * Fraction(1, 2) * Fraction(4, 2)
    check("parity flip, ratio of the means (D + Q) / V for ten folds", whole(parity), 11)
    return {"factor": factor, "parity": int(parity)}


def coverage_and_smoothness(check) -> dict:
    print(
        "Figure 2 (a) 96 fresh settings 2x2 miscoverage attribution; "
        "(b) H2 identical predictions across 0-1, Brier and log losses"
    )
    attr = paired_decisions.coverage_attribution()
    for name, stated in paired_decisions.COVERAGE_2X2.items():
        check(f"96 settings, {name} (flagged, misses, miscov %)", attr["rows"][name], stated)
    check(
        "2x2 flagged settings (D@1.96, D@2.05, D+Q@1.96, OneFit)",
        attr["flags_2x2"],
        (64, 46, 5, 4),
    )
    check(
        "64 naive-flagged settings: naive -> OneFit misses, drop %, cleared, <=5%",
        (
            *attr["flagged_64_misses"],
            attr["flagged_64_drop_pct"],
            attr["cleared_of_64"],
            attr["reaching_5pct_of_64"],
        ),
        (2541, 762, 70.0, 60, 58),
    )
    check("all 64 naive-flagged settings lowered by OneFit", attr["all_64_lowered"], True)
    check(
        "OneFit leaves the exact same 4 settings flagged as Finite-b Guar.",
        attr["same_flagged_as_guar"],
        True,
    )

    data = paired_decisions.seven_pairs()
    stated_h2 = {
        "0-1": ((1.231, 0.689, 2.542), (818, 0, 28), (976, 0, 25)),
        "Brier": ((0.129, 0.096, 0.190), (1388, 1, 62), (1184, 1, 12)),
        "log": ((0.129, 0.095, 0.189), (1389, 1, 61), (1183, 1, 12)),
    }
    h2_rows = []
    for loss, (quartiles, of_stated, fx_stated) in stated_h2.items():
        at = (data["pair"] == "H2") & (data["loss"] == loss)
        calls = paired_decisions.scored(data, at)
        w, r = data["within"][at], data["reading"][at]
        q25, q50, q75 = (
            round(float(x), 3) for x in np.percentile(r[w > 0] / w[w > 0], [25, 50, 75])
        )
        of_counts = _calls.count(calls["OneFit"], names=paired_decisions.ALL)
        fx_counts = _calls.count(calls["fixed multiple"], names=paired_decisions.ALL)
        check(f"H2 {loss}, Q / D median and IQR (q50, q25, q75)", (q50, q25, q75), quartiles)
        check(f"H2 {loss}, OneFit (correct, wrong, miss)", of_counts, of_stated)
        check(f"H2 {loss}, fixed multiple (correct, wrong, miss)", fx_counts, fx_stated)
        h2_rows.append(
            {
                "loss": loss,
                "q25": q25,
                "q50": q50,
                "q75": q75,
                "onefit": of_counts,
                "fixed": fx_counts,
            }
        )
    return {"attribution": attr["rows"], "h2": h2_rows}


def widths(check) -> dict:
    print(
        "Appendix, length of OneFit divided by that of the usual interval: "
        "(2.05 / 1.96) sqrt(1 + Q / D)"
    )
    limit = math.sqrt(1 + mu_limit(10))
    crossings = [(Z * multiple / CRITICAL) ** 2 - 1 for multiple in (1.25, FIXED, limit)]
    check("multiple with the guarantee for long folds", round(limit, 4), 2.1231)
    check(
        "Q / D at which the length equals 1.25, 1.453 and this limit",
        [round(x, 3) for x in crossings],
        [0.428, 0.93, 3.12],
    )
    check(
        "the second one with the rounded 1.453 and more digits",
        round((Z * 1.453 / CRITICAL) ** 2 - 1, 5),
        0.92983,
    )
    check(
        "and for the guarantee with folds of 200 rows",
        round((Z / CRITICAL) ** 2 * (1 + mu_bound(10, 200)) - 1, 3),
        3.128,
    )
    return {
        "z": round(Z, 6),
        "critical": CRITICAL,
        "fixed": FIXED,
        "limit": round(limit, 6),
        "crossings": crossings,
    }


def fresh_settings(check) -> dict:
    print("Appendix, 96 fresh settings of 300 comparisons, scored by the sign")
    settings: dict[tuple[str, ...], dict] = {}
    for row in _calls.table("confirm96_settings.csv"):
        key = tuple(row[name] for name in ("data", "learner", "detail", "folds", "rows"))
        settings.setdefault(key, {})[row["interval"]] = row
    points = []
    for rows in settings.values():
        one, fixed = rows["one more fit"], rows["fixed inflation"]
        points.append(
            (
                float(fixed["lead"]),
                *(int(one[name]) - int(fixed[name]) for name in ("right", "wrong")),
            )
        )
    points.sort()
    totals = [
        sum(int(rows[rule][name]) for rows in settings.values())
        for rule in ("one more fit", "fixed inflation")
        for name in ("right", "wrong")
    ]
    check(
        "settings, and correct and wrong calls of OneFit and of the fixed multiple",
        (len(points), *totals),
        (96, 8584, 55, 8872, 115),
    )
    d = paired_decisions.fresh_settings()
    scored = paired_decisions.scored(d)
    again = [
        _calls.count(scored[rule], names=("sign_right", "sign_wrong"))
        for rule in ("OneFit", "fixed multiple")
    ]
    check("the same totals from the 28,800 comparisons", again, [(8584, 55), (8872, 115)])
    low, high = [p for p in points if p[0] < 1.45], [p for p in points if p[0] > 4.45]
    check(
        "settings with a small and with a large lead, and none between",
        (len(low), len(high)),
        (68, 28),
    )
    check(
        "largest small lead and smallest large lead",
        (round(low[-1][0], 4), round(high[0][0], 4)),
        (1.4435, 4.4626),
    )
    sums = [sum(p[i] for p in part) for part in (low, high) for i in (1, 2)]
    check(
        "OneFit minus the fixed multiple, small leads: correct, wrong; large leads: correct, wrong",
        sums,
        [-240, -60, -48, 0],
    )
    signed = [f"{value}".replace("-", "\u2212") for value in sums]
    title = (
        f"96 fresh settings (300 trials/setting, sign-only): {len(low)} low "
        f"({signed[0]} corr., {signed[1]} wrg.), {len(high)} high "
        f"({signed[2]} corr., {signed[3]} wrg.)"
    )
    return {
        "settings": [(lead, right / 3.0, wrong / 3.0) for lead, right, wrong in points],
        "title": title,
    }


def render(figures: dict[str, dict], out: Path, pdf: bool) -> None:
    from reproduce import _figure_slides  # needs python-pptx

    out.mkdir(parents=True, exist_ok=True)
    for name, data in figures.items():
        slides = getattr(_figure_slides, name)(data)
        about = slides.core_properties
        about.author = about.last_modified_by = about.keywords = about.comments = ""
        about.title = FILES[name]
        path = out / f"{FILES[name]}.pptx"
        slides.save(path)
        with zipfile.ZipFile(path) as archive:
            assert not [n for n in archive.namelist() if n.startswith("ppt/media/")], (
                "a bitmap in the slide"
            )
        print(f"  wrote {path.name}, {len(slides.slides[0].shapes)} shapes")
        if pdf:
            with tempfile.TemporaryDirectory() as work:  # a profile of its own for LibreOffice
                subprocess.run(
                    [
                        "libreoffice",
                        f"-env:UserInstallation={Path(work).as_uri()}/profile",
                        "--headless",
                        "--convert-to",
                        "pdf",
                        "--outdir",
                        work,
                        str(path),
                    ],
                    check=True,
                    capture_output=True,
                )
                subprocess.run(
                    [
                        "pdfcrop",
                        "--margins",
                        "2",
                        str(Path(work) / f"{path.stem}.pdf"),
                        str(path.with_suffix(".pdf").resolve()),
                    ],
                    check=True,
                    capture_output=True,
                    cwd=work,
                )
            print(f"  wrote {path.stem}.pdf")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--verify-data", action="store_true", help="only check the numbers (default)"
    )
    parser.add_argument(
        "--render-pptx", type=Path, metavar="OUT", help="directory for the four slides"
    )
    parser.add_argument(
        "--export-pdf",
        action="store_true",
        help="also write PDF files, with LibreOffice and pdfcrop",
    )
    args = parser.parse_args(argv)
    if args.export_pdf and not args.render_pptx:
        parser.error("--export-pdf needs --render-pptx OUT")
    if args.export_pdf and not (shutil.which("libreoffice") and shutil.which("pdfcrop")):
        parser.error("--export-pdf needs libreoffice and pdfcrop")

    check = _calls.Checks()
    print("Stored files, SHA-256")
    for name in _calls.SHA256:
        check(name, _calls.frozen(name).name, name)
    parts = (mechanism, coverage_and_smoothness, widths, fresh_settings)
    figures = {name: part(check) for name, part in zip(FILES, parts, strict=True)}
    code = check.finish()
    if args.render_pptx and code == 0:
        try:
            render(figures, args.render_pptx, args.export_pdf)
        except ModuleNotFoundError as error:
            if error.name != "pptx":
                raise
            print("drawing needs python-pptx: pip install python-pptx", file=sys.stderr)
            return 1
    return code


if __name__ == "__main__":
    raise SystemExit(main())
