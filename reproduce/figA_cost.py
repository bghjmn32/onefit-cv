"""Supplementary figure: coverage of the intervals of ``tab2_matched_cost`` against their cost.

The script draws the CSV file of ``tab2_matched_cost`` and runs no experiment of its own. Without
that file it first makes one with the same options.

    python -m reproduce.figA_cost --smoke
    python -m reproduce.figA_cost --full --jobs 16 --download
"""

from __future__ import annotations

import csv
import sys
import time
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, show  # isort: skip

from reproduce import tab2_matched_cost
from reproduce._figures import CONVENTIONAL, GREY, LIGHT_GREY, NOMINAL, OURS, WIDTH, render

FAMILIES = (  # label, methods of the table joined by a line, colour, marker, line style, open
    ("ours", ("cross-fold, one round", "cross-fold, two rounds"), OURS, "s", "-", False),
    ("ours, closed form", ("cross-fold, closed form",), OURS, "D", "", False),
    ("ours, losses only", ("echo_bar, 2 extra models", "echo_bar, 4 extra models"), OURS, "s",
     (0, (3, 1.6)), True),
    ("conventional, repeated", ("conventional", "ten repeats, conventional"), CONVENTIONAL, "o",
     "-", False),
    ("conventional, widened", ("conventional x worst factor",), CONVENTIONAL, "o", "", True),
    ("Nadeau--Bengio $t$", ("Nadeau-Bengio t",), LIGHT_GREY, "v", "", False),
    ("between-fold $t$", ("between-fold t",), LIGHT_GREY, "P", "", False),
    ("nested CV", ("nested, 1 repeat", "nested, 10 repeats"), GREY, "^", "-", False),
    ("five deletions per fold", ("five deletions per fold",), GREY, "x", "", False),
)


def read(path: Path) -> dict[str, dict[str, tuple[float, float]]]:
    """Runs and coverage in percent of every method, by setting."""
    settings: dict[str, dict[str, tuple[float, float]]] = {}
    with open(path, newline="") as handle:
        for row in csv.DictReader(handle):
            if not row["setting"].startswith("mean of"):
                settings.setdefault(row["setting"], {})[row["method"]] = (
                    float(row["runs"]), 100 * float(row["coverage"]))
    return settings


def draw(settings, columns: int = 4):
    lines = -(-(len(settings) + 1) // columns)
    low = min(78.0, *(c - 1.5 for s in settings.values() for _, c in s.values()))
    width, height, gap, left = 1.45, 1.21, 0.13, 0.44

    def options(colour, marker, style, hollow):
        return {"color": colour, "marker": marker, "ls": style, "lw": 1.3, "ms": 4.4,
                "mfc": "white" if hollow else colour,
                "mec": colour if hollow or marker == "x" else "white",
                "mew": 1.0 if hollow or marker == "x" else 0.5}

    def place(i):
        return left + i % columns * (width + gap), 0.50 + (lines - 1 - i // columns) * 1.69

    def panels(sheet):
        for i, (name, methods) in enumerate(settings.items()):
            ax = sheet.box(*place(i), width, height, xscale="log", xlim=(0.75, 40),
                           ylim=(low, 101.2))
            ax.axhline(95, **NOMINAL)
            for z, (_, members, *look) in enumerate(reversed(FAMILIES)):
                points = [methods[m] for m in members if m in methods]
                if points:
                    ax.plot(*zip(*points, strict=True), zorder=3 + z, clip_on=False,
                            **options(*look))
            ax.minorticks_off()
            ax.set_xticks([1, 2, 5, 10, 25], ["1", "2", "5", "10", "25"])
            step = 5 if low > 65 else 10
            sheet.percent(ax.yaxis, [t for t in range(0, 101, step) if t > low],
                          labels=i % columns == 0)
            ax.set_title(name[0].upper() + name[1:], fontsize=9, pad=4)
        x, y = place(len(settings))
        ax = sheet.box(x - 0.02, y - 0.24, WIDTH - x - 0.04, height + 0.44, xlim=(0, 1),
                       ylim=(len(FAMILIES) - 0.4, -0.6))
        ax.axis("off")
        for j, (label, _, *look) in enumerate(FAMILIES):
            ax.plot([0.02, 0.115, 0.21], [j] * 3, markevery=[1], **options(*look))
            ax.text(0.26, j, sheet.text(label), va="center", fontsize=8)
        sheet.put(left + min(len(settings), columns) * (width + gap) / 2, 0.09,
                  "Coverage against training cost, in cross-validation runs (log scale)",
                  fontsize=9, ha="center")

    return panels, 0.32 + 1.69 * lines


def main(argv=None) -> int:
    def options(parser):
        parser.add_argument("--download", action="store_true", help="fetch missing data sets")

    args, start = arguments(__doc__, argv, options), time.time()
    path = args.out / "tab2_matched_cost.csv"
    if path.exists():
        print(f"drawing the existing {path}")
    else:
        code = tab2_matched_cost.main(sys.argv[1:] if argv is None else argv)
        if code:
            return code
    settings = read(path)
    show([{"setting": s, "method": m, "runs": r, "coverage": c}
          for s, methods in settings.items() for m, (r, c) in methods.items()],
         {"setting": "<20s", "method": "<28s", "runs": "6.1f", "coverage": "8.1f"})
    drawing, height = draw(settings)
    render(args.out / "figA_cost.pdf", drawing, height)
    print(f"{time.time() - start:.0f} s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
