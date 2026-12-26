"""Seven error bars for repeated cross-validation, and how often they contain the true error.

    python -m reproduce.repeated_rounds
    python -m reproduce.repeated_rounds --figure repeated-cv.png

Nothing is trained. The file ``frozen/repeated_rounds.csv`` holds recorded results of 464 settings:
a learner, a table of data, 500 or 1,000 rows, a loss and a way to repeat. In every run the rows
were drawn from the table without replacement and all rounds were trained on them, every model with
a seed of its own. The true error is the average over the trained models of their mean loss on
4,000 to 12,000 other rows of the table. Each setting had 1,000 runs. The first 300 served to
choose between ways to build the interval, and the file counts the other 700.

A length is the average length of an interval, relative to that of the interval whose centre is the
same and whose variance is the true one. The column ``expected`` is the coverage of another target,
the average error over all training sets of this size. It is the target of
doi:10.1023/A:1024068626366, and not that of cvtrace.
"""

from __future__ import annotations

import csv
import sys
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, show  # isort: skip

import numpy as np

from reproduce._figures import (
    CONVENTIONAL,
    INK,
    LIGHT_GREY,
    OURS,
    OURS_LIGHT,
    WIDTH,
    render,
)

FROZEN = Path(__file__).resolve().parent / "frozen" / "repeated_rounds.csv"
BARS = {
    "round_averages": "spread of the round averages",
    "fold_scores": "spread of all fold scores",
    "row_averages": "average each row, then spread of rows",
    "one_round": "usual error bar of one round",
    "nadeau_bengio": "corrected $t$",
    "cvtrace": r"\textbf{cvtrace}",
    "cvtrace_bound": r"\textbf{cvtrace}, upper bound (few rounds)",
}
PLANS = ((10, 5), (10, 10), (5, 2), (2, 5))  # rounds and folds


def load() -> list[dict]:
    """One dictionary per setting."""
    text = ("learner", "data", "loss")
    with open(FROZEN, newline="", encoding="utf-8") as file:
        return [{k: v if k in text else float(v) for k, v in row.items()}
                for row in csv.DictReader(file)]


def summary(settings: list[dict], bar: str, target: str = "coverage") -> dict[str, float]:
    """Coverage in percent and relative length of an error bar over some settings."""
    covered, length, expected = (np.array([s[f"{bar}_{what}"] for s in settings])
                                 for what in (target, "length", "expected"))
    return {"coverage": covered.mean(), "median": np.median(covered), "lowest": covered.min(),
            "below 94": int(np.sum(covered < 94)), "length": length.mean(),
            "median length": np.median(length), "expected": expected.mean()}


def plan(settings: list[dict], rounds: int, folds: int) -> list[dict]:
    """The settings with ``rounds`` rounds of ``folds`` folds."""
    return [s for s in settings if (s["rounds"], s["folds"]) == (rounds, folds)]


def draw(settings: list[dict]):
    """The picture of the front page: a dot per setting, the black marks are medians."""
    left, wide, right, line, low, cut = 2.32, 3.12, 0.78, 0.27, 0.42, 80
    first, height = 0.4 * wide, line * len(BARS)

    def picture(sheet):
        rng = np.random.default_rng(0)
        axes = (sheet.box(left, low, first, height),  # coverage below the cut, above it, length
                sheet.box(left + first + 0.06, low, wide - first, height),
                sheet.box(left + wide + 0.22, low, right, height))
        limits, ticks = ((0, cut), (cut, 100.4), (0.12, 3.2)), (
            (0, 20, 40, 60, 80), (85, 90, 95, 100), (0.2, 0.5, 1, 2))
        axes[2].set_xscale("log")
        for ax, limit, tick in zip(axes, limits, ticks, strict=True):
            ax.set(xlim=limit, ylim=(-0.5, len(BARS) - 0.5), yticks=[])
            ax.set_xticks(tick, [f"{x:g}" for x in tick])
            ax.minorticks_off()
            ax.axhspan(-0.5, 1.5, color=OURS_LIGHT, alpha=0.45, lw=0, zorder=0)
            ax.spines["left"].set_visible(False)
        for ax, x in ((axes[0], 1), (axes[1], 0)):  # where the scale changes
            ax.plot([x, x], [0, 1], transform=ax.transAxes, color=LIGHT_GREY, lw=0.6,
                    ls=(0, (1, 2)), clip_on=False)
        axes[1].axvline(95, color=INK, lw=1, zorder=1)
        axes[2].axvline(1, color=INK, lw=0.6, ls=(0, (4, 2.6)), zorder=1)

        for i, (bar, name) in enumerate(BARS.items()):
            y, ours = len(BARS) - 1 - i, bar.startswith("cvtrace")
            color, words = (OURS, OURS) if ours else (CONVENTIONAL, INK)
            covered = np.clip([s[f"{bar}_coverage"] for s in settings], 0, 100)
            place, middle = y + rng.uniform(-0.31, 0.31, len(covered)), np.median(covered)
            dots = {"color": color, "ms": 2.3, "alpha": 0.4, "mew": 0} if ours else {
                "color": color, "ms": 2.5, "alpha": 0.7, "mew": 0.45, "mfc": "none"}
            for ax, seen in ((axes[0], covered < cut), (axes[1], covered >= cut)):
                ax.plot(covered[seen], place[seen], "o", clip_on=False, zorder=3, **dots)
            axes[int(middle >= cut)].plot([middle] * 2, [y - 0.4, y + 0.4], color=INK, lw=1.8,
                                          solid_capstyle="butt", zorder=4)
            short, usual, long = np.quantile([s[f"{bar}_length"] for s in settings],
                                             (0.05, 0.5, 0.95))
            axes[2].plot([max(short, 0.12), long], [y, y], color=color, lw=1.2, zorder=2)
            axes[2].plot(usual, y, "o", color=color, ms=3.8, mew=0.9, zorder=3,
                         mfc=color if ours else "white")
            row = low + line * (y + 0.5)
            sheet.put(0.02, row, name, va="center", color=words)
            sheet.put(WIDTH - 0.02, row, f"{usual:.2f}", va="center", ha="right", color=words)

        words = r"how often the 95\% interval contains the true error (\%)"
        sheet.put(left + wide / 2, 0.085, words, ha="center", va="center", fontsize=9)
        sheet.put(left + wide + 0.22 + right / 2, 0.085, "length / ideal", ha="center",
                  va="center", fontsize=9)
        promised = left + first + 0.06 + (wide - first) * (95 - cut) / (100.4 - cut)
        sheet.put(promised, low + height + 0.04, r"\textbf{promised: 95\%}", ha="center")

    return picture, low + height + 0.2


def main(argv=None) -> int:
    """Print the tables for all settings and for every way to repeat; draw the picture if asked."""
    def options(parser):
        parser.add_argument("--figure", type=Path, help="also draw the picture, as PDF or PNG")

    args, settings = arguments(__doc__, argv, options), load()
    columns = {"error bar": "<38s", "coverage": "5.1f", "median": "5.1f", "lowest": "5.1f",
               "below 94": "3d", "length": "5.2f", "median length": "5.2f", "expected": "5.1f"}
    for name, some in (("All", settings), *(
            (f"{r} rounds of {k} folds,", plan(settings, r, k)) for r, k in PLANS)):
        print(f"{name} {len(some)} settings")
        show([{"error bar": BARS[bar].replace(r"\textbf{cvtrace}", "cvtrace").replace("$", "")}
              | summary(some, bar) for bar in BARS], columns)
        print()
    print("coverage, median, lowest: of the settings, in percent. below 94: number of settings.\n"
          "length: relative to the interval with the true variance. expected: coverage of the\n"
          "average error over all training sets, the target of the corrected t.")
    if args.figure:
        render(args.figure, *draw(settings))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
