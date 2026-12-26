"""Common style of the figures: vector PDF at print size, set in the text font of the paper.

Orange circles are the conventional interval, blue squares are the interval of this package, black
lines are theory. Shape and line style repeat the colour code, so the figures survive black and
white printing. LaTeX sets the text if it is installed; otherwise matplotlib does.
"""

from __future__ import annotations

import re
import shutil
from collections.abc import Callable
from pathlib import Path

CONVENTIONAL, OURS = "#E2711D", "#1B4F9C"
CONVENTIONAL_TEXT = "#B04A08"  # darker, for words
CONVENTIONAL_LIGHT, OURS_LIGHT = "#F9DCC6", "#CBD9EE"  # for areas
INK, MUTED, BAND = "#1A1A1A", "#595959", "#E9E9E9"
GREY, LIGHT_GREY, SIMULATED = "#6E6E6E", "#9A9A9A", "#157F74"
WIDTH = 6.75  # inches, two columns
NOMINAL = {"color": MUTED, "lw": 0.8, "ls": (0, (4, 2.6)), "zorder": 1}

_STYLE = {
    "font.family": "serif", "font.serif": ["Times New Roman", "Times", "STIXGeneral"],
    "mathtext.fontset": "stix", "font.size": 8.5, "axes.labelsize": 9, "axes.titlesize": 9.5,
    "xtick.labelsize": 8, "ytick.labelsize": 8, "legend.fontsize": 8.5, "legend.frameon": False,
    "axes.linewidth": 0.6, "axes.edgecolor": INK, "axes.labelcolor": INK, "text.color": INK,
    "xtick.color": INK, "ytick.color": INK, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
    "xtick.major.size": 2.6, "ytick.major.size": 2.6, "xtick.minor.size": 1.5,
    "xtick.major.pad": 2.4, "ytick.major.pad": 2.4, "axes.titlelocation": "left",
    "axes.titlepad": 5, "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42,
    "savefig.dpi": 200,  # of a PNG
}  # fmt: skip
_TEX = {
    "text.usetex": True,
    "text.latex.preamble": r"\usepackage{times}\usepackage{amsmath,amssymb}"
    + "".join(rf"\DeclareMathSizes{{{s}}}{{{s}}}{{7}}{{7}}" for s in ("8", "8.5", "9", "9.5")),
}


class Sheet:
    """A figure addressed in inches from its lower left corner."""

    def __init__(self, height: float, width: float, tex: bool):
        from matplotlib import pyplot as plt

        self.height, self.width, self.tex = height, width, tex
        self.figure = plt.figure(figsize=(width, height))

    def box(self, x, y, w, h, **options):
        """Axes with lower left corner ``(x, y)``."""
        return self.figure.add_axes(
            [x / self.width, y / self.height, w / self.width, h / self.height], **options)

    def text(self, words: str) -> str:
        """LaTeX source as it is, or its plain form if LaTeX is not in use."""
        if self.tex:
            return words
        words = re.sub(r"\\textbf\{([^}]*)\}", r"\1", words)
        return words.replace(r"\%", "%").replace("{,}", ",").replace("--", "\N{EN DASH}")

    def put(self, x, y, words, **options):
        """Text at a position in inches."""
        self.figure.text(x / self.width, y / self.height, self.text(words), **options)

    def percent(self, axis, ticks, labels=True, fmt=r"{:g}\%"):
        """Ticks of one axis, for instance ``ax.yaxis``, in percent."""
        axis.set_ticks(ticks, [self.text(fmt.format(v)) if labels else "" for v in ticks])


def stack(ax, x, y, lines, gap=10.2, **options):
    """Several lines of text; ``(x, y)`` is the base line of the last one."""
    for i, line in enumerate(lines):
        ax.annotate(line, (x, y), xytext=(0, (len(lines) - 1 - i) * gap),
                    textcoords="offset points", va="baseline", **options)


def render(path: Path, draw: Callable[[Sheet], None], height: float, width: float = WIDTH) -> None:
    """Call ``draw(sheet)`` and write ``path``, a PDF or PNG, if matplotlib is installed."""
    try:
        import matplotlib
    except ImportError:
        print("matplotlib is not installed; the figure was not drawn (the table is complete)")
        return
    matplotlib.use("Agg")
    from matplotlib import pyplot as plt

    path.parent.mkdir(parents=True, exist_ok=True)
    for tex in (True, False) if shutil.which("latex") else (False,):
        with plt.rc_context({**_STYLE, **(_TEX if tex else {})}):
            sheet = Sheet(height, width, tex)
            try:
                draw(sheet)
                sheet.figure.savefig(path, metadata={"CreationDate": None})
            except RuntimeError:  # an incomplete LaTeX installation
                if not tex:
                    raise
                continue
            finally:
                plt.close(sheet.figure)
        break
    print(f"wrote {path}")
