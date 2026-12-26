"""Drawing of the figures of the paper as slides with editable shapes, for ``paper_figures.py``.

This module needs python-pptx.  Every function takes the numbers that ``paper_figures.py`` computed
and returns a presentation with one slide of the size of the figure; there is no bitmap in it.
All positions are in inches.
"""

from __future__ import annotations

import math

from pptx import Presentation
from pptx.dml.color import RGBColor
from pptx.enum.shapes import MSO_CONNECTOR, MSO_SHAPE
from pptx.enum.text import MSO_ANCHOR, PP_ALIGN
from pptx.oxml import parse_xml
from pptx.util import Inches, Pt

DRAWING = 'xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main"'
FONT_EN = "Liberation Sans"
C_DARK = RGBColor(24, 27, 32)
C_SUB = RGBColor(51, 56, 66)
C_MUT = RGBColor(90, 98, 110)
C_BLUE = RGBColor(0, 102, 164)
C_LBLUE = RGBColor(232, 243, 250)
C_MBLUE = RGBColor(124, 185, 232)
C_ORANGE = RGBColor(200, 82, 0)
C_GOLD = RGBColor(230, 159, 0)
C_LORANGE = RGBColor(255, 245, 238)
C_GREEN = RGBColor(0, 135, 100)
C_LGREEN = RGBColor(231, 247, 241)
C_PURPLE = RGBColor(122, 81, 149)
C_GRAY = RGBColor(102, 110, 122)
C_LGRAY = RGBColor(243, 244, 246)
C_GRID = RGBColor(223, 227, 232)
C_DIV = RGBColor(208, 213, 221)
C_GAP = RGBColor(235, 238, 242)
C_WHITE = RGBColor(255, 255, 255)
C_BLACK = RGBColor(17, 17, 17)


def clear_shadow(shape):
    """Shapes have no shadow."""
    shape.shadow.inherit = False
    el = shape._element
    spPr = el.spPr
    for child in list(spPr):
        if child.tag.endswith("effectLst"):
            spPr.remove(child)
    spPr.append(
        parse_xml('<a:effectLst xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main"/>')
    )
    for style in el.findall("{http://schemas.openxmlformats.org/presentationml/2006/main}style"):
        for ef in style.findall("{http://schemas.openxmlformats.org/drawingml/2006/main}effectRef"):
            ef.set("idx", "0")


def set_dash(shape, val="dash"):
    """Dashed line."""
    ln = shape.line._get_or_add_ln()
    for child in list(ln):
        if child.tag.endswith("prstDash"):
            ln.remove(child)
    ln.append(parse_xml(f'<a:prstDash {DRAWING} val="{val}"/>'))


def set_fill_alpha(shape, alpha_pct):
    """Opacity of the fill, in percent."""
    spPr = shape._element.spPr
    for sf in spPr.findall("{http://schemas.openxmlformats.org/drawingml/2006/main}solidFill"):
        for clr in sf:
            for ch in list(clr):
                if ch.tag.endswith("alpha"):
                    clr.remove(ch)
            clr.append(parse_xml(f'<a:alpha {DRAWING} val="{int(alpha_pct * 1000)}"/>'))


def add_box(
    slide,
    x,
    y,
    w,
    h,
    fill_rgb,
    line_rgb,
    lw_pt=1.0,
    shape_type=MSO_SHAPE.ROUNDED_RECTANGLE,
    dashed=None,
    radius=0.08,
    alpha_pct=None,
    rot=0.0,
):
    shp = slide.shapes.add_shape(shape_type, Inches(x), Inches(y), Inches(w), Inches(h))
    if shape_type == MSO_SHAPE.ROUNDED_RECTANGLE and len(shp.adjustments) > 0:
        shp.adjustments[0] = radius
    if fill_rgb is None:
        shp.fill.background()
    else:
        shp.fill.solid()
        shp.fill.fore_color.rgb = fill_rgb
        if alpha_pct is not None:
            set_fill_alpha(shp, alpha_pct)
    if line_rgb is None:
        shp.line.fill.background()
    else:
        shp.line.color.rgb = line_rgb
        shp.line.width = Pt(lw_pt)
        if dashed:
            set_dash(shp, dashed if isinstance(dashed, str) else "dash")
    if rot:
        shp.rotation = rot
    clear_shadow(shp)
    return shp


def add_line(slide, x1, y1, x2, y2, color, lw_pt=0.9, dashed=None):
    conn = slide.shapes.add_connector(
        MSO_CONNECTOR.STRAIGHT, Inches(x1), Inches(y1), Inches(x2), Inches(y2)
    )
    conn.line.color.rgb = color
    conn.line.width = Pt(lw_pt)
    if dashed:
        set_dash(conn, dashed if isinstance(dashed, str) else "dash")
    clear_shadow(conn)
    return conn


def add_text(
    slide,
    x,
    y,
    w,
    h,
    runs,
    align=PP_ALIGN.LEFT,
    valign=MSO_ANCHOR.TOP,
    line_spacing=1.08,
    rot=0.0,
    margins=(0.015, 0.015, 0.005, 0.005),
    font_name=FONT_EN,
):
    tb = slide.shapes.add_textbox(Inches(x), Inches(y), Inches(w), Inches(h))
    tf = tb.text_frame
    tf.word_wrap = True
    tf.margin_left = Inches(margins[0])
    tf.margin_right = Inches(margins[1])
    tf.margin_top = Inches(margins[2])
    tf.margin_bottom = Inches(margins[3])
    tf.vertical_anchor = valign
    for p_idx, p_runs in enumerate(runs):
        p = tf.paragraphs[0] if p_idx == 0 else tf.add_paragraph()
        p.alignment = align
        p.line_spacing = line_spacing
        for spec in p_runs:
            txt, sz, bold, italic, color = spec[:5]
            baseline = spec[5] if len(spec) > 5 else None
            r = p.add_run()
            r.text = txt
            r.font.name = font_name
            r.font.size = Pt(sz)
            r.font.bold = bold
            r.font.italic = italic
            r.font.color.rgb = color
            if baseline is not None:
                r._r.get_or_add_rPr().set("baseline", str(baseline))
    if rot:
        tb.rotation = rot
    return tb


def add_marker(slide, cx, cy, size_in, kind, fill_rgb, edge_rgb, lw_pt=0.9, alpha_pct=None):
    r = size_in / 2.0
    if kind == "o":
        return add_box(
            slide,
            cx - r,
            cy - r,
            size_in,
            size_in,
            fill_rgb,
            edge_rgb,
            lw_pt=lw_pt,
            shape_type=MSO_SHAPE.OVAL,
            alpha_pct=alpha_pct,
        )
    if kind == "s":
        return add_box(
            slide,
            cx - r,
            cy - r,
            size_in,
            size_in,
            fill_rgb,
            edge_rgb,
            lw_pt=lw_pt,
            shape_type=MSO_SHAPE.RECTANGLE,
            alpha_pct=alpha_pct,
        )
    if kind == "D":
        return add_box(
            slide,
            cx - r,
            cy - r,
            size_in,
            size_in,
            fill_rgb,
            edge_rgb,
            lw_pt=lw_pt,
            shape_type=MSO_SHAPE.DIAMOND,
            alpha_pct=alpha_pct,
        )
    if kind == "^":
        return add_box(
            slide,
            cx - r,
            cy - r,
            size_in,
            size_in,
            fill_rgb,
            edge_rgb,
            lw_pt=lw_pt,
            shape_type=MSO_SHAPE.ISOSCELES_TRIANGLE,
            alpha_pct=alpha_pct,
        )
    if kind == ">":
        return add_box(
            slide,
            cx - r,
            cy - r,
            size_in,
            size_in,
            fill_rgb,
            edge_rgb,
            lw_pt=lw_pt,
            shape_type=MSO_SHAPE.ISOSCELES_TRIANGLE,
            alpha_pct=alpha_pct,
            rot=90.0,
        )
    if kind == "x":
        d = r * 0.85
        add_line(slide, cx - d, cy - d, cx + d, cy + d, edge_rgb, lw_pt=lw_pt)
        add_line(slide, cx - d, cy + d, cx + d, cy - d, edge_rgb, lw_pt=lw_pt)
        return None
    raise ValueError(f"Unknown marker kind: {kind}")


def add_errorbar(slide, x_lo, x_hi, py, color, lw_pt=1.5, cap_h=0.055):
    """Horizontal interval with caps."""
    add_line(slide, x_lo, py, x_hi, py, color, lw_pt=lw_pt)
    add_line(slide, x_lo, py - cap_h / 2.0, x_lo, py + cap_h / 2.0, color, lw_pt=1.1)
    add_line(slide, x_hi, py - cap_h / 2.0, x_hi, py + cap_h / 2.0, color, lw_pt=1.1)


def figure_1(data):
    """The mechanism: what the table cannot show, and what one overlapping fit shows."""
    fn = FONT_EN
    prs = Presentation()
    prs.slide_width = Inches(6.5)
    prs.slide_height = Inches(2.04)
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    add_box(slide, 0.0, 0.0, 6.5, 2.04, C_WHITE, None, shape_type=MSO_SHAPE.RECTANGLE)
    add_box(slide, 2.9, 0.04, 0.012, 1.96, C_DIV, None, shape_type=MSO_SHAPE.RECTANGLE)
    t_a = "(a) Single cross-validation table (no refitting)"
    add_text(slide, 0.04, 0.02, 2.82, 0.22, [[(t_a, 9.4, True, False, C_DARK)]], font_name=fn)
    fold_xs = [0.08, 0.8, 1.52, 2.08]
    fw, fh, fy = (0.64, 0.62, 0.28)
    for idx, fx in enumerate(fold_xs):
        if idx == 2:
            add_text(
                slide,
                fx,
                fy + 0.16,
                0.5,
                0.3,
                [[("···", 13.5, True, False, C_GRAY)]],
                align=PP_ALIGN.CENTER,
                valign=MSO_ANCHOR.MIDDLE,
                font_name=FONT_EN,
            )
            continue
        add_box(slide, fx, fy, fw, fh, C_LBLUE, C_BLUE, lw_pt=1.0, radius=0.12)
        sub = str(idx + 1) if idx < 2 else "K"
        lbl_f = "Fold "
        add_text(
            slide,
            fx,
            fy + 0.02,
            fw,
            0.2,
            [
                [
                    (lbl_f, 9.0, True, False, C_BLUE),
                    ("I", 9.0, True, True, C_BLUE),
                    (sub, 9.0, True, False, C_BLUE, -22000),
                ]
            ],
            align=PP_ALIGN.CENTER,
            font_name=fn,
        )
        for ry in [0.24, 0.34, 0.44, 0.54]:
            add_box(
                slide,
                fx + 0.1,
                fy + ry,
                fw - 0.2,
                0.028,
                C_BLUE,
                None,
                shape_type=MSO_SHAPE.RECTANGLE,
            )
    add_text(
        slide,
        0.02,
        0.93,
        2.84,
        0.22,
        [
            [
                ("One score per point: ", 8.9, False, False, C_SUB),
                ("fold shift vs. coupling", 8.9, True, False, C_DARK),
            ]
        ],
        align=PP_ALIGN.CENTER,
        font_name=fn,
    )
    add_box(slide, 0.05, 1.19, 2.78, 0.8, C_LORANGE, C_ORANGE, lw_pt=1.1, dashed="dash", radius=0.1)
    add_text(
        slide,
        0.07,
        1.2,
        2.74,
        0.78,
        [
            [("Shifts (C=0) mimic cross-fold coupling", 8.8, True, False, C_ORANGE)],
            [
                ("Global E[V̂] ≥ V: ratio ≥ 1+μ", 8.8, True, False, C_DARK),
                ("K,b", 8.8, True, True, C_DARK, -22000),
                (f" ({data['factor']:.2f} at 10×200)", 8.8, False, False, C_DARK),
            ],
            [
                ("Fixed m", 8.8, False, False, C_SUB),
                ("K", 8.8, False, True, C_SUB, -22000),
                (" cannot adapt stable vs. unstable runs", 8.8, False, False, C_SUB),
            ],
        ],
        align=PP_ALIGN.CENTER,
        valign=MSO_ANCHOR.MIDDLE,
        line_spacing=1.08,
        font_name=fn,
    )
    t_b = "(b) Extra overlap fold I': differencing and centering"
    add_text(slide, 2.98, 0.02, 3.48, 0.22, [[(t_b, 9.4, True, False, C_DARK)]], font_name=fn)
    fw2, fh2, fy2 = (0.34, 0.62, 0.28)
    cols_b = [(3.01, "1"), (3.4, "2"), (3.76, None), (4.1, "K")]
    for fx, sub in cols_b:
        if sub is None:
            add_text(
                slide,
                fx,
                fy2 + 0.17,
                0.32,
                0.28,
                [[("···", 12.0, True, False, C_GRAY)]],
                align=PP_ALIGN.CENTER,
                valign=MSO_ANCHOR.MIDDLE,
                font_name=FONT_EN,
            )
            continue
        add_box(slide, fx, fy2, fw2, fh2, C_LGRAY, C_GRAY, lw_pt=0.85, radius=0.1)
        add_text(
            slide,
            fx,
            fy2 + 0.005,
            fw2,
            0.17,
            [[("I", 9.0, True, True, C_SUB), (sub, 9.0, True, False, C_SUB, -22000)]],
            align=PP_ALIGN.CENTER,
            margins=(0.0, 0.0, 0.0, 0.0),
            font_name=FONT_EN,
        )
        add_box(
            slide,
            fx + 0.025,
            fy2 + 0.21,
            fw2 - 0.05,
            0.36,
            C_LGREEN,
            C_GREEN,
            lw_pt=1.0,
            radius=0.1,
        )
        add_text(
            slide,
            fx + 0.015,
            fy2 + 0.215,
            fw2 - 0.03,
            0.35,
            [
                [("C", 9.0, True, True, C_GREEN), (sub, 9.0, True, False, C_GREEN, -22000)],
                [("≥2", 9.0, False, False, C_DARK)],
            ],
            align=PP_ALIGN.CENTER,
            valign=MSO_ANCHOR.MIDDLE,
            line_spacing=0.92,
            margins=(0.0, 0.0, 0.0, 0.0),
            font_name=FONT_EN,
        )
    add_box(
        slide,
        2.97,
        fy2 + 0.18,
        1.51,
        0.42,
        None,
        C_GREEN,
        lw_pt=1.2,
        dashed="dash",
        shape_type=MSO_SHAPE.RECTANGLE,
    )
    lbl_ov = "Extra fold I' (aₖ=|Cₖ|)"
    add_text(
        slide,
        2.94,
        0.93,
        1.58,
        0.22,
        [[(lbl_ov, 9.0, True, False, C_GREEN)]],
        align=PP_ALIGN.CENTER,
        font_name=fn,
    )
    add_box(slide, 4.52, 0.54, 0.16, 0.12, C_GREEN, None, shape_type=MSO_SHAPE.RIGHT_ARROW)
    add_box(slide, 4.71, 0.27, 1.75, 0.39, C_LBLUE, C_BLUE, lw_pt=0.95, radius=0.12)
    add_text(
        slide,
        4.73,
        0.28,
        1.71,
        0.37,
        [
            [("1. Same-point diff (i in Cₖ)", 8.9, True, False, C_BLUE)],
            [("eᵢ = d'ᵢ − dᵢ cancels point noise", 8.7, False, False, C_DARK)],
        ],
        align=PP_ALIGN.CENTER,
        valign=MSO_ANCHOR.MIDDLE,
        line_spacing=1.0,
        font_name=fn,
    )
    add_box(slide, 5.52, 0.67, 0.12, 0.07, C_BLUE, None, shape_type=MSO_SHAPE.DOWN_ARROW)
    add_box(slide, 4.71, 0.75, 1.75, 0.4, C_LGREEN, C_GREEN, lw_pt=0.95, radius=0.12)
    add_text(
        slide,
        4.73,
        0.76,
        1.71,
        0.38,
        [
            [("2. Center inside cell Cₖ", 9.0, True, False, C_GREEN)],
            [("(+2,+2)→vₖ=0, (+1,+3)→vₖ=1", 9.0, False, False, C_DARK)],
        ],
        align=PP_ALIGN.CENTER,
        valign=MSO_ANCHOR.MIDDLE,
        line_spacing=1.0,
        font_name=fn,
    )
    add_box(slide, 2.98, 1.19, 3.48, 0.8, C_LGREEN, C_GREEN, lw_pt=1.1, radius=0.1)
    add_text(
        slide,
        3.01,
        1.2,
        3.42,
        0.78,
        [
            [("Q = Σ wₖ vₖ,  global E[D̂ + Q] ≥ V  (wₖ ≥ 0)", 8.9, True, False, C_DARK)],
            [("Additive shifts: Q = 0,  E[D̂ + Q]/V = 1", 8.9, True, False, C_GREEN)],
            [
                ("Coupled folds: ", 8.7, False, False, C_SUB),
                ("E[Q] ≥ C", 8.7, True, False, C_BLUE),
                (" bounds covariance", 8.7, False, False, C_SUB),
            ],
        ],
        align=PP_ALIGN.CENTER,
        valign=MSO_ANCHOR.MIDDLE,
        line_spacing=1.08,
        font_name=fn,
    )
    return prs


def figure_2(data):
    """96 fresh settings 2x2 miscoverage attribution and H2 loss-smoothness comparison."""
    fn = FONT_EN
    prs = Presentation()
    prs.slide_width = Inches(6.60)
    prs.slide_height = Inches(2.36)
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    add_box(slide, 0.0, 0.0, 6.60, 2.36, C_WHITE, None, shape_type=MSO_SHAPE.RECTANGLE)
    add_box(slide, 3.36, 0.05, 0.012, 2.24, C_DIV, None, shape_type=MSO_SHAPE.RECTANGLE)

    add_text(
        slide,
        0.04,
        0.02,
        3.28,
        0.24,
        [[("(a) 96 fresh settings: miscoverage & flags", 10.1, True, False, C_DARK)]],
        font_name=fn,
    )
    ax0, ax1, ay0, ay1 = (1.36, 2.42, 0.34, 1.90)
    xmin_a, xmax_a = (0.0, 12.2)

    def xma(v):
        return ax0 + (v - xmin_a) / (xmax_a - xmin_a) * (ax1 - ax0)

    for tv in [0, 5, 10]:
        tx = xma(tv)
        add_line(
            slide,
            tx,
            ay0,
            tx,
            ay1,
            C_ORANGE if tv == 5 else C_GRID,
            lw_pt=1.05 if tv == 5 else 0.55,
            dashed="dash" if tv == 5 else None,
        )
        add_line(slide, tx, ay1, tx, ay1 + 0.04, C_DARK, lw_pt=0.8)
        add_text(
            slide,
            tx - 0.18,
            ay1 + 0.045,
            0.36,
            0.19,
            [[(str(tv), 9.6, tv == 5, False, C_ORANGE if tv == 5 else C_DARK)]],
            align=PP_ALIGN.CENTER,
            margins=(0, 0, 0, 0),
            font_name=FONT_EN,
        )
    add_line(slide, ax0, ay0, ax0, ay1, C_DARK, lw_pt=0.85)
    add_line(slide, ax0, ay1, ax1, ay1, C_DARK, lw_pt=0.85)

    attr = data["attribution"]
    row_specs = [
        ("D @ z975", "Within-fold (1.96)", C_ORANGE, C_ORANGE, 78, False),
        ("D @ 2.05", "Within-fold (2.05)", C_GOLD, C_GOLD, 78, False),
        ("D+Q @ z975", "Overlap Q (1.96)", C_MBLUE, C_BLUE, 85, False),
        ("OneFit D+Q @ 2.05", "OneFit (Q, 2.05)", C_BLUE, C_BLUE, 96, True),
        ("Fixed m_K", "Fixed m_K", C_LGRAY, C_DARK, 100, False),
        ("Finite-b Guar.", "No-refit guar.", C_GREEN, C_GREEN, 82, False),
    ]
    n_ra = len(row_specs)
    for idx, (key, rlab, fcol, ecol, alp, is_b) in enumerate(row_specs):
        flagged, _, val = attr[key]
        txt_r = f"{val:.1f}% ({flagged}/96)"
        py = ay0 + (idx + 0.5) * (ay1 - ay0) / n_ra
        add_line(slide, ax0 - 0.035, py, ax0, py, C_DARK, lw_pt=0.8)
        if "m_K" in rlab:
            pre, post = rlab.split("m_K")
            runs_l = [
                [
                    (pre, 9.6, False, False, C_DARK),
                    ("m", 9.6, False, True, C_DARK),
                    ("K", 9.6, False, True, C_DARK, -22000),
                    (post, 9.6, False, False, C_DARK),
                ]
            ]
        else:
            runs_l = [[(rlab, 9.6, is_b, False, C_BLUE if is_b else C_DARK)]]
        add_text(
            slide,
            0.01,
            py - 0.115,
            1.32,
            0.23,
            runs_l,
            align=PP_ALIGN.RIGHT,
            valign=MSO_ANCHOR.MIDDLE,
            margins=(0, 0.02, 0, 0),
            font_name=fn,
        )
        bw = max(xma(val) - ax0, 0.02)
        bh = 0.150
        add_box(
            slide,
            ax0,
            py - bh / 2.0,
            bw,
            bh,
            fcol,
            ecol,
            lw_pt=1.0,
            shape_type=MSO_SHAPE.RECTANGLE,
            alpha_pct=alp,
        )
        add_text(
            slide,
            2.45,
            py - 0.115,
            0.89,
            0.23,
            [[(txt_r, 9.6, is_b, False, C_BLUE if is_b else (C_ORANGE if idx == 0 else C_DARK))]],
            align=PP_ALIGN.LEFT,
            valign=MSO_ANCHOR.MIDDLE,
            margins=(0, 0, 0, 0),
            font_name=FONT_EN,
        )
    add_text(
        slide,
        0.18,
        2.11,
        3.12,
        0.22,
        [[("Miscoverage % (5% cap, flagged / 96)", 9.6, False, False, C_DARK)]],
        align=PP_ALIGN.CENTER,
        margins=(0, 0, 0, 0),
        font_name=fn,
    )

    add_text(
        slide,
        3.42,
        0.02,
        3.14,
        0.24,
        [[("(b) Identical H2 scores by loss (1,500)", 10.1, True, False, C_DARK)]],
        font_name=fn,
    )
    add_marker(slide, 4.18, 0.33, 0.064, "o", C_BLUE, C_BLUE, lw_pt=1.1)
    add_text(
        slide,
        4.24,
        0.23,
        1.16,
        0.20,
        [[("Median Q/D̂ (IQR)", 9.6, False, False, C_SUB)]],
        margins=(0, 0, 0, 0),
        font_name=fn,
    )
    add_box(
        slide,
        5.42,
        0.295,
        0.12,
        0.072,
        C_BLUE,
        C_BLUE,
        lw_pt=0.9,
        shape_type=MSO_SHAPE.RECTANGLE,
        alpha_pct=92,
    )
    add_marker(slide, 5.62, 0.33, 0.066, "D", C_WHITE, C_BLACK, lw_pt=1.1)
    add_text(
        slide,
        5.68,
        0.23,
        0.90,
        0.20,
        [[("OneFit / Fixed", 9.6, False, False, C_SUB)]],
        margins=(0, 0, 0, 0),
        font_name=fn,
    )
    b1x0, b1x1, by0, by1 = (4.12, 5.12, 0.48, 1.90)
    b2x0, b2x1 = (5.34, 6.14)

    def xmb1(v):
        return b1x0 + v / 2.75 * (b1x1 - b1x0)

    def xmb2(v):
        return b2x0 + v / 1550.0 * (b2x1 - b2x0)

    for tv in [0, 1, 2]:
        tx = xmb1(tv)
        add_line(slide, tx, by0, tx, by1, C_GRID, lw_pt=0.55)
        add_line(slide, tx, by1, tx, by1 + 0.04, C_DARK, lw_pt=0.8)
        add_text(
            slide,
            tx - 0.16,
            by1 + 0.045,
            0.32,
            0.19,
            [[(str(tv), 9.6, False, False, C_DARK)]],
            align=PP_ALIGN.CENTER,
            margins=(0, 0, 0, 0),
            font_name=FONT_EN,
        )
    add_line(slide, xmb1(0.93), by0, xmb1(0.93), by1, C_GRAY, lw_pt=0.95, dashed="sysDot")
    for tv, tl in [(0, "0"), (750, "750"), (1500, "1.5k")]:
        tx = xmb2(tv)
        add_line(slide, tx, by0, tx, by1, C_GRID, lw_pt=0.55)
        add_line(slide, tx, by1, tx, by1 + 0.04, C_DARK, lw_pt=0.8)
        add_text(
            slide,
            tx - 0.22,
            by1 + 0.045,
            0.44,
            0.19,
            [[(tl, 9.6, False, False, C_DARK)]],
            align=PP_ALIGN.CENTER,
            margins=(0, 0, 0, 0),
            font_name=FONT_EN,
        )
    add_line(slide, b1x0, by0, b1x0, by1, C_DARK, lw_pt=0.85)
    add_line(slide, b1x0, by1, b1x1, by1, C_DARK, lw_pt=0.85)
    add_line(slide, b2x0, by0, b2x0, by1, C_DARK, lw_pt=0.85)
    add_line(slide, b2x0, by1, b2x1, by1, C_DARK, lw_pt=0.85)

    labels_h2 = {"0-1": "0–1", "Brier": "Brier", "log": "Log"}
    for idx, row in enumerate(data["h2"]):
        is_sm = row["loss"] != "0-1"
        col = C_BLUE if is_sm else C_ORANGE
        py = by0 + (idx + 0.5) * (by1 - by0) / 3.0
        add_line(slide, b1x0 - 0.035, py, b1x0, py, C_DARK, lw_pt=0.8)
        add_line(slide, b2x0 - 0.035, py, b2x0, py, C_DARK, lw_pt=0.8)
        add_text(
            slide,
            3.39,
            py - 0.12,
            0.70,
            0.24,
            [[(labels_h2[row["loss"]], 9.6, is_sm, False, col if is_sm else C_DARK)]],
            align=PP_ALIGN.RIGHT,
            valign=MSO_ANCHOR.MIDDLE,
            margins=(0, 0.02, 0, 0),
            font_name=fn,
        )
        add_errorbar(slide, xmb1(row["q25"]), xmb1(row["q75"]), py, col, lw_pt=1.55, cap_h=0.055)
        add_marker(slide, xmb1(row["q50"]), py, 0.068, "o", col, col, lw_pt=1.1)
        qlbl = f"{row['q50']:.2f}"
        if idx == 0:
            add_text(
                slide,
                xmb1(row["q50"]) - 0.22,
                py - 0.25,
                0.48,
                0.19,
                [[(qlbl, 9.6, True, False, col)]],
                align=PP_ALIGN.CENTER,
                margins=(0, 0, 0, 0),
                font_name=FONT_EN,
            )
        else:
            add_text(
                slide,
                xmb1(row["q75"]) + 0.05,
                py - 0.115,
                0.48,
                0.23,
                [[(qlbl, 9.6, True, False, col)]],
                align=PP_ALIGN.LEFT,
                valign=MSO_ANCHOR.MIDDLE,
                margins=(0, 0, 0, 0),
                font_name=FONT_EN,
            )
        det_of, det_fx = row["onefit"][0], row["fixed"][0]
        bw2 = xmb2(det_of) - b2x0
        bh2 = 0.170
        add_box(
            slide,
            b2x0,
            py - bh2 / 2.0,
            bw2,
            bh2,
            col,
            col,
            lw_pt=1.0,
            shape_type=MSO_SHAPE.RECTANGLE,
            alpha_pct=88 if is_sm else 76,
        )
        add_marker(slide, xmb2(det_fx), py, 0.074, "D", C_WHITE, C_BLACK, lw_pt=1.2)
        add_text(
            slide,
            6.16,
            py - 0.115,
            0.43,
            0.23,
            [[(f"{det_of:,}", 9.6, is_sm, False, col if is_sm else C_DARK)]],
            align=PP_ALIGN.LEFT,
            valign=MSO_ANCHOR.MIDDLE,
            margins=(0, 0, 0, 0),
            font_name=FONT_EN,
        )
    add_text(
        slide,
        4.02,
        2.11,
        1.22,
        0.22,
        [[("Spread Q / D̂", 9.6, False, False, C_DARK)]],
        align=PP_ALIGN.CENTER,
        margins=(0, 0, 0, 0),
        font_name=fn,
    )
    add_text(
        slide,
        5.26,
        2.11,
        1.32,
        0.22,
        [[("Detections (/1.5k)", 9.6, False, False, C_DARK)]],
        align=PP_ALIGN.CENTER,
        margins=(0, 0, 0, 0),
        font_name=fn,
    )
    return prs


def figure_3(data):
    """Length of OneFit relative to the usual interval, by Q / D."""
    prs = Presentation()
    prs.slide_width = Inches(3.85)
    prs.slide_height = Inches(2.58)
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    add_box(slide, 0.0, 0.0, 3.85, 2.58, C_WHITE, None, shape_type=MSO_SHAPE.RECTANGLE)
    x0, x1, y0, y1 = (0.56, 3.73, 0.32, 2.04)
    xmin, xmax = (0.0, 6.0)
    ymin, ymax = (0.9, 3.0)

    def xm(v):
        return x0 + (v - xmin) / (xmax - xmin) * (x1 - x0)

    def ym(v):
        return y1 - (v - ymin) / (ymax - ymin) * (y1 - y0)

    for xv in [1, 2, 3, 4, 5, 6]:
        add_line(slide, xm(xv), y0, xm(xv), y1, C_GRID, lw_pt=0.5)
    for yv in [1.0, 1.5, 2.0, 2.5, 3.0]:
        add_line(slide, x0, ym(yv), x1, ym(yv), C_GRID, lw_pt=0.5)
    add_line(slide, x0, y0, x0, y1, C_DARK, lw_pt=0.9)
    add_line(slide, x0, y1, x1, y1, C_DARK, lw_pt=0.9)
    for xv in [0, 1, 2, 3, 4, 5, 6]:
        tx = xm(xv)
        add_line(slide, tx, y1, tx, y1 + 0.04, C_DARK, lw_pt=0.8)
        add_text(
            slide,
            tx - 0.16,
            y1 + 0.05,
            0.32,
            0.19,
            [[(str(xv), 8.6, False, False, C_DARK)]],
            align=PP_ALIGN.CENTER,
            margins=(0, 0, 0, 0),
        )
    for yv in [1.0, 1.5, 2.0, 2.5, 3.0]:
        ty = ym(yv)
        add_line(slide, x0 - 0.04, ty, x0, ty, C_DARK, lw_pt=0.8)
        add_text(
            slide,
            0.18,
            ty - 0.1,
            0.33,
            0.2,
            [[(f"{yv:.1f}", 8.6, False, False, C_DARK)]],
            align=PP_ALIGN.RIGHT,
            valign=MSO_ANCHOR.MIDDLE,
            margins=(0, 0, 0, 0),
        )
    Z, ZD = data["z"], data["critical"]
    fx = data["fixed"]
    marks = [
        (
            "1.25 (uncal. control)",
            1.25,
            C_GREEN,
            "dash",
            f"{data['crossings'][0]:.2f}",
            0.04,
            0.05,
            PP_ALIGN.LEFT,
            0.02,
        ),
        (
            "Fixed 1.453",
            fx,
            C_BLACK,
            "sysDot",
            f"{data['crossings'][1]:.2f}",
            -0.18,
            -0.22,
            PP_ALIGN.RIGHT,
            -0.2,
        ),
        (
            "Limit 2.123 (b→∞)",
            data["limit"],
            C_ORANGE,
            "dashDot",
            f"{data['crossings'][2]:.2f}",
            -0.16,
            -0.22,
            PP_ALIGN.RIGHT,
            0.02,
        ),
    ]
    for lbl, m, col, dsh, *_, y_ref_off in marks:
        cy = ym(m)
        add_line(slide, x0, cy, x1, cy, col, lw_pt=1.1, dashed=dsh)
        add_text(
            slide,
            x1 - 1.65,
            cy + y_ref_off,
            1.64,
            0.18,
            [[(lbl, 8.5, False, False, col)]],
            align=PP_ALIGN.RIGHT,
            margins=(0, 0.02, 0, 0),
        )
    n_pts = 60
    xs_c = [xmin + (xmax - xmin) * i / n_pts for i in range(n_pts + 1)]
    ys_c = [ZD / Z * math.sqrt(1.0 + x) for x in xs_c]
    fb = slide.shapes.build_freeform(Inches(xm(xs_c[0])), Inches(ym(ys_c[0])))
    fb.add_line_segments(
        [(Inches(xm(x)), Inches(ym(y))) for x, y in zip(xs_c[1:], ys_c[1:], strict=False)],
        close=False,
    )
    curve = fb.convert_to_shape()
    curve.fill.background()
    curve.line.color.rgb = C_BLUE
    curve.line.width = Pt(1.8)
    clear_shadow(curve)
    for _, m, _, _, clbl, dx_lbl, dy_lbl, hal, _ in marks:
        cx_val = (Z * m / ZD) ** 2 - 1.0
        cx_in, cy_in = (xm(cx_val), ym(m))
        add_marker(slide, cx_in, cy_in, 0.08, "o", C_BLUE, C_WHITE, lw_pt=1.0)
        bx = cx_in + dx_lbl if hal == PP_ALIGN.LEFT else cx_in - 0.44
        add_text(
            slide,
            bx,
            cy_in + dy_lbl,
            0.42,
            0.18,
            [[(clbl, 8.6, True, False, C_DARK)]],
            align=hal,
            margins=(0, 0, 0, 0),
        )
    add_text(
        slide,
        1.02,
        0.4,
        2.4,
        0.22,
        [[("OneFit: (2.05 / z₀.₉₇₅)(1+x)¹/²", 8.7, True, False, C_BLUE)]],
        align=PP_ALIGN.LEFT,
        margins=(0, 0, 0, 0),
    )
    add_text(
        slide,
        x0 - 0.02,
        0.05,
        3.15,
        0.22,
        [[("Analytic length ratio vs. Q / D̂ (K = 10)", 8.9, True, False, C_DARK)]],
        align=PP_ALIGN.LEFT,
        margins=(0, 0, 0, 0),
    )
    add_text(
        slide,
        x0,
        2.3,
        x1 - x0,
        0.23,
        [[("x = Q / D̂  (defined for D̂ > 0)", 8.6, False, False, C_DARK)]],
        align=PP_ALIGN.CENTER,
        margins=(0, 0, 0, 0),
    )
    add_text(
        slide,
        -0.7,
        1.07,
        1.72,
        0.22,
        [[("Interval length ÷ naive", 8.6, False, False, C_DARK)]],
        align=PP_ALIGN.CENTER,
        rot=-90.0,
        margins=(0, 0, 0, 0),
    )
    return prs


def figure_4(data):
    """96 fresh settings by the size of the lead."""
    leads = [row[0] for row in data["settings"]]
    LINTHRESH = 0.1
    LINSCALE = 0.35

    def symlog(x):
        if abs(x) <= LINTHRESH:
            return x * (LINSCALE / LINTHRESH)
        return math.copysign(LINSCALE + math.log10(abs(x) / LINTHRESH), x)

    xmin_raw = -0.015
    xmax_raw = max(40.0, max(leads) * 1.15)
    smin, smax = (symlog(xmin_raw), symlog(xmax_raw))
    prs = Presentation()
    prs.slide_width = Inches(6.4)
    prs.slide_height = Inches(2.28)
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    add_box(slide, 0.0, 0.0, 6.4, 2.28, C_WHITE, None, shape_type=MSO_SHAPE.RECTANGLE)
    P_L = (0.76, 3.04, 0.34, 1.74)
    P_R = (3.94, 6.26, 0.34, 1.74)

    def draw_scatter_panel(panel, yvals, ylabel, yticks, ymin, ymax, title=None):
        x0, x1, y0, y1 = panel

        def xm(v):
            return x0 + (symlog(v) - smin) / (smax - smin) * (x1 - x0)

        def ym(v):
            return y1 - (v - ymin) / (ymax - ymin) * (y1 - y0)

        gx0, gx1 = (xm(1.45), xm(4.45))
        add_box(slide, gx0, y0, gx1 - gx0, y1 - y0, C_GAP, None, shape_type=MSO_SHAPE.RECTANGLE)
        for tv in yticks:
            ty = ym(tv)
            add_line(
                slide,
                x0,
                ty,
                x1,
                ty,
                C_DARK if tv == 0 else C_GRID,
                lw_pt=0.85 if tv == 0 else 0.55,
            )
            add_line(slide, x0 - 0.04, ty, x0, ty, C_DARK, lw_pt=0.8)
            add_text(
                slide,
                x0 - 0.42,
                ty - 0.1,
                0.36,
                0.2,
                [[(f"{tv:g}", 8.5, False, False, C_DARK)]],
                align=PP_ALIGN.RIGHT,
                valign=MSO_ANCHOR.MIDDLE,
                margins=(0, 0, 0, 0),
            )
        add_box(
            slide,
            gx0 + 0.01,
            y0 + 0.06,
            gx1 - gx0 - 0.02,
            0.2,
            C_GAP,
            None,
            shape_type=MSO_SHAPE.RECTANGLE,
        )
        add_text(
            slide,
            gx0 - 0.14,
            y0 + 0.06,
            gx1 - gx0 + 0.28,
            0.2,
            [[("no settings", 8.5, False, False, C_MUT)]],
            align=PP_ALIGN.CENTER,
            valign=MSO_ANCHOR.MIDDLE,
            margins=(0, 0, 0, 0),
        )
        add_line(slide, x0, y0, x0, y1, C_DARK, lw_pt=0.85)
        add_line(slide, x0, y1, x1, y1, C_DARK, lw_pt=0.85)
        for xv, xlbl in [
            (0, "0"),
            (0.1, "0.1"),
            (0.3, "0.3"),
            (1, "1"),
            (3, "3"),
            (10, "10"),
            (30, "30"),
        ]:
            tx = xm(xv)
            add_line(slide, tx, y1, tx, y1 + 0.04, C_DARK, lw_pt=0.8)
            add_text(
                slide,
                tx - 0.16,
                y1 + 0.05,
                0.32,
                0.19,
                [[(xlbl, 8.5, False, False, C_DARK)]],
                align=PP_ALIGN.CENTER,
                margins=(0, 0, 0, 0),
            )
        for ld, yv in zip(leads, yvals, strict=False):
            add_marker(slide, xm(ld), ym(yv), 0.056, "o", C_BLUE, None, lw_pt=0, alpha_pct=60)
        add_text(
            slide,
            x0,
            2.0,
            x1 - x0,
            0.23,
            [[("Lead ÷ SD of error (symlog, lin ≤ 0.1)", 8.5, False, False, C_DARK)]],
            align=PP_ALIGN.CENTER,
            margins=(0, 0, 0, 0),
        )
        yc = (y0 + y1) / 2.0
        add_text(
            slide,
            x0 - 1.54,
            yc - 0.12,
            1.95,
            0.24,
            [[(ylabel, 8.5, False, False, C_DARK)]],
            align=PP_ALIGN.CENTER,
            rot=-90.0,
            margins=(0, 0, 0, 0),
        )
        if title:
            add_text(
                slide,
                x0 - 0.02,
                0.05,
                5.65,
                0.23,
                [[(title, 8.7, True, False, C_DARK)]],
                align=PP_ALIGN.LEFT,
                margins=(0, 0, 0, 0),
            )

    y_right = [row[1] for row in data["settings"]]
    y_wrong = [row[2] for row in data["settings"]]
    yr_min = min(-16.0, math.floor(min(y_right) / 5.0) * 5.0 - 1.5)
    yr_max = max(6.0, math.ceil(max(y_right) / 5.0) * 5.0 + 1.5)
    yw_min = min(-4.2, math.floor(min(y_wrong)) - 0.4)
    yw_max = max(1.2, math.ceil(max(y_wrong)) + 0.4)
    rticks = [t for t in [-25, -20, -15, -10, -5, 0, 5, 10] if yr_min <= t <= yr_max]
    wticks = [t for t in [-6, -4, -2, 0, 2] if yw_min <= t <= yw_max]
    draw_scatter_panel(
        P_L,
        y_right,
        "Correct, OneFit − fixed (per 100)",
        rticks,
        yr_min,
        yr_max,
        title=data["title"],
    )
    draw_scatter_panel(
        P_R, y_wrong, "Wrong, OneFit − fixed (per 100)", wticks, yw_min, yw_max, title=None
    )
    return prs
