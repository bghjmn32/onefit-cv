"""``audit``: what a file of old cross-validation predictions says about its own error bar.

The file fixes the usual error bar and the largest factor by which it can be too short. How much of
that factor is needed depends on the learner, which the file does not show. One or two more models
measure it, and :class:`NextFit` names the rows to train them on.
"""

from __future__ import annotations

import csv
import gzip
import re
import shlex
from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, fields, replace
from math import isnan, nan, sqrt
from pathlib import Path
from typing import Any

import numpy as np
from scipy.stats import norm, rankdata

from ._checks import check_count, check_level, check_squares
from ._ci import percent, plain, spell, to_user
from ._fold_scores import (
    ONE_SIDED,
    FoldScoring,
    fold_scoring,
    from_output,
    make_engine,
    positive_class,
    shares,
)
from ._scoring import FOLD_SCORES, ROW_SCORES, Scoring, most_probable, resolve_scoring
from ._splits import empty_entries, make_split
from .core import mu_bound
from .swap import by_first_row, swap_bar
from .units import group_units, unit_losses

__all__ = ["AuditReport", "NextFit", "audit"]

#: column names that are understood, lower case, in order of preference
NAMES = {
    "fold": ("fold", "fold_id", "foldid", "folds", "cv_fold", "kfold", "split", "test_fold"),
    "truth": ("y_true", "truth", "target", "label", "labels", "actual", "observed", "y",
              "true", "ground_truth", "gold", "outcome"),
    "pred": ("y_pred", "pred", "prediction", "predictions", "predicted", "y_hat", "yhat",
             "forecast", "output"),
    "proba": ("y_proba", "y_prob", "proba", "prob", "probability", "y_score", "score", "p"),
    "loss": ("loss", "losses", "error", "err"),
    "correct": ("correct", "hit", "is_correct"),
    "group": ("group", "groups", "group_id", "patient", "patient_id", "subject", "subject_id",
              "participant", "participant_id"),
}
#: parts of other names, for the call that is proposed if a column is not found
WORDS = {
    "fold": ("fold", "split", "cv"),
    "truth": ("true", "truth", "outcome", "label", "target", "actual", "observ", "status", "class"),
    "proba": ("prob", "risk", "score", "chance"),
    "pred": ("pred", "hat", "fitted", "estimate", "model"),
}
#: columns that tell the rounds of repeated cross-validation apart
REPEATS = ("repeat", "repeats", "repetition", "rep", "cv_repeat", "repeat_id", "round")
#: columns that name a row of the data
IDS = ("id", "row_id", "sample_id", "case_id", "example_id", "index", "row")
#: words in a column named split that is no fold
PARTS = {"train", "training", "test", "testing", "val", "valid", "validation", "dev", "holdout"}
MISSING = {"NA", "N/A", "NaN", "nan", "NULL", "null"}
#: parameters of a least-squares model per training row, and the factor for its squared error
LEAN = (0.01, 0.05, 0.10, 0.20)


# ------------------------------------------------------------------------------------------ results
@dataclass(frozen=True)
class NextFit:
    """An extra model that would measure what the usual error bar leaves out.

    Train the same learner in the same way, with the same seed, on the rows ``train`` and predict
    the rows ``predict``. These are the rows of fold ``fold`` and the rows ``left_out`` of another
    fold. A single extra model holds out a new fold across the old ones: then ``fold`` is ``None``
    and ``predict`` equals ``left_out``. Rows are numbered from 0 in the order of the file.
    """

    number: int
    of: int
    fold: str | None
    train: np.ndarray = field(repr=False)
    predict: np.ndarray = field(repr=False)
    left_out: np.ndarray = field(repr=False)

    def to_csv(self, path) -> None:
        """Write one line per row of the data, ``row,use`` with ``use`` either train or predict."""
        use = np.full(len(self.train) + len(self.predict), "train", dtype="U7")
        use[self.predict] = "predict"
        with open(path, "w", newline="", encoding="utf-8") as file:
            writer = csv.writer(file)
            writer.writerow(["row", "use"])
            writer.writerows(enumerate(use))


@dataclass(frozen=True, kw_only=True, repr=False)
class AuditReport:
    """Result of :func:`audit`. Print it for a summary in words.

    Attributes
    ----------
    score
        Average over all rows of the file.
    usual_low, usual_high
        The usual interval, which treats the folds as independent.
    worst_low, worst_high, worst_factor
        The interval that is long enough for any learner that treats its training rows alike, and
        its length relative to the usual one.
    low, high, widening
        The interval to report. Without extra fits it is the longest one. With them it is measured.
    extra_fits
        Number of extra models that were given.
    next_fit
        The next model to train, a :class:`NextFit`, or ``None`` if nothing is left to do.
    columns
        Which column of the file was used for what.
    fold_sizes, n_rows, n_groups, rounds
        Size of the folds, number of rows of the data and of groups, how often the cross-validation
        was run.
    noise_sd
        Standard error of what was measured, as in :class:`cvtrace.CrossValCI`; not a number if the
        interval is an upper bound.
    warnings, notes
        Reasons not to rely on the numbers, and other remarks.
    more_rounds
        How much shorter the interval would be after more rounds, in a sentence; empty after one.
    """

    metric: str
    score: float
    low: float
    high: float
    level: float
    usual_low: float
    usual_high: float
    worst_low: float
    worst_high: float
    worst_factor: float
    widening: float
    extra_fits: int
    method: str
    n_rows: int
    n_groups: int | None
    fold_sizes: dict
    greater_is_better: bool
    columns: dict
    rounds: int = 1
    noise_sd: float = nan
    warnings: tuple[str, ...] = ()
    notes: tuple[str, ...] = ()
    more_rounds: str = ""
    next_fit: NextFit | None = None
    label: str = ""

    @property
    def interval(self) -> tuple[float, float]:
        """The interval to report."""
        return self.low, self.high

    @property
    def usual_interval(self) -> tuple[float, float]:
        """The interval that treats the folds as independent."""
        return self.usual_low, self.usual_high

    def to_dict(self) -> dict:
        """Plain numbers, strings, lists and dictionaries, ready for JSON."""
        out = {item.name: getattr(self, item.name) for item in fields(self)
               if item.name not in ("next_fit", "label")}
        out = {name: value if isinstance(value, dict) else list(value) if isinstance(value, tuple)
               else plain(value) for name, value in out.items()}
        fit = self.next_fit
        out["next_fit"] = None if fit is None else {
            "number": fit.number, "of": fit.of, "fold": fit.fold,
            "left_out": fit.left_out.tolist(), "predict": fit.predict.tolist()}
        return out

    def __repr__(self) -> str:
        score, low, high = spell(self.low, self.high, self.score)
        return (f"AuditReport({self.metric}={score}, interval=({low}, {high}), "
                f"method={self.method!r}, extra_fits={self.extra_fits})")

    def __str__(self) -> str:
        lines = [self._table(), "", *self._intervals()]
        if self.more_rounds:
            lines.append(f"  more rounds           {self.more_rounds}")
        lines += [f"  WARNING: {text}" for text in self.warnings]
        if self.method == "worst_case" and np.isfinite(self.worst_high):
            lines += ["", *self._advice()]
        lines += [f"  note: {note}" for note in self.notes]
        if self.next_fit is not None:
            lines += ["", *_instructions(self.next_fit)]
        return "\n".join(lines)

    def _table(self):
        """What was read from the file."""
        sizes = sorted(set(self.fold_sizes.values()))
        size = f"{sizes[0]}" if len(sizes) == 1 else f"{sizes[0]} to {sizes[-1]}"
        rows = f"{self.n_rows} rows in {len(self.fold_sizes)} folds of {size}"
        if self.n_groups is not None:
            rows += f", {self.n_groups} groups"
        if self.rounds > 1:
            rows += f", {self.rounds} rounds"
        used = ", ".join(f"{what} = {name}" for what, name in self.columns.items())
        return rows + (f"  (columns: {used})" if used else "")

    def _intervals(self):
        """The score, the usual interval and the one to report."""
        usual, worst = self.usual_interval, (self.worst_low, self.worst_high)
        digits = usual if self.usual_high > self.usual_low else worst
        score, a, b, low, high = spell(*digits, self.score, *usual, self.low, self.high)[:5]
        lines = [f"{self.label} {score}", f"  usual {percent(self.level)} interval    [{a}, {b}]  "
                 "treats the folds as independent"]
        factor = f"{self.widening:.2f} times the usual length"
        if self.method == "two_fits":
            lines.append(f"  measured              [{low}, {high}]  with {self.extra_fits} extra "
                         f"fits: {factor}")
        elif self.method in ("new_fold", "repeats", "new_seed"):
            how = "with 1 extra fit" if self.method == "new_fold" else (
                "from the rounds" if self.method == "repeats" else "from the seeds")
            what, much = ("long enough", "up to about ") if isnan(self.noise_sd) else (
                "measured   ", "")
            lines.append(f"  {what}           [{low}, {high}]  {how}: {much}{factor}")
        elif self.method == "certificate":
            lines.append(f"  bound                 [{low}, {high}]  for small samples; almost "
                         "every row has the same score")
        elif np.isfinite(self.worst_high):
            lines.append(f"  long enough for all   [{low}, {high}]  {factor}, for any learner")
        return lines

    def _advice(self):
        """How much of the factor different learners need."""
        auc = self.metric == "roc_auc"
        lean = ", ".join(f"{lean_factor(share, len(self.fold_sizes)):.2f} at {share:.0%}"
                         for share in LEAN)
        return ["How much is needed depends on the learner, which the file does not show:",
                "  no more than usual    few parameters for the data. Least squares, by parameters "
                "per training row:",
                f"                        {lean}",
                f"  {1.40 if auc else 1.28:.2f} times            {'AUC' if auc else 'accuracy'} "
                "of a classifier that has found no signal, two classes of equal size",
                f"  up to {self.worst_factor:.2f} times      any other learner that treats its "
                "training rows alike"]


def lean_factor(share: float, K: int) -> float:
    """Factor for the squared error of least squares with ``share`` parameters per training row.

    For Gaussian features and noise: with ``v = share / (1 - share)`` the variance that fitting adds
    to a prediction, and ``u = v / (K - 1 + v)``, the ratio C / D is ``2 (K - 1) u (1 - u)**2``.
    """
    added = share / (1 - share)
    u = added / (K - 1 + added)
    return sqrt(1 + 2 * (K - 1) * u * (1 - u) ** 2)


def _instructions(fit: NextFit):
    shown = ", ".join(str(row) for row in fit.left_out[:12])
    more = "" if len(fit.left_out) <= 12 else f", ... ({len(fit.left_out)} rows)"
    save = "  save the predictions with a column 'row', the position in the file counted from 0"
    if fit.fold is None:
        return ["To measure it, train one more model, which holds out a new fold:",
                f"  train as before on all rows except {shown}{more}", "  predict these rows", save]
    lines = [f"To measure it, train {fit.of} more models. Number {fit.number}:",
             f"  train as for fold {fit.fold}, with the same seed, but also leave out the rows "
             f"{shown}{more}",
             f"  predict the rows of fold {fit.fold} and the rows left out", save]
    if fit.number < fit.of:
        lines.append("  the rows for the next model follow from these predictions")
    return lines


# ------------------------------------------------------------------------------------------- tables
def read_table(source) -> dict[str, np.ndarray]:
    """Columns of a CSV file (also .gz), a data frame or a mapping, as arrays."""
    if isinstance(source, Mapping):
        table = {str(name): np.asarray(values) for name, values in source.items()}
    elif hasattr(source, "columns"):
        table = {str(name): np.asarray(source[name]) for name in source.columns}
        for name, values in table.items():
            if values.ndim > 1:  # several columns have this name
                table[name] = values[:, 0]
                _check_same(name, values.astype(str).T)
    else:
        table = _read_csv(Path(source))
    table = {name: values[:, 0] if values.ndim == 2 and values.shape[1] == 1 else values
             for name, values in table.items()}
    sizes = {len(values) if values.ndim else 0 for values in table.values()}
    if len(sizes) != 1 or not min(sizes):
        raise ValueError("the table needs columns of one length, with at least one row")
    return table


def _check_same(name, columns):
    """Columns with one name may hold the same twice, as in merged tables, but not two things."""
    if any(not np.array_equal(column, columns[0]) for column in columns):
        raise ValueError(f"{len(columns)} columns are named {name!r} and differ; give every column "
                         "a name of its own")


def _read_csv(path: Path):
    opened = gzip.open if path.suffix == ".gz" else open
    try:
        with opened(path, "rt", newline="", encoding="utf-8-sig") as file:
            first = file.readline()
            delimiter = max(",;\t", key=first.count)
            file.seek(0)
            lines = [line for line in csv.reader(file, delimiter=delimiter) if line]
    except (UnicodeDecodeError, csv.Error) as error:
        raise ValueError(f"{path} is not a CSV file in UTF-8 ({error}); save it as one, or pass a "
                         "data frame to cvtrace.audit") from None
    if len(lines) < 2:
        raise ValueError(f"{path} has no rows below the header")
    header = [name.strip() for name in lines[0]]
    short = next((i for i, line in enumerate(lines) if len(line) != len(header)), None)
    if short is not None:
        raise ValueError(f"line {short + 1} of {path} has {len(lines[short])} entries, the header "
                         f"has {len(header)}")
    for name in [name for name, many in Counter(header).items() if name and many > 1]:
        _check_same(name, [[line[i].strip() for line in lines[1:]]
                           for i, other in enumerate(header) if other == name])
    return {name: _column([line[i].strip() for line in lines[1:]], delimiter != ",")
            for i, name in enumerate(header)}


def _column(text, decimal_comma=False):
    """Integers, else numbers, else text. An empty entry is not a number.

    With ``decimal_comma`` 0,5 is a number as well. A column in which every comma could separate
    thousands, such as 1,234, stays text.  So does one with an underscore: to Python 1_12 and 11_2
    are the same number, but they name two patients.
    """
    text = ["" if value in MISSING else value for value in text]
    for kind in () if any("_" in value for value in text) else (int, float):
        try:
            return np.array([kind(value or "nan") for value in text])
        except (ValueError, OverflowError):
            continue
    thousands = r"[-+]?[1-9]\d{0,2}(,\d{3})+"
    if decimal_comma and not all(re.fullmatch(thousands, value) for value in text if "," in value):
        numbers = _column([value.replace(",", ".") for value in text])
        if numbers.dtype.kind == "f":
            return numbers
    return np.array(text)


def _find(table, what, name):
    """The column given by name, or the first one with a familiar name, or None."""
    lower = {column.lower(): column for column in reversed(list(table))}
    if name is not None:
        if name not in table:
            raise ValueError(f"no column {name!r}; the columns are {', '.join(table)}")
        return name
    return next((lower[known] for known in NAMES[what] if known in lower), None)


def _probabilities(table, name, classes):
    """The probability column or columns: one per class, or that of the second of two classes."""
    if name is not None:
        listed = [column.strip() for column in name.split(",")]
        for column in listed:
            _find(table, "proba", column)
        return listed
    lower = {column.lower(): column for column in table}
    for stem in ("proba_", "prob_", "p_", "y_proba_", "y_prob_"):
        found = [lower.get(f"{stem}{label}".lower()) for label in classes]
        if None not in found:
            return found
    column = _find(table, "proba", None)
    return None if column is None else [column]


def _advise(table, **given) -> str:
    """The columns, and options that may fit them, for the message about a column not found."""
    free, options = [name for name in table if name not in given.values()], []
    for what in ("fold", "truth", "proba", "pred"):
        name = given.get(what) or _find(table, what, None) or next(
            (name for name in free if any(word in name.lower() for word in WORDS[what])), None)
        if name is None or (what == "pred" and any("--proba" in option for option in options)):
            continue
        free = [other for other in free if other != name]
        options.append(f"--{what} {shlex.quote(name)}")
    found = options and options[0].startswith("--fold")  # nothing can be said without the folds
    hint = f". Name them, perhaps with {' '.join(options)}" if found else ""
    return f"the columns are {', '.join(table)}{hint}"


def _recode(table, extra, truth, pred, proba, positive, metric):
    """The tables with the label ``positive`` as True and all others as False."""
    y_name, pred_name = _find(table, "truth", truth), _find(table, "pred", pred)
    if y_name is None:
        raise ValueError(f"positive needs the column with the truth; {_advise(table)}")
    _check_gaps(table, [y_name])
    labels = np.unique(table[y_name].astype(str))
    if str(positive) not in labels or len(labels) < 2:
        raise ValueError(f"no row has the label {positive!r} and another one; the column "
                         f"{y_name!r} holds {', '.join(labels[:8])}")
    needs_proba = metric in ROW_SCORES and ROW_SCORES[metric].needs == "proba"
    ranking = metric in FOLD_SCORES and FOLD_SCORES[metric][1] == "ranking"
    if proba is not None or pred_name is None or needs_proba or ranking:
        classes = np.unique(table[y_name])
        columns = _probabilities(table, proba, classes)
        if columns is not None and len(columns) == len(classes):
            proba = columns[classes.astype(str).tolist().index(str(positive))]

    def recoded(one):
        names = [name for name in (y_name, pred_name) if name in one
                 and np.isin(one[name].astype(str), labels).all()]
        return one | {name: one[name].astype(str) == str(positive) for name in names}

    return recoded(table), [recoded(one) for one in extra], proba


def _check_gaps(table, used):
    for name in used:
        empty = np.flatnonzero(empty_entries(table[name]))
        if len(empty):
            raise ValueError(f"the column {name!r} is empty in {len(empty)} of {len(table[name])} "
                             f"rows, first in row {empty[0]} (counted from 0). Every row needs a "
                             "fold, a true value and a prediction; remove the others")


def _check_run(table, fold_name, used):
    """Refuse files that are incomplete or no K-fold cross-validation."""
    _check_gaps(table, used)
    for name in used:
        if table[name].dtype.kind == "f" and np.isinf(table[name]).any():
            raise ValueError(f"the column {name!r} has infinite entries; correct or remove them")
    parts = {str(label).strip().lower() for label in np.unique(table[fold_name])}
    if parts & PARTS:
        raise ValueError(f"the column {fold_name!r} holds {', '.join(sorted(parts))} and no fold "
                         "numbers. For one test set the usual error bar is right; for "
                         "cross-validation name the column with the fold")


def _same_ids(table, used, group_name) -> list[str]:
    """A remark if a column that should name every row names several rows alike."""
    name = _known(table, IDS)
    if name is None or name in used or group_name is not None:
        return []
    if len(np.unique(table[name].astype(str))) == len(table[name]):
        return []
    return [f"several rows have the same {name!r}. If they are rounds of repeated "
            "cross-validation, tell them apart with a column 'repeat'; if they belong together, "
            f"add --group {shlex.quote(name)}"]


def _known(table, names):
    """The first column with one of these names."""
    lower = {column.lower(): column for column in table}
    return next((lower[name] for name in names if name in lower), None)


def _rounds(table, used) -> list[dict]:
    """The table of every round of repeated cross-validation, with the rows in the same order."""
    repeat = _known(table, REPEATS)
    labels = [] if repeat is None or repeat in used else np.unique(table[repeat])
    if len(labels) < 2:
        return [table]
    name = _known(table, IDS)
    if name is None:
        raise ValueError(f"the column {repeat!r} shows repeated cross-validation. To compare the "
                         "rounds, add a column 'id' that names the row of the data")
    parts = []
    for label in labels:
        part = {column: values[table[repeat] == label] for column, values in table.items()}
        order = np.argsort(part[name], kind="stable")
        parts.append({column: values[order] for column, values in part.items()})
        ids = parts[-1][name]
        if len(np.unique(ids)) < len(ids) or not np.array_equal(ids, parts[0][name]):
            raise ValueError(f"every round must hold every {name!r} once; round {label} does not")
    return parts


@dataclass(frozen=True)
class _Reader:
    """How to turn a table with predictions into one value per row."""

    metric: Scoring
    columns: dict
    classes: np.ndarray | None
    source: tuple[str, ...]

    def positive(self) -> str | None:
        """The label that counts as positive, if that matters and the labels do not show it."""
        one_column = "probability" in self.columns and len(self.source) == 1
        if self.classes is None or not (one_column or self.metric.name in ONE_SIDED):
            return None
        return None if positive_class(self.classes) is None else str(self.classes[1])

    def output(self, table):
        missing = [name for name in self.source if name not in table]
        if missing:
            raise ValueError(f"the table with the new predictions has no column {missing[0]!r}")
        values = [np.asarray(table[name]) for name in self.source]
        return values[0] if len(values) == 1 else np.column_stack(values)


def _reader(table, truth, pred, proba, loss, metric) -> _Reader:
    """Find the columns and choose the score."""
    y_name, pred_name = _find(table, "truth", truth), _find(table, "pred", pred)
    if metric in FOLD_SCORES:
        return _fold_reader(table, y_name, pred_name, pred, proba, metric)
    y = None if y_name is None else table[y_name]
    if y is not None:
        classes = np.unique(y)
        labels = y.dtype.kind not in "fc" or np.array_equal(classes, np.round(classes))
        labels = labels and len(classes) <= max(20, sqrt(len(y)))
        labels = labels or any(isinstance(label, str) for label in classes)
        proba_names = _probabilities(table, proba, classes) if labels else None
        if labels and pred_name is not None and _shares(table[pred_name]) and (
                proba_names is None or (pred is not None and proba is None)):
            proba_names, pred_name, pred = [pred_name], None, None
    if loss is not None or y is None or (pred_name is None and proba_names is None):
        return _loss_reader(table, loss, metric)
    needs = ROW_SCORES[metric].needs if metric in ROW_SCORES else None
    if proba_names is not None and pred is None and (needs == "proba" or pred_name is None):
        metric = resolve_scoring(metric or "log_loss", True, y)
        if metric.needs == "predict" and metric.name != "accuracy":
            if len(proba_names) > 1 or not np.array_equal(classes, (0, 1)):
                raise ValueError(f"{metric.name} needs numbers, and {y_name!r} holds labels; the "
                                 "squared error of probabilities is 'brier_score'")
        elif metric.needs == "predict":  # accuracy of the more probable class
            by_label = metric.rows
            metric = replace(metric, rows=lambda y, output, classes: by_label(
                y, most_probable(np.asarray(output, dtype=float), classes), classes))
        return _Reader(metric, {"truth": y_name, "probability": ", ".join(proba_names)}, classes,
                       tuple(proba_names))
    found = table[pred_name]
    if labels and metric is None and found.dtype.kind == "f" and not np.isin(found, classes).all():
        labels = False  # numbers predicted for targets that are whole numbers
    metric = resolve_scoring(metric, labels, y)
    if metric.needs != "predict":
        raise ValueError(f"{metric.name} needs a column with probabilities; name it with --proba "
                         "(proba= in Python)")
    if (found.dtype.kind in "biuf") != (y.dtype.kind in "biuf"):
        raise ValueError(f"the columns {y_name!r} and {pred_name!r} do not match: one holds "
                         "numbers and the other text")
    return _Reader(metric, {"truth": y_name, "prediction": pred_name}, classes, (pred_name,))


def _fold_reader(table, y_name, pred_name, pred, proba, name) -> _Reader:
    """Scores of a whole fold, such as the AUC, from labels or probabilities."""
    if y_name is None:
        raise ValueError(f"{name} needs a column with the truth; {_advise(table)}")
    metric = fold_scoring(name, table[y_name])
    names = None if metric.looks_at == "labels" else _probabilities(table, proba, metric.classes)
    given = pred_name if pred is not None or metric.looks_at != "ranking" else None
    if proba is None and given is not None:
        names = None
    elif names is None and metric.looks_at == "ranking" and pred_name is not None and (
            len(np.unique(table[pred_name])) > 2):
        names = [pred_name]  # numbers in the column of the predictions rank the rows as well
    if names is None and given is None:
        raise ValueError(f"{name} needs a column with "
                         f"{'probabilities' if metric.looks_at == 'ranking' else 'predictions'}; "
                         f"the columns are {', '.join(table)}")
    source = (given if names is None else names[-1],)
    what = "prediction" if names is None else "probability"
    return _Reader(metric, {"truth": y_name, what: source[0]}, metric.classes, source)


def _shares(values) -> bool:
    """Numbers between 0 and 1 that are not all 0 or 1: probabilities in the column of labels."""
    return values.dtype.kind == "f" and np.isfinite(values).all() and (
        0 <= values.min() and values.max() <= 1 and not np.isin(values, (0, 1)).all())


def _truth_values(values):
    if values.dtype.kind != "U":
        return values
    words = np.char.lower(values)
    return words == "true" if np.isin(words, ("true", "false")).all() else values


def _loss_reader(table, loss, metric) -> _Reader:
    """A column with the loss of every row, or with 1 for right and 0 for wrong."""
    name = _find(table, "loss", loss)
    correct = name is None
    name = _find(table, "correct", None) if correct else name
    if name is None:
        raise ValueError("need a column with the truth and one with predictions, or a column with "
                         f"the loss of every row; {_advise(table)}")
    known = ROW_SCORES.get(metric)
    if metric is not None and (metric != "accuracy" if correct else (
            known is None or known.greater_is_better or known.root)):
        what = "1 for right and 0 for wrong" if correct else "the loss of every row"
        raise ValueError(f"{metric} does not fit the column {name!r}, which holds {what}; leave it "
                         "out")
    values = _truth_values(table[name])
    binary = values.dtype == bool or (correct and np.isin(values, (0, 1)).all())

    def rows(y, output, classes):
        scores = np.asarray(_truth_values(output), dtype=float)
        if correct and not np.isin(scores, (0, 1)).all():
            raise ValueError(f"{name!r} must hold 1 for right and 0 for wrong")
        return scores

    label = "accuracy" if correct else metric or f"mean {name}"
    kind = Scoring("accuracy" if correct else metric or name, label, "predict", rows, correct,
                  (0.0, 1.0) if binary else None, (0.0, 1.0) if binary else (-np.inf, np.inf))
    return _Reader(kind, {"correct" if correct else "loss": name}, None, (name,))


# -------------------------------------------------------------------------------- recorded learners
class _Needed(Exception):
    """The next model that is not in the files."""

    def __init__(self, fold, train, predict, left_out):
        super().__init__("one more model is needed")
        self.fold, self.train, self.predict, self.left_out = fold, train, predict, left_out


class _Recorded:
    """Plays back a learner from the files: the fold models first, then the extra ones in turn.

    ``row_fold`` is the fold of every row in the finished run. ``scored`` is the same, with -1 for
    the few rows that are set aside to get folds of one size.
    """

    kind = "recorded"

    def __init__(self, reader: _Reader, table, y, row_fold, scored, extra):
        self.metric, self.reader = reader.metric, reader
        self.table, self.y, self.row_fold, self.extra = table, y, row_fold, extra
        self.size = np.bincount(scored[scored >= 0])
        self.used = 0

    def values(self, train, test):
        output = self._recall(train, test)
        return np.asarray(self.metric.rows(self.y[test], output, self.reader.classes), dtype=float)

    def outputs(self, train, test):
        """Score and class of the rows, for the scores of a whole fold."""
        return from_output(self.metric, self._recall(train, test))

    def _recall(self, train, test):
        """Predictions for ``test`` of the model that was trained on ``train``."""
        count = np.bincount(self.row_fold[test], minlength=len(self.size))
        unseen = np.ones(len(self.row_fold), dtype=bool)
        unseen[train] = False
        complete = np.flatnonzero(count == self.size)
        fold = int(complete[0]) if len(complete) else None  # None: a new fold across the old ones
        away = np.zeros(len(self.row_fold), dtype=bool) if fold is None else self.row_fold == fold
        left_out = np.flatnonzero(unseen & ~away)
        if not len(left_out):  # one of the fold models
            return self.reader.output(self.table)[test]
        away[left_out] = True
        predict = np.flatnonzero(away)
        if self.used == len(self.extra):
            raise _Needed(fold, np.flatnonzero(~away), predict, left_out)
        output = self._look_up(self.extra[self.used], test, predict)
        self.used += 1
        return output

    def _look_up(self, table, rows, predict):
        """Predictions of ``rows`` from a table with a column ``row``, or in the order of a file."""
        output, n = self.reader.output(table), len(self.row_fold)
        lower = {name.lower(): name for name in table}
        if "row" in lower:
            place = np.full(n, -1)
            row = np.asarray(table[lower["row"]], dtype=float)
            if np.any(row != row.round()) or row.min() < 0 or row.max() >= n:
                raise ValueError(f"the column 'row' must hold whole numbers from 0 to {n - 1}")
            if len(np.unique(row)) != len(row):
                raise ValueError("the extra table contains more than one prediction for a row")
            place[row.astype(int)] = np.arange(len(output))
        elif len(output) == n:
            place = np.arange(n)
        elif len(output) == len(predict):
            place = np.full(n, -1)
            place[predict] = np.arange(len(predict))
        else:
            raise ValueError("the table with the new predictions needs a column 'row'")
        found = output[place[rows]]
        blank = place[rows] < 0
        if found.dtype.kind == "f":
            blank = blank | ~np.isfinite(found.reshape(len(rows), -1)).all(axis=1)
        if blank.any():
            raise ValueError(f"extra model {self.used + 1}: no prediction for the rows "
                             f"{', '.join(map(str, np.sort(rows[blank])[:8]))}"
                             f"{' ...' if blank.sum() > 8 else ''}")
        return found


# ----------------------------------------------------------------------------------------- function
def audit(
    table: Any,
    fold: str | None = None,
    truth: str | None = None,
    pred: str | None = None,
    proba: str | None = None,
    loss: str | None = None,
    group: str | None = None,
    metric: str | None = None,
    extra: Sequence[Any] = (),
    extra_fits: int = 2,
    level: float = 0.95,
    random_state: int = 0,
    positive: Any = None,
    own_seeds: bool = False,
) -> AuditReport:
    """Check the error bar of a finished cross-validation run from its held-out predictions.

    The report has the usual interval, the longest one that any learner can need, and the rows to
    leave out of two more models that would measure the right length. Pass their predictions as
    ``extra`` to get it. Nothing is trained here.

    Parameters
    ----------
    table : str, path, dataframe or dict
        Path of a CSV file, a data frame, or a dictionary of columns. One line per row of the data,
        with its fold and the prediction of the model that did not train on it. Repeated
        cross-validation has such lines for every round, with the columns ``repeat`` and ``id``. The
        interval then comes from the differences between the rounds, see :func:`cvtrace.swap_bar`.
        Rounds with the same folds are runs with other seeds, and their losses are averaged first.
    fold, truth, pred, proba, loss, group : str, default=None
        Names of the columns, needed only if they are not found by their usual names. ``proba`` is
        the probability of the second class, or a list ``"p_a,p_b,p_c"`` in the order of the sorted
        classes. ``loss`` replaces ``truth`` and ``pred``.
    metric : str, default=None
        A name of :func:`cvtrace.supported_scores`, for example ``"roc_auc"`` with probabilities.
        The default is accuracy for labels, R squared for numbers and log loss for probabilities.
    extra : sequence of tables, default=()
        Tables with the predictions of the extra models, in order. They need the column of the
        predictions and a column ``row``, the position in the first table counted from 0.
    extra_fits : int, default=2
        Number of extra models to plan: 2, 4, or 1 for a single one that holds out a new fold. One
        is often enough for trees and networks. For the accuracy of linear models two are better.
    level : float, default=0.95
        Confidence level.
    random_state : int, default=0
        Seed for the choice of the rows. Keep it between two calls.
    positive : label, default=None
        The label that counts as positive, for F1, precision and recall and for a single column of
        probabilities. The default is the second one in sorted order. All other labels become one.
    own_seeds : bool, default=False
        Say ``True`` if no two fits had the same seed, neither two folds of one run nor the same
        fold in two runs. If some rounds have the same folds, the interval gets shorter.

    Returns
    -------
    AuditReport
        With ``interval``, ``usual_interval``, ``worst_factor``, ``next_fit`` and ``to_dict()``.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace import audit
    >>> rng = np.random.default_rng(0)
    >>> truth = rng.integers(0, 2, 200)
    >>> table = {"fold": np.arange(200) % 5, "y_true": truth,
    ...          "y_pred": np.where(rng.random(200) < 0.8, truth, 1 - truth)}
    >>> report = audit(table)
    >>> round(report.worst_factor, 2), len(report.next_fit.predict) > 40
    (1.65, True)
    """
    level, seed = check_level(level), check_count("random_state", random_state, 0)
    if check_count("extra_fits", extra_fits) > 1 and extra_fits % 2:
        raise ValueError("extra_fits must be 1 or an even number: the models come in pairs")
    if isinstance(extra, str | Path | Mapping) or hasattr(extra, "columns"):
        extra = [extra]
    table, extra = read_table(table), [read_table(item) for item in extra]
    if len(extra) > extra_fits:
        if extra_fits == 1:
            raise ValueError("extra_fits=1 uses the predictions of one extra model")
        extra_fits = len(extra) + len(extra) % 2
    fold_name = _find(table, "fold", fold)
    if fold_name is None:
        raise ValueError("no column with the fold of every row; "
                         f"{_advise(table, truth=truth, pred=pred, proba=proba)}")
    if positive is not None:
        table, extra, proba = _recode(table, extra, truth, pred, proba, positive, metric)
    reader = _reader(table, truth, pred, proba, loss, metric)
    group_name = _find(table, "group", group)
    columns = {"fold": fold_name, **reader.columns}
    counted = reader.positive() if positive is None else str(positive)
    if counted is not None:
        columns["positive class"] = counted
    if group_name is not None:
        columns["group"] = group_name
    used = [columns[what] for what in ("fold", "truth", "group") if what in columns]
    used += reader.source
    _check_run(table, fold_name, used)
    parts = _rounds(table, used)
    notes = _same_ids(parts[0], used, group_name)
    run, *others = [_Run(reader, part, columns, level, seed) for part in parts]
    if others:
        if extra:
            raise ValueError("repeated cross-validation needs no extra models")
        run.join(others, own_seeds)
    return run.report(extra, extra_fits, columns, notes)


class _Run:
    """The finished run in the file: values, folds, and the two intervals that need no more fits.

    These use all rows. The extra models need folds of one size, for which a few rows are set aside
    at random, see :func:`cvtrace._splits.make_split`.
    """

    def __init__(self, reader, table, columns, level, seed):
        fold = table[columns["fold"]]
        self.y = table[columns["truth"]] if "truth" in columns else np.zeros(len(fold))
        self.groups = table[columns["group"]] if "group" in columns else None
        self.reader, self.table, self.metric = reader, table, reader.metric
        self.level, self.seed, self.rounds, self.own_seeds = level, seed, [self], False
        self.labels, self.row_fold = np.unique(fold, return_inverse=True)
        self.row_fold = self.row_fold.reshape(-1)
        self.whole = isinstance(self.metric, FoldScoring)  # a score of a whole fold
        self._check_groups()
        self.estimate, self.per_unit, self.within = self._summary()
        # C is at most mu_bound(K, b) D for any learner that treats its rows alike (overlap theorem)
        self.factor = sqrt(1 + mu_bound(len(self.labels), int(np.bincount(self.unit_fold).min())))

    @property
    def usual(self) -> float:
        """Half the length of the usual interval."""
        return float(norm.isf((1 - self.level) / 2) * sqrt(self.within / len(self.per_unit)))

    def join(self, others, own_seeds):
        """Average over the rounds of repeated cross-validation, this one and ``others``."""
        if self.whole:
            raise ValueError(f"rounds cannot be compared for {self.metric.name}, the score of a "
                             "whole fold; use one with a value per row, such as 'brier_score'")
        if not all(np.array_equal(run.y, self.y) for run in others):
            raise ValueError("the rounds disagree on the true value of a row; do the ids match?")
        self.rounds, self.own_seeds = [self, *others], own_seeds
        self.estimate = float(np.mean([run.estimate for run in self.rounds]))
        self.within = float(np.mean([run.within for run in self.rounds]))

    def _check_groups(self):
        """Whole groups in every fold, and two or more of them."""
        if self.whole and self.groups is not None:
            raise ValueError(f"{self.metric.name} is not available for groups; try 'brier_score' "
                             "or 'accuracy'")
        n = len(self.row_fold)
        self.unit = np.arange(n) if self.groups is None else group_units(self.groups)
        self.unit_fold = np.zeros(self.unit.max() + 1, dtype=int)
        self.unit_fold[self.unit] = self.row_fold
        if not np.array_equal(self.unit_fold[self.unit], self.row_fold):
            raise ValueError("a group is split between folds, so its rows were also training rows "
                             "of the model that scores it; a longer interval cannot repair this "
                             "run")
        if len(self.labels) < 2 or np.bincount(self.unit_fold).min() < 2:
            raise ValueError("need two folds or more, with two "
                             f"{'groups' if len(self.unit_fold) < n else 'rows'} or more in each")

    def _summary(self):
        """The score, one value per row or group, and the variance within folds."""
        metric, output = self.metric, self.reader.output(self.table)
        raw = from_output(metric, output)[:, 0] if self.whole else np.asarray(
            metric.rows(self.y, output, self.reader.classes), dtype=float)
        if not np.isfinite(raw).all():
            raise ValueError("the score of a row is infinite or not a number; check the "
                             "predictions")
        folds = [np.flatnonzero(self.unit_fold == k) for k in range(len(self.labels))]
        if self.whole:
            code = np.searchsorted(metric.classes, self.y)
            by_fold, values = shares(metric, code, raw, folds)
            estimate = float(by_fold.mean())
            variance = [metric.score.variance(code[rows], values[rows] - score)
                        for rows, score in zip(folds, by_fold, strict=True)]
        else:
            values = metric.pool(self.y, raw)(self.y, raw) if metric.pool else raw
            estimate = float(values.mean())
            if self.groups is not None:
                values = unit_losses(values, self.unit, estimate)
            variance = [values[units].var(ddof=1) for units in folds]
        within = sum(len(units) * v for units, v in zip(folds, variance, strict=True)) / len(values)
        check_squares(within)
        return estimate, values, within

    def report(self, extra, extra_fits, columns, notes) -> AuditReport:
        """The interval that the extra models allow, and what to train next."""
        low, high = (self.estimate + s * self.factor * self.usual for s in (-1, 1))
        found = dict(low=low, high=high, widening=self.factor, method="worst_case", extra_fits=0,
                     next_fit=None)
        engine = self._engine(extra) if len(self.rounds) == 1 else None
        if len(self.rounds) > 1:
            found |= self._between_rounds(notes)
        elif engine is None:
            if extra:
                raise ValueError("the folds differ too much in size to use extra predictions")
            notes.append("the folds differ much in size, so the factor is approximate and no extra "
                         "model is planned")
        else:
            found |= self._measured(engine, extra_fits, notes)
        if self.within == 0 and found["method"] != "certificate":
            found |= dict(low=-np.inf, high=np.inf)
            if not self.whole or engine is None:  # else the engine says it
                notes.append("all rows of a fold have the same score and its range is not known: "
                             "no interval can be given")
        warnings = self._odd_ranking(columns)
        if self.whole and engine is not None:
            warnings += engine.few_rows()
        if len(self.per_unit) < 50:
            warnings.append(f"only {len(self.per_unit)} "
                            f"{'rows' if self.groups is None else 'groups'}; take every interval "
                            "as a rough guide")
        ends = [self.estimate + s * half for half in (self.usual, self.factor * self.usual)
                for s in (-1, 1)]
        a, b, c, d, found["low"], found["high"] = (
            to_user(self.metric, value) for value in (*ends, found["low"], found["high"]))
        sizes = np.bincount(self.row_fold).tolist()
        return AuditReport(
            metric=self.metric.name, label=self.metric.label,
            score=self.metric.report(self.estimate), level=self.level, usual_low=a, usual_high=b,
            worst_low=c, worst_high=d, worst_factor=self.factor, n_rows=len(self.row_fold),
            n_groups=None if self.groups is None else len(self.per_unit),
            fold_sizes=dict(zip(map(str, self.labels), sizes, strict=True)),
            greater_is_better=self.metric.greater_is_better, columns=columns,
            rounds=len(self.rounds), warnings=tuple(warnings), notes=tuple(notes), **found)

    def _odd_ranking(self, columns) -> list[str]:
        """Labels where a ranking is needed, or probabilities that seem to be of the other class."""
        output, classes = self.reader.output(self.table), self.reader.classes
        name = self.reader.source[0]
        if self.whole and self.metric.looks_at == "ranking" and np.isin(output, classes).all():
            return [f"{name!r} holds labels; the {self.metric.label} is made for probabilities, "
                    "which rank the rows"]
        if "probability" not in columns or output.ndim > 1 or len(classes) != 2:
            return []
        second = self.y == classes[1]
        n, m = len(second), int(second.sum())
        auc = (rankdata(output)[second].sum() - m * (m + 1) / 2) / (m * (n - m))
        if auc > 0.5 - 5 * sqrt((n + 1) / (12 * m * (n - m))):  # three wide standard errors
            return []
        counted = columns.get("positive class", str(classes[1]))
        other = f"not {counted!r}" if classes.dtype == bool else repr(str(classes[0]))
        return [f"{name!r} is high where the truth is {other}, but it was read as the probability "
                f"of {counted!r}. If that is wrong, name its label with --positive"]

    def _between_rounds(self, notes) -> dict:
        """The interval from the differences between the rounds."""
        bounds = self.metric.bounds if self.groups is None else None
        if self.within == 0 and bounds is None:
            return {}
        tables = [np.stack([getattr(run, name) for run in self.rounds])
                  for name in ("per_unit", "unit_fold")]
        options = dict(level=self.level, loss_bounds=bounds, own_seeds=self.own_seeds)
        bar = swap_bar(*tables, **options)
        if bar["branch"] == "zero_bridge":
            return dict(low=bar["low"], high=bar["high"], method="certificate",
                        widening=float("inf"))
        if len({by_first_row(fold).tobytes() for fold in tables[1]}) < len(self.rounds):
            # some rounds have the same folds: the usual interval is that of their average
            self.within *= (bar["conventional_half"] / self.usual) ** 2
        widening = min(sqrt(1 + bar["ratio"]), self.factor)
        if widening == self.factor:
            bar = swap_bar(*tables, limit=self.factor**2, **options)
        low, high = (self.estimate + s * widening * self.usual for s in (-1, 1))
        notes.append(bar["why"])
        return dict(low=low, high=high, method="new_seed" if isnan(bar["size_ratio"]) else
                    "repeats", widening=widening, noise_sd=bar["noise_sd"],
                    more_rounds=bar["more_rounds"])

    def _engine(self, extra):
        """An engine that plays back the models of the files, or None if folds differ too much."""
        try:
            split = make_split(self.row_fold, len(self.row_fold), self.y, self.groups, False,
                               np.random.default_rng(self.seed))
        except ValueError:
            return None
        recorded = _Recorded(self.reader, self.table, self.y, self.row_fold, split.row_fold, extra)
        engine = make_engine([recorded], self.y, split, self.level, self.seed)
        engine.run_folds()
        return engine

    def _measured(self, engine, extra_fits, notes) -> dict:
        """The interval from the extra models so far, or the next model to train."""
        bar = engine.worst_case()
        if bar.method == "certificate":
            return dict(low=min(bar.low, self.estimate), high=max(bar.high, self.estimate),
                        method="certificate", widening=float("inf"))
        if self.within == 0 or bar.within == 0:  # a refit teaches nothing
            return {}
        try:
            bar = engine.by_plan() if extra_fits == 1 else engine.by_refits(extra_fits)
        except _Needed as need:
            fold = None if need.fold is None else str(self.labels[need.fold])
            return dict(next_fit=NextFit(engine.candidates[0].used + 1, extra_fits, fold,
                                         need.train, need.predict, need.left_out))
        widening = bar.half / bar.usual_half
        if bar.noise_sd > 1 and widening > 0.999 * self.factor:
            notes.append("a few rows change this learner too erratically to shorten the longest "
                         "interval")
        low, high = (self.estimate + s * widening * self.usual for s in (-1, 1))
        return dict(low=low, high=high, method=bar.method, extra_fits=bar.extra_fits,
                    widening=widening, noise_sd=bar.noise_sd)
