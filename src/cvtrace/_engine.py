"""Runs K-fold cross-validation and measures the covariance between the folds.

One candidate gives the interval for a score, two candidates that for a difference. The statistics
come from :mod:`cvtrace.core`, :mod:`cvtrace.echo` and :mod:`cvtrace.swap`; this module trains,
scores and keeps count.
"""

from __future__ import annotations

import warnings
from dataclasses import dataclass, field, replace
from math import sqrt

import numpy as np
from scipy.stats import norm
from scipy.stats import t as student

from ._formulas import NoFormula, find_formula, most_rows
from ._parallel import run_all
from ._scoring import Scoring, likely_labels
from ._splits import Split
from .bridge import ZeroBridge
from .core import CVTraceResult, chunked_trace, mu_bound, within_fold_variance
from .echo import echo_bar
from .models.base import Model
from .swap import planned_fold, swap_bar
from .units import unit_fit, unit_losses


@dataclass
class Bar:
    """An interval for a mean of values, and what was measured to get it."""

    estimate: float
    low: float
    high: float
    usual_half: float
    method: str  # see CrossValCI
    extra_fits: int
    ratio: float = float("nan")  # covariance between folds / variance within folds
    noise_sd: float = 0.0  # standard error of that ratio
    df: float = float("inf")
    se: float = 0.0
    se_cap: float = float("inf")  # standard error in the worst case
    within: float = 0.0
    values: np.ndarray = field(default=None, repr=False)
    why: str = ""  # reason for the way of measuring, for repeated cross-validation
    more_rounds: str = ""  # what more rounds would do to the length

    @property
    def half(self) -> float:
        return (self.high - self.low) / 2

    @property
    def p_value(self) -> float:
        """Two-sided p-value for a mean of zero: below ``1 - level`` if the interval omits zero."""
        if not self.within > 0 or not np.isfinite(self.half):
            return 1.0
        size = abs(self.estimate)
        tails = [norm.sf(size / self.se_cap)]
        if self.se > 0:
            tails.append(student.sf(size / self.se, self.df))
        return float(min(1.0, 2 * min(tails)))


# -------------------------------------------------------------------------------------- one learner
NO_CLONE = ("scikit-learn cannot copy {0}, so it cannot be trained once per fold. Pass a function "
            "that builds and trains it: lambda X, y: {0}(...).fit(X, y)")


def seeded(model, seed: int):
    """Copy of an estimator whose unset ``random_state`` parameters are set to ``seed``.

    The extra fits repeat the training of a fold model without a few rows. With a fresh seed they
    would mostly show the randomness of training.
    """
    from sklearn.base import clone

    try:
        copy = clone(model)
    except (TypeError, RuntimeError) as error:
        raise TypeError(NO_CLONE.format(type(model).__name__)) from error
    names = {name: seed for name, value in copy.get_params(deep=True).items()
             if value is None and name.split("__")[-1] in ("random_state", "random_seed")}
    if any(name.endswith("random_state") for name in names):  # some learners accept one of the two
        names = {name: value for name, value in names.items() if name.endswith("random_state")}
    return copy.set_params(**names) if names else copy


def take(X, rows):
    """Rows of an array, a data frame, a sparse matrix or a list."""
    from sklearn.utils import _safe_indexing

    return _safe_indexing(X, rows)


def with_rows(X):
    """A sparse matrix in a format that has rows; ``scipy.sparse.hstack`` returns one that has not.

    Everything else as it is.
    """
    return X.tocsr() if hasattr(X, "tocsr") and X.format in ("bsr", "coo", "dia") else X


class Candidate:
    """A learner together with the score it is judged by.

    ``params`` are arguments of its training. Those with one entry per row, such as
    ``sample_weight``, are cut to the training rows.
    """

    def __init__(self, model, X, y, metric: Scoring, seed: int, params=None):
        self.metric, self.X, self.y, self.params = metric, with_rows(X), y, dict(params or {})
        self.given = model
        if isinstance(model, Model):
            self.kind = "package"
            if self.params:
                raise ValueError("models of this package take no params")
            if hasattr(X, "tocsr"):
                raise ValueError("models of this package need a dense X; pass X.toarray()")
        elif hasattr(model, "fit"):
            self.kind, model = "estimator", seeded(model, seed)
        elif callable(model):
            self.kind = "function"
        else:
            raise TypeError("model must be an estimator or a function fit(X, y) that returns "
                            "predict or a fitted model")
        self.model = model

    def reseeded(self, seed: int) -> Candidate:
        """The same learner with another value for the seeds that the user left open."""
        return Candidate(self.given, self.X, self.y, self.metric, seed % 2**32, self.params)

    def train(self, rows):
        """The model trained on these rows, or for a function of the user what it returned."""
        X, y = take(self.X, rows), self.y[rows]
        if self.kind == "package":
            return self.model.fit(np.asarray(X), y)
        options = {name: take(value, rows) if _one_per_row(value, len(self.y)) else value
                   for name, value in self.params.items()}
        if self.kind == "function":
            return self.model(X, y, **options)
        from sklearn.base import clone

        return clone(self.model).fit(X, y, **options)

    def values(self, train, test) -> np.ndarray:
        """Train on the rows ``train`` and return one value for each row of ``test``."""
        fitted, X, y, metric = self.train(train), take(self.X, test), self.y[test], self.metric
        if self.kind == "package":
            return checked(fitted.losses(np.asarray(X), y), len(y))
        classes, output = np.asarray(getattr(fitted, "classes_", np.unique(self.y[train]))), None
        if metric.needs == "model":
            output = metric.rows_of_model(fitted, X, y)
        elif self.kind == "estimator":
            output = model_output(fitted, metric.needs, X)
        else:
            output = np.asarray(prediction(fitted, metric.needs)(X))
            if metric.name == "accuracy":
                output = likely_labels(output, classes)
        return checked(metric.rows(y, output, classes), len(y))

    def formula(self):
        """``fit(X, y)`` with a deletion formula, or None."""
        if self.params:
            return None  # the formulas are for rows of equal weight
        if self.kind == "package":
            return self.model if self.model.has_deletion else None
        return find_formula(self.model, self.metric.needs) if self.kind == "estimator" else None

    def most_rows(self) -> int:
        """Rows up to which the formula is worth its time."""
        return most_rows(self.model if self.kind == "estimator" else None)


def model_output(fitted, needs, X):
    """What the score looks at: predictions or class probabilities of a fitted estimator."""
    if needs == "predict":
        return fitted.predict(X)
    if not hasattr(fitted, "predict_proba"):
        raise ValueError(f"this score needs class probabilities, which {type(fitted).__name__} "
                         "does not give")
    return fitted.predict_proba(X)


def prediction(fitted, needs):
    """``predict`` from what a training function returned: itself, or a method of a model."""
    methods = ("predict",) if needs == "predict" else ("predict_proba", "predict")
    method = next((getattr(fitted, name) for name in methods if hasattr(fitted, name)), fitted)
    if not callable(method):
        raise TypeError("the training function must return a function predict(X) or a fitted model "
                        f"with a method predict, not {type(fitted).__name__}")
    return method


def _one_per_row(value, n) -> bool:
    """Whether an argument of the training has one entry for every row of the data."""
    return hasattr(value, "__len__") and not isinstance(value, str | dict) and len(value) == n


def checked(values, size):
    """One finite value per row, or an error that says what is wrong."""
    values = np.asarray(values)
    if values.dtype != bool:  # booleans tell that the range is 0 to 1
        values = values.astype(float)
    if values.shape != (size,):
        raise ValueError(f"the score must give one value per row, shape ({size},), but gave shape "
                         f"{values.shape}; do not average over the rows")
    if not np.isfinite(values).all():
        raise ValueError("the score of a row is infinite or not a number")
    return values


# ------------------------------------------------------------------------------------------- engine
class Engine:
    """Cross-validation of one candidate, or of two with their difference as the value of a row."""

    def __init__(self, candidates, y, split: Split, level: float, seed: int, n_jobs=None):
        self.candidates, self.y, self.split = candidates, y, split
        self.level, self.seed, self.n_jobs = level, seed, n_jobs
        self.signs = (1.0, -1.0)[: len(candidates)]
        self.row_fold = split.row_fold
        self.scored = np.flatnonzero(self.row_fold >= 0)
        self.place = np.full(len(y), -1)  # of a row in ``scored``
        self.place[self.scored] = np.arange(len(self.scored))
        self.limit = 1 + mu_bound(split.K, split.b)
        self.trained = 0  # extra fits of one candidate

    @property
    def bounds(self):
        """Range of the values if it is known and every row is its own unit.

        Differences of two scores are handled elsewhere.
        """
        alone = len(self.candidates) == 1 and self.split.unit is None
        return self.candidates[0].metric.bounds if alone else None

    # ---- K fold fits
    def _parts(self, k):
        """Training rows and held-out rows of fold ``k``."""
        return np.flatnonzero(self.row_fold != k), np.flatnonzero(self.row_fold == k)

    @staticmethod
    def _evaluate(candidate, train, test):
        return candidate.values(train, test)

    def run_folds(self, planned=None, own_seeds=False):
        """Fit the K fold models of every candidate and score their held-out rows.

        ``planned`` holds the training and the test rows of one more model per candidate, which is
        trained at the same time. The values of its test rows are returned. With ``own_seeds`` no
        two models of a candidate have the same seed.
        """
        parts = [self._parts(k) for k in range(self.split.K)] + ([planned] if planned else [])
        jobs = [(candidate.reseeded(self.seed + i) if own_seeds else candidate, *part)
                for candidate in self.candidates for i, part in enumerate(parts)]
        found = run_all(self._evaluate, jobs, self.n_jobs)
        found = [found[i : i + len(parts)] for i in range(0, len(found), len(parts))]
        self._store_folds([own[: self.split.K] for own in found])
        if planned:
            return self._combined(planned[1], [own[-1].astype(float) for own in found])

    def _store_folds(self, found):
        """Keep the values of the held-out rows, one list of K arrays per candidate."""
        raw = np.zeros((len(self.candidates), len(self.y)))
        for i, (candidate, by_fold) in enumerate(zip(self.candidates, found, strict=True)):
            for k, values in enumerate(by_fold):
                raw[i, self.row_fold == k] = values
            if candidate.metric.bounds is None and all(v.dtype == bool for v in by_fold):
                candidate.metric = replace(candidate.metric, bounds=(0.0, 1.0), limits=(0.0, 1.0))
        self._store(raw)

    def _store(self, raw):
        self.raw, rows = raw, self.scored
        self._finish = [c.metric.pool(self.y[rows], raw[i, rows]) if c.metric.pool else None
                        for i, c in enumerate(self.candidates)]
        self.values = self._combined(rows, raw[:, rows])

    def _final(self, i, y, raw):
        return raw if self._finish[i] is None else self._finish[i](y, raw)

    def _combined(self, rows, raw):
        """Value of the listed rows from the raw values of the candidates, on the final scale."""
        return sum(sign * self._final(i, self.y[rows], raw[i])
                   for i, sign in enumerate(self.signs))

    def scores(self):
        """Score of every candidate over all scored rows, on the scale of the user."""
        rows = self.scored
        return [c.metric.report(self._final(i, self.y[rows], self.raw[i, rows]).mean())
                for i, c in enumerate(self.candidates)]

    def fold_scores(self, i=0):
        """Score of every fold for candidate ``i``, on the scale of the user."""
        metric, out = self.candidates[i].metric, []
        for k in range(self.split.K):
            rows = self.row_fold == k
            values = self.raw[i, rows]
            out.append(metric.fold_score(self.y[rows], values) if metric.fold_score
                       else metric.report(values.mean()))
        return np.array(out)

    # ---- units: rows, or groups of rows
    def _per_unit(self, values):
        """One value per scored unit from the values of the scored rows."""
        if self.split.unit is None:
            return values
        return unit_losses(values, self._unit(), float(self.values.mean()))

    def _unit(self):
        """Number of the scored unit of every scored row."""
        units = self.split.scored_units()
        return np.searchsorted(units, self.split.unit[self.scored])

    def unit_values(self):
        """One value per scored unit and the fold of every scored unit."""
        return self._per_unit(self.values), self.split.unit_fold[self.split.scored_units()]

    def _within(self, values, fold) -> float:
        """Variance ``D`` within folds, the mean of the K sample variances."""
        folds = np.argsort(fold, kind="stable").reshape(self.split.K, self.split.b)
        return within_fold_variance(values, folds)

    def _usual_half(self, within):
        return float(norm.isf((1 - self.level) / 2) * sqrt(within / self.split.n_units))

    # ---- without extra fits
    def by_formula(self) -> Bar:
        """All single deletions from the K fits. Raises :class:`NoFormula` if that is impossible."""
        builders = [c.formula() for c in self.candidates]
        if self.split.unit is not None or None in builders or len(self.scored) > max(
                c.most_rows() for c in self.candidates):
            raise NoFormula("not available")
        X = _numeric(self.candidates[0].X)
        K, b = self.split.K, self.split.b
        fold_rows = np.stack([self._parts(k)[1] for k in range(K)])
        fits, raw = [], np.zeros((len(self.candidates), len(self.y)))
        for i, (candidate, build) in enumerate(zip(self.candidates, builders, strict=True)):
            fits.append([])
            for k in range(K):
                train, test = self._parts(k)
                fit = _Deletions(candidate, build, X[train], self.y[train], X[test], self.y[test])
                fit.values = fit.values.astype(float)
                raw[i, test] = fit.values
                fits[i].append((fit, train))
        self._store(raw)

        def block(t, s):
            """Changes of the values of fold ``t`` when single rows of fold ``s`` are deleted."""
            total, rows = np.zeros((b, b)), fold_rows[t]
            for i, sign in enumerate(self.signs):
                fit, train = fits[i][t]
                new = fit.deleted(np.searchsorted(train, fold_rows[s]))
                full = self._final(i, self.y[rows], fit.values)[:, None]
                total += sign * (full - self._final(i, self.y[rows][:, None], new))
            return total

        # C is the mean of d_ij d_ji over pairs of rows from different folds, where d_ij is the
        # change of value i when row j is deleted (deletion identity).
        folds = self.place[fold_rows]
        C, q, sums = chunked_trace(block, folds)
        D = within_fold_variance(self.values, folds)
        result = CVTraceResult(self.values, folds, D, C, q, sums, method="analytic",
                               n_base_fits=K * len(fits), loss_bounds=self.bounds)
        report = result.interval_report(self.level)
        method = "certificate" if report.branch == "zero_bridge" else "formula"
        return Bar(result.estimate, report.lower, report.upper, self._usual_half(D), method, 0,
                   C / D if D > 0 else float("nan"), 0.0, result.df(), result.standard_error(),
                   within=D, values=self.values)

    # ---- with extra fits
    def by_plan(self) -> Bar:
        """One extra fit per candidate, a new fold, trained together with the K others."""
        return self._one_more(self.planned(), "new_fold")

    def planned(self) -> np.ndarray:
        """Units of the new fold."""
        units, fold = self.split.scored_units(), self.split.unit_fold
        # Not by class: with cells that are rounded to whole rows the variance can be too small.
        return units[planned_fold(fold[units], seed=self.seed)]

    def need_all_classes(self) -> None:
        """An error if a model of :meth:`by_plan` would be trained without one of the classes."""
        rows = np.arange(len(self.y)) if self.split.unit is None else self.split.unit
        held_out = [self.row_fold == k for k in range(self.split.K)]
        held_out.append(np.isin(rows, self.planned()))
        classes, codes = np.unique(np.asarray(self.y), return_inverse=True)
        codes = codes.reshape(-1)
        short = [np.bincount(codes[~test], minlength=len(classes)) == 0 for test in held_out]
        if np.any(short):
            c = int(np.argmax(np.any(short, axis=0)))
            raise ValueError(
                f"with extra_fits=1 a training set has no row of class {classes[c]}, which has "
                f"{np.sum(codes == c)} of {len(codes)} rows. The guarantee for one extra fit needs "
                "folds that are not drawn class by class, and this class is too small for that. "
                "Use more rows, or more of this class. Or pass folds of your own that are drawn "
                "class by class, for example cv=StratifiedKFold(5, shuffle=True, random_state=0); "
                "the interval then has no guarantee, and a warning says so. If you did that "
                "already, the new fold holds out every row of the class, and only more rows help")

    def by_seed(self) -> Bar:
        """One extra fit per candidate, the first fold with a new seed, together with the K others.

        Every fit gets a seed of its own.
        """
        return self._one_more(np.flatnonzero(self.split.unit_fold == 0), "new_seed")

    def _one_more(self, held_out, method) -> Bar:
        """The K folds and one more model per candidate, which is tested on the given units."""
        units, fold = self.split.scored_units(), self.split.unit_fold
        rows = np.arange(len(self.y)) if self.split.unit is None else self.split.unit
        test = np.isin(rows, held_out)
        extra = self.run_folds((np.flatnonzero(~test), np.flatnonzero(test)), method == "new_seed")
        again, second = self.values.copy(), np.full(len(fold), -1)
        again[self.place[test]], second[held_out] = extra, 0
        table = np.full((2, len(fold)), np.nan)
        table[:, units] = self._per_unit(self.values), self._per_unit(again)
        bar = self._from_rounds(table, np.stack([fold, second]), method)
        bar.extra_fits = len(self.candidates)
        return bar

    def by_repeats(self, others: list[Engine]) -> Bar:
        """Repeated cross-validation: this round and those of ``others``, and no other fit.

        Every fit gets a seed of its own.  A learner that shuffles or resamples its training rows
        has to do it anew each time, see :func:`cvtrace.swap_bar`.
        """
        engines, K, learner = [self, *others], self.split.K, self.candidates[0]
        jobs = [(learner.reseeded(self.seed + i * K + k), *engine._parts(k))
                for i, engine in enumerate(engines) for k in range(K)]
        found = run_all(self._evaluate, jobs, self.n_jobs)
        for i, engine in enumerate(engines):
            engine._store_folds([found[i * K : (i + 1) * K]])
        table = np.full((len(engines), len(self.split.unit_fold)), np.nan)
        for row, engine in zip(table, engines, strict=True):
            row[engine.split.scored_units()] = engine.unit_values()[0]
        return self._from_rounds(table, np.stack([e.split.unit_fold for e in engines]), "repeats")

    def _from_rounds(self, values, folds, method) -> Bar:
        """The interval of :func:`cvtrace.swap_bar`: one row per round and one column per unit."""
        if method != "repeats" and _no_spread(*self.unit_values()):
            return self.worst_case()
        # here every fit has a seed of its own; a new fold never repeats another one
        options = dict(level=self.level, loss_bounds=self.bounds, own_seeds=True)
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", RuntimeWarning)  # the notes of the result say it
            bar = swap_bar(values, folds, **options)
            if bar["ratio"] > bar["limit"] - 1:  # more than any learner can need
                bar = swap_bar(values, folds, limit=bar["limit"], **options)
        n, usual = self.split.n_units, bar["conventional_half"]
        D = (usual / norm.isf((1 - self.level) / 2)) ** 2 * n
        if D == 0 and bar["branch"] != "zero_bridge":
            bar["low"], bar["high"] = -np.inf, np.inf
        if D > 0 and np.isnan(bar["size_ratio"]):  # all rounds had the same folds
            method = "new_seed"
        method = "certificate" if bar["branch"] == "zero_bridge" else method
        return Bar(bar["estimate"], bar["low"], bar["high"], usual, method, 0, bar["ratio"],
                   bar["noise_sd"], se=sqrt(D * (1 + bar["ratio"]) / n) if D > 0 else 0.0,
                   se_cap=sqrt(bar["limit"] * D / n), within=D, values=self.values, why=bar["why"],
                   more_rounds=bar["more_rounds"])

    def by_refits(self, extra_fits: int) -> Bar:
        """Pairs of extra fits per candidate; the second of a pair is chosen after the first."""
        values, fold = self.unit_values()
        if _no_spread(values, fold):
            return self.worst_case()
        # The rows to leave out depend on the signs of the losses. One orientation gives the same
        # interval for a score and for its negative, and for A - B and B - A.
        sign, bounds = -1.0 if values.mean() < 0 else 1.0, self.bounds
        if bounds is not None and sign < 0:
            bounds = -bounds[1], -bounds[0]
        fit = self._fit_function()
        if self.split.unit is not None:
            fit = unit_fit(fit, self._unit(), fold)
        self.trained = 0
        bar = echo_bar(lambda w: sign * fit(w), fold, rounds=extra_fits // 2, level=self.level,
                       seed=self.seed, limit=self.limit, loss_bounds=bounds)
        low, high = sorted((sign * bar["low"], sign * bar["high"]))
        D, n = self._within(values, fold), self.split.n_units
        variance = D * float(np.clip(1 + bar["ratio"], 1, self.limit))
        method = "certificate" if bar["branch"] == "zero_bridge" else "two_fits"
        return Bar(sign * bar["estimate"], low, high, self._usual_half(D), method,
                   self.trained * len(self.candidates), bar["ratio"], bar["noise_sd"], bar["df"],
                   sqrt(variance / n), sqrt(self.limit * D / n), D, self.values)

    def _fit_function(self):
        """``fit(w)`` for :func:`cvtrace.echo_bar`, with the K fold fits already done.

        Values are computed for the rows without weight only. No other value is ever used.
        """
        def fit(w):
            train, left_out, known = self._task(w)
            out = np.zeros(len(self.scored))
            if known:
                out[self.place[left_out]] = self.values[self.place[left_out]]
            else:
                self.trained += 1
                raw = [c.values(train, left_out) for c in self.candidates]
                out[self.place[left_out]] = self._combined(left_out, raw)
            return out

        return fit

    def _task(self, w):
        """Rows that the weights of the scored rows train on, rows they leave out, and whether these
        are the rows of one fold, so that the model is known."""
        keep = np.ones(len(self.y), dtype=bool)
        keep[self.scored] = np.asarray(w) > 0
        left_out = np.flatnonzero(~keep)
        own = self.row_fold == self.row_fold[left_out[0]]
        return np.flatnonzero(keep), left_out, np.array_equal(~keep, own)

    # ---- no information
    def worst_case(self) -> Bar:
        """The usual interval times the largest factor that any symmetric learner can need."""
        values, fold = self.unit_values()
        K, b, n = self.split.K, self.split.b, self.split.n_units
        D, estimate, method = self._within(values, fold), float(values.mean()), "worst_case"
        usual = self._usual_half(D)
        half = sqrt(self.limit) * usual  # C is at most mu_bound(K, b) D (overlap theorem)
        low, high = estimate - half, estimate + half
        bounds = self.candidates[0].metric.bounds if len(self.candidates) == 1 else None
        if bounds is not None:
            bridge = ZeroBridge(bounds, self.level)
            in_order = values[np.argsort(fold, kind="stable")]
            if self.split.unit is not None:
                if D == 0 and estimate in bounds:
                    low, high = self._group_certificate(bridge, estimate)
                    method = "certificate"
            elif bridge.applies(in_order, D, n, K=K):
                low, high = bridge.interval(in_order, D, K, b)
                method = "certificate"
        if D == 0 and method != "certificate":
            low, high = -np.inf, np.inf
        return Bar(estimate, low, high, usual, method, 0, se_cap=sqrt(self.limit * D / n), within=D,
                   values=self.values)

    def _group_certificate(self, bridge, estimate):
        """No wrong row in any group, or only wrong rows.

        The certificate bounds the share of groups with an error. The share of rows is at most
        larger by the factor largest group / average group.
        """
        size = np.bincount(self._unit())
        lo, hi = bridge.bounds
        K, b = self.split.K, self.split.b
        share = ZeroBridge((0.0, 1.0), self.level).interval(np.zeros(K * b), 0.0, K, b)[1]
        width = min(1.0, share * size.max() / size.mean()) * (hi - lo)
        return (lo, lo + width) if estimate == lo else (hi - width, hi)


def _no_spread(values, fold) -> bool:
    """All values of a fold are equal, so that a refit teaches nothing."""
    return all(np.ptp(values[fold == k]) == 0 for k in range(fold.max() + 1))


class _Deletions:
    """A fold model whose values without any single training row are known."""

    def __init__(self, candidate, build, X_train, y_train, X_test, y_test):
        self.metric, self.X, self.y = candidate.metric, X_test, y_test
        self.package = candidate.kind == "package"
        if self.package:
            self.fit = build.fit(X_train, y_train)
            self.values = checked(self.fit.losses(X_test, y_test), len(y_test))
            return
        self.fit = build(X_train, y_train)
        self.fit.check(X_test)
        self.classes = self.fit.classes
        self.values = checked(self._rows(y_test, self.fit.output(X_test)), len(y_test))

    def _rows(self, y, output):
        return self.metric.rows(y, output, self.classes)

    def deleted(self, cols):
        """Values with training row ``cols[j]`` deleted, shape ``(rows, len(cols))``."""
        m, r = len(self.y), len(cols)
        if self.package:
            return self.values[:, None] - self.fit.delta(self.X, self.y, cols)
        output = self.fit.deleted(self.X, cols)
        flat = output.reshape((m * r,) + output.shape[2:])
        return checked(self._rows(np.repeat(self.y, r), flat), m * r).reshape(m, r)


def _numeric(X):
    """A plain float array, or no formula: refitting works with any other container."""
    if hasattr(X, "tocsr"):
        raise NoFormula("sparse features")
    try:
        out = np.asarray(X, dtype=float)
    except (TypeError, ValueError) as exc:
        raise NoFormula("features that are not numbers") from exc
    if out.ndim != 2:
        raise NoFormula("features that are not a matrix")
    return out
