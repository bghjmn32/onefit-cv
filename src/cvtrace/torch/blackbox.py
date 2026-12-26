"""An interval for any training code: one more fold, or two fits that leave out a few rows."""

from __future__ import annotations

import gc
import inspect
import random
import time
import warnings
from collections.abc import Callable
from contextlib import contextmanager
from dataclasses import dataclass
from numbers import Integral

import numpy as np
import torch

from .._checks import check_count, check_level
from .._ci import CrossValCI
from .._scoring import ROW_SCORES
from .._splits import Split, make_split
from ..core import mu_bound
from ..echo import echo_bar
from ..swap import planned_fold, swap_bar
from ..units import unit_fit, unit_losses
from .rows import TrainRows, _calling

CLEAR, NOISY = 0.6, 2.0  # noise_sd: the interval is close to its ideal length, or mostly noise
NO_SPREAD = ("all held-out losses are equal within every fold and their range is not known: no "
             "interval can be given; pass loss_bounds, (0, 1) for a 0-1 loss")


def draw_folds(n, cv, seed, groups=None) -> tuple[Split, float]:
    """The folds, and the largest variance ``D + C`` in units of ``D`` that they allow.

    Rows left over from folds of one size train every model and are never scored. The bound of the
    overlap theorem needs folds drawn at random, or a learner that ignores the order of its rows.
    Batches follow this order, so given folds get the bound ``K`` that holds for every learner.
    """
    n, rng = check_count("n", n, 4), np.random.default_rng([check_count("seed", seed, 0), 5])
    split = make_split(cv, n, None, groups, False, rng)
    drawn = isinstance(cv, Integral)
    return split, 1 + mu_bound(split.K, split.b) if drawn else float(split.K)


def loss_result(bar: dict, losses, split: Split, *, level, limit, method, extra_fits, notes,
                metric="loss"):
    """The result for held-out ``losses`` and an interval with the keys of ``echo_bar``."""
    fold, score = split.row_fold, bar["estimate"]
    usual, half = bar["conventional_half"], bar["half"]
    if bar["branch"] == "undetermined":
        bar = {**bar, "low": -np.inf, "high": np.inf}
    known = ROW_SCORES.get(metric)
    return CrossValCI(
        metric=metric, label=known.label if known else metric, score=score, low=bar["low"],
        high=bar["high"], level=level,
        usual_low=score - usual, usual_high=score + usual,
        widening=half / usual if usual > 0 else float("inf"), extra_fits=extra_fits,
        fold_fits=split.K, method="certificate" if bar["branch"] == "zero_bridge" else method,
        n_rows=len(fold), n_scored=int(np.sum(fold >= 0)),
        n_groups=None if split.unit is None else split.n_units,
        greater_is_better=known.greater_is_better if known else False,
        ratio=bar["ratio"], noise_sd=bar.get("noise_sd", float("nan")), df=bar.get("df", np.inf),
        longest=bool(half > 0.999 * limit**0.5 * usual > 0), notes=tuple(notes), values=losses,
        folds=fold, fold_scores=np.array([losses[fold == k].mean() for k in range(split.K)]))


# --------------------------------------------------------------------------------------- fits
@contextmanager
def _seeded(seed):
    """Set the global generators, so that every refit starts alike, and restore them afterwards."""
    python, numpy = random.getstate(), np.random.get_state()
    devices = range(torch.cuda.device_count()) if torch.cuda.is_available() else ()
    with torch.random.fork_rng(devices=devices):
        random.seed(seed)
        np.random.seed(seed)
        torch.manual_seed(seed)
        try:
            yield
        finally:
            random.setstate(python)
            np.random.set_state(numpy)


def _one_per_row(value, rows):
    """The losses as float64, or as booleans, which declare a 0-1 loss."""
    if isinstance(value, torch.Tensor):
        value = value.detach().cpu()
        value = (value if value.dtype == torch.bool else value.double()).numpy()
    value = np.asarray(value)
    if value.shape != rows.shape:
        raise ValueError(f"eval_fn(idx) must return one loss per row, shape {rows.shape}, but "
                         f"returned shape {value.shape}: no average, reduction='none'")
    if value.dtype != bool:
        value = value.astype(float)
    if not np.isfinite(value).all():
        raise ValueError("eval_fn returned a loss that is not finite; did the training diverge?")
    return value


def _check_arguments(train_fn):
    """Say what ``train_fn`` must accept before Python complains about the call."""
    try:
        inspect.signature(train_fn).bind([], 0)
    except TypeError as error:
        raise TypeError("train_fn is called as train_fn(train_idx, seed), with the rows to train "
                        f"on and a seed; {error}") from None
    except ValueError:  # some functions written in C have no signature
        pass


class _Fits:
    """Calls ``train_fn`` for the K folds and for the extra models."""

    def __init__(self, train_fn: Callable, split: Split, seed: int):
        if not callable(train_fn):
            raise TypeError("train_fn must be a function train_fn(train_idx, seed)")
        _check_arguments(train_fn)
        self.train_fn, self.split, self.row_fold = train_fn, split, split.row_fold
        # Every fold has a seed of its own, a refit of the fold gets it again, and a new fold a new
        # one.
        states = np.random.SeedSequence([seed, 6]).generate_state(split.K + 1)
        self.seeds = (states >> 1).tolist()
        self.losses = np.full(len(self.row_fold), np.nan)
        self.count, self.asked, self.even, self._last = 0, True, True, None

    def fit(self, train_idx, seed, rows):
        """Train one model and return its losses at ``rows``."""
        start = time.perf_counter()
        with _calling(train_idx) as call, _seeded(seed):
            eval_fn = self.train_fn(train_idx, seed)
            if not callable(eval_fn) or isinstance(eval_fn, torch.nn.Module):
                raise TypeError("train_fn must return a function eval_fn(idx) with the losses of "
                                f"the rows idx, not {type(eval_fn).__name__}; for example "
                                "lambda idx: loss_fn(model(X[idx]), y[idx]) with reduction='none'")
            value = _one_per_row(eval_fn(rows), rows)
        self.asked &= call.asked
        self.even &= call.even
        del eval_fn
        if time.perf_counter() - start > 1:  # a Trainer sits in reference cycles with its model
            gc.collect()
            if torch.cuda.is_available():
                torch.cuda.empty_cache()
        return value

    def hold_out(self, held_out, seed):
        """Losses at the rows of the mask ``held_out`` of a model trained on all others."""
        rows = np.flatnonzero(~held_out)
        train_idx = TrainRows.of(rows, np.ones(len(rows), dtype=bool))
        return self.fit(train_idx, seed, np.flatnonzero(held_out))

    # ---- two extra fits
    def __call__(self, weight):
        """Losses of all rows, zero for those that are training rows."""
        kept = weight > 0
        fold = self._fold_without(kept)
        full, rows = np.flatnonzero(self.row_fold != fold), np.flatnonzero(self.row_fold == fold)
        value = self.fit(TrainRows.of(full, kept[full]), self.seeds[fold], rows)
        if self.count < self.split.K:
            self.losses[rows] = value
        self.count += 1
        out = np.zeros(len(self.row_fold), dtype=value.dtype)
        out[rows] = value
        return out

    def _fold_without(self, kept):
        """The fold that is held out: none of its rows is a training row."""
        inside = np.bincount(self.row_fold[kept & (self.row_fold >= 0)], minlength=self.split.K)
        empty = np.flatnonzero(inside == 0).tolist()
        if len(empty) > 1:  # all rows of the fold that was just refitted are left out as well
            empty.remove(self._last)
        self._last = empty[0]
        return empty[0]

    def by_unit(self):
        """The function that ``echo_bar`` calls, with one weight and one loss per scored unit."""
        units, unit = self.split.scored_units(), self.scored_unit()
        if self.split.unit is not None:
            return unit_fit(lambda weight: self(np.where(unit < 0, 1.0, weight)), unit,
                            self.split.unit_fold[units])

        def fit(weight):
            full = np.ones(len(unit))
            full[units] = weight
            return self(full)[units]

        return fit

    def scored_unit(self):
        """Number of the scored unit of every row, -1 for rows that are never scored."""
        units, place = self.split.scored_units(), np.full(len(self.split.unit_fold), -1)
        place[units] = np.arange(len(units))
        return place if self.split.unit is None else place[self.split.unit]

    # ---- one more fold
    def with_one_more(self, seed, again=False):
        """Losses and folds of two rounds for ``swap_bar``: the K folds, then a single one.

        This is a new fold, or ``again`` the first of the K with a new seed.
        """
        split, units, unit = self.split, self.split.scored_units(), self.scored_unit()
        by_fold = [self.hold_out(self.row_fold == k, self.seeds[k]) for k in range(split.K)]
        boolean = all(value.dtype == bool for value in by_fold)
        for k, value in enumerate(by_fold):
            self.losses[self.row_fold == k] = value
        new = np.flatnonzero(split.unit_fold[units] == 0) if again else planned_fold(
            split.unit_fold[units], seed=seed)
        more, test = self.losses.copy(), np.isin(unit, new)
        more[test] = self.hold_out(test, self.seeds[-1])
        scored, second = unit >= 0, np.full(len(split.unit_fold), -1)
        second[units[new]] = 0
        rounds = [self.losses[scored], more[scored]]
        if split.unit is not None:
            center = float(rounds[0].mean())
            rounds = [unit_losses(losses, unit[scored], center) for losses in rounds]
        table = np.full((2, len(split.unit_fold)), np.nan)  # rows left over have no loss
        table[:, units] = rounds
        return table, np.stack([split.unit_fold, second]), boolean


def cross_val_ci(
    train_fn: Callable, n: int, cv=5, extra_fits: int | str = 2, seed: int = 0, groups=None, *,
    level: float = 0.95, limit: float | None = None,
    loss_bounds: tuple[float, float] | None = None, metric: str = "loss",
) -> CrossValCI:
    """K-fold cross-validation of any training code, with an error bar for dependent folds.

    ::

        def train_fn(train_idx, seed):
            model = Net()
            loader = DataLoader(DropRows(data, train_idx), batch_size=32, shuffle=True)
            ...                                                     # your training loop
            return lambda idx: loss_per_row(model, idx)             # shape (len(idx),)

        print(cross_val_ci(train_fn, n=len(data)))

    The K fold models are trained first.  Then a few training rows are left out of one of them, and
    the losses that change most decide which rows are left out of a second one.  The two changes
    show the covariance between folds, which the usual error bar ignores.

    Two fits with the same ``seed`` must differ only by the rows left out: the same start, the same
    batches in the same order, the same noise.  The generators of Python, NumPy and PyTorch are set
    to ``seed`` before every call, which fixes the start, dropout and the shuffle.  The batches also
    depend on the number of rows, so build them with :class:`DropRows` or :func:`masked_sampler`,
    for models with dropout with ``weights=True``.
    Everything learned from data belongs into ``train_fn``: scaling, early stopping, tuning.
    :func:`refit_noise` measures what two identical fits differ by.

    If your training cannot be repeated that closely, take ``extra_fits=1``: one more model holds
    out a new fold, with new batches and a new seed.  The interval errs on the long side.  If a new
    seed alone changes many predictions, as with batch normalisation, large steps or augmentation,
    take ``extra_fits="seed"``: the first fold is trained once more with a new seed.

    Parameters
    ----------
    train_fn
        ``train_fn(train_idx, seed)`` trains one model and returns ``eval_fn``.  ``eval_fn(idx)``
        returns one loss per row, a tensor or an array.  Booleans declare a 0-1 loss.
    n
        Number of rows.
    cv
        Number of folds, drawn at random, or one label for every row, or a list of ``(train, test)``
        pairs.  If the folds do not come out equal, the few rows left over train every model and are
        not scored.
    extra_fits
        Models trained in addition: an even number, or 1 for a new fold, see
        :func:`cvtrace.swap_bar`.  More pairs average out noise: with four ``noise_sd`` is about 0.7
        times as large as with two.  ``"seed"`` trains the first fold once more with a new seed and
        takes what the seed changes out of the longest interval.
    seed
        Seed of the folds, of the rows left out, and of the seeds that ``train_fn`` receives, one
        for every fold.
    groups
        One identifier per row.  Rows of a group stay together, and groups count as observations.
    level
        Confidence level.
    limit
        Largest length of the interval relative to the usual one, squared.  The default is
        ``1 + mu_bound(K, b)``, about 2.7 for five folds, if the folds are drawn here, and ``K`` for
        given folds.
    loss_bounds
        Known range of the loss, used if it is rare or constant, see :func:`cvtrace.echo_bar`.
    metric
        What ``eval_fn`` returns, for print: ``"accuracy"`` if it tells which rows are right.

    Returns
    -------
    CrossValCI
        The result of :func:`cvtrace.cross_val_ci`, with the losses of the rows in ``values``.

    Notes
    -----
    The interval is about the average risk of the K fold models on new data.  Its coverage is a
    large-sample statement; with fewer than about 40 rows per fold take it as a rough guide.  With
    ``extra_fits=1`` the variance, before ``limit`` cuts it, is on average not below that of the
    error, for every number of rows, see the notes of :func:`cvtrace.swap_bar`.  If
    ``noise_sd`` is above 2 the reading is mostly noise and the interval is long.  No error bar
    repairs a network that was chosen in this very cross-validation, or copies of a row in several
    folds.

    Examples
    --------
    >>> import torch
    >>> from torch.utils.data import DataLoader, TensorDataset
    >>> from cvtrace.torch import DropRows, cross_val_ci
    >>> draw = torch.Generator().manual_seed(0)
    >>> X, noise = torch.randn(200, 5, generator=draw), torch.randn(200, generator=draw)
    >>> y = X[:, 0] + noise
    >>> def train_fn(train_idx, seed):
    ...     model = torch.nn.Linear(5, 1)
    ...     optimizer = torch.optim.SGD(model.parameters(), 0.1)
    ...     rows = DropRows(TensorDataset(X, y), train_idx)
    ...     for x_batch, y_batch in DataLoader(rows, batch_size=16, shuffle=True):
    ...         optimizer.zero_grad()
    ...         ((model(x_batch)[:, 0] - y_batch) ** 2).mean().backward()
    ...         optimizer.step()
    ...     return lambda idx: (model(X[idx])[:, 0] - y[idx]) ** 2
    >>> result = cross_val_ci(train_fn, n=200)
    >>> result.fold_fits, result.extra_fits, result.low < result.score < result.high
    (5, 2, True)
    """
    level, reseed = check_level(level), isinstance(extra_fits, str) and extra_fits == "seed"
    if isinstance(extra_fits, str) and not reseed:
        raise ValueError(f"extra_fits must be 1, an even number or 'seed', not {extra_fits!r}")
    extra_fits = 1 if reseed else check_count("extra_fits", extra_fits)
    if extra_fits > 1 and extra_fits % 2:
        raise ValueError("extra_fits must be 1 or even: the first fit of a pair chooses the second")
    split, largest = draw_folds(n, cv, seed, groups)
    fits, limit = _Fits(train_fn, split, seed), largest if limit is None else limit
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="the held-out losses are equal within every fold")
        if extra_fits == 1:
            losses, folds, boolean = fits.with_one_more(seed, again=reseed)
            bounds = (0.0, 1.0) if boolean and loss_bounds is None else loss_bounds
            bar = swap_bar(losses, folds, level=level, limit=limit, loss_bounds=bounds,
                           own_seeds=True)
        else:
            bar = echo_bar(fits.by_unit(), split.unit_fold[split.scored_units()], level=level,
                           rounds=extra_fits // 2, seed=seed, limit=limit, loss_bounds=loss_bounds)
    result = loss_result(
        bar, fits.losses, split, level=level, limit=limit,
        method="new_seed" if reseed else "new_fold" if extra_fits == 1 else "two_fits",
        extra_fits=bar.get("models", split.K + 1) - split.K,
        notes=_doubts(bar, fits, extra_fits, limit), metric=metric)
    if bar["branch"] == "undetermined" or result.noise_sd > NOISY:
        warnings.warn(result.notes[0], RuntimeWarning, stacklevel=2)
    return result


def _doubts(bar, fits, extra_fits, limit):
    """What the user should know, the most serious first."""
    if bar["branch"] == "undetermined":
        yield NO_SPREAD
    if extra_fits == 1 and np.isnan(bar["size_ratio"]):  # no model with other training rows
        if bar["branch"] == "studentized":
            yield bar["why"]
            if bar["ratio"] > 0.999 * (limit - 1) and "too few" not in bar["why"]:
                yield ("a new seed did not change the losses, so there was nothing to subtract; "
                       "does train_fn use the seed that it gets?")
        return
    if extra_fits == 1:
        if bar["branch"] == "studentized" and bar["ratio"] > 0.999 * (limit - 1):
            yield ("the models react so strongly to their training rows that a new fold cannot "
                   "shorten the longest interval; extra_fits=2 may")
        return
    noise = bar["noise_sd"]
    if noise > CLEAR:
        size = "mostly noise" if noise > NOISY else "noisy"
        yield (f"the reading of the covariance is {size} (noise_sd {noise:.2f}), which makes the "
               f"interval long; try extra_fits={2 * extra_fits}, and refit_noise(train_fn, n) to "
               "see whether two identical fits agree")
        if not fits.asked:
            yield ("train_fn used neither DropRows nor masked_sampler; if it shuffles, leaving "
                   "out rows gave every batch new rows, and that may be the noise")
        elif not fits.even:
            yield ("if the model uses dropout, batches of constant size give both fits the same "
                   "masks: weights=True, or blank= for a Trainer")
    if bar["branch"] == "studentized" and bar["ratio"] > limit - 1:
        yield ("the reading was above the largest possible value; the interval is "
               f"{limit**0.5:.2f} times the usual one")
    if bar["models"] < fits.split.K + extra_fits:
        yield "a pair of extra fits was skipped because it left out no row; the folds are small"


# ------------------------------------------------------------------------------------ self-check
@dataclass(frozen=True)
class RefitNoise:
    """How much two fits with the same rows, seed and batches differ."""

    change: float  #: largest change of a held-out loss
    relative: float  #: standard deviation of the changes over that of the losses
    noise_sd: float  #: what ``cross_val_ci`` would report if this were all that a refit showed

    def __str__(self) -> str:
        if self.change == 0:
            return "two identical fits gave identical losses"
        return (f"two identical fits: the losses changed by {self.change:.3g} at most, "
                f"{100 * self.relative:.2g}% of their spread; this alone gives noise_sd "
                f"{self.noise_sd:.2g} (good below {CLEAR})")


def refit_noise(
    train_fn: Callable, n: int, cv=5, extra_fits: int = 2, seed: int = 0, groups=None
) -> RefitNoise:
    """Train the first fold model twice, with nothing left out, and compare the held-out losses.

    Run it once before an expensive cross-validation, with the arguments of :func:`cross_val_ci`.
    It warns if training is so far from deterministic that the extra fits would read much noise.
    ``extra_fits=1`` of :func:`cross_val_ci` does not need identical fits.

    Examples
    --------
    >>> import numpy as np
    >>> from cvtrace.torch import refit_noise
    >>> x = np.arange(100.0) % 7
    >>> def train_fn(train_idx, seed):
    ...     mean = x[train_idx].mean()
    ...     return lambda idx: (x[idx] - mean) ** 2
    >>> print(refit_noise(train_fn, n=100))
    two identical fits gave identical losses
    """
    extra_fits = check_count("extra_fits", extra_fits, 2)
    split, _ = draw_folds(n, cv, seed, groups)
    fits, held_out = _Fits(train_fn, split, seed), split.row_fold == 0
    first, second = (fits.hold_out(held_out, fits.seeds[0]).astype(float) for _ in range(2))
    if split.unit is not None:  # groups are the observations
        _, unit = np.unique(split.unit[held_out], return_inverse=True)
        first, second = (np.bincount(unit, x) / np.bincount(unit) for x in (first, second))
    change = first - second
    if not change.any():
        return RefitNoise(0.0, 0.0, 0.0)
    spread = float(first.std(ddof=1))
    relative = float(change.std(ddof=1)) / spread if spread > 0 else float("inf")
    result = RefitNoise(float(abs(change).max()), relative,
                        _reading_noise(relative, split.K, split.b, extra_fits // 2))
    if result.noise_sd > CLEAR:
        warnings.warn(
            f"{result}. Ask for deterministic kernels, torch.use_deterministic_algorithms(True), "
            "build generators and models inside train_fn, or use more extra fits",
            RuntimeWarning, stacklevel=2)
    return result


def _reading_noise(relative, K, b, rounds, draws=20):
    """``noise_sd`` of ``echo_bar`` for losses that move by noise alone, ``relative`` in size."""
    if not np.isfinite(relative):
        return float("inf")
    rng, fold, found = np.random.default_rng(0), np.arange(K * b) % K, []
    for draw in range(draws):
        calls, losses = iter(range(K)), rng.standard_normal(K * b)

        def fit(weight, calls=calls, losses=losses):
            moved = 0.0 if next(calls, None) is not None else relative
            return losses + moved * rng.standard_normal(K * b)

        found.append(echo_bar(fit, fold, rounds=rounds, seed=draw)["noise_sd"])
    return float(np.sqrt(np.mean(np.square(found))))
