"""Small runs of the same kinds as the stored ones, made on the spot and written as an archive.

The simulated settings are those of the archive with fewer data sets.  In place of the public tables
there are two small ones that come with scikit-learn: samples of 200 rows, and the other rows for
the target.  The learners are least squares and small trees.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from functools import partial
from math import sqrt
from pathlib import Path

import numpy as np
from scipy.stats import norm

from cvtrace import onefit_from_losses, planned_fold, swap_bar
from cvtrace.onefit import ONEFIT_CRITICAL
from reproduce import five_intervals as study
from reproduce._common import replicate
from reproduce.two_learners.archive import Setting, save
from reproduce.two_learners.benchmark import FOLDS

SPLITS = 5  # of nested cross-validation
SAMPLE = 200  # rows of a sample from a table
SYNTHETIC = [("soft threshold", "near tie"), ("lasso", "near tie"), ("ridge", "near tie"),
             ("soft threshold", "separated"), ("lasso", "separated")]
RUN = ("estimate", "target", "target_error", "within", "reading")


# -------------------------------------------------------------------------- the simulated settings
def learner_of(name: str, detail: str) -> Callable:
    """Both versions of a learner.  They have the penalties ``sqrt(n)`` and ``sqrt(n) + 1`` for the
    ``n`` rows of a fit, or ``sqrt(n)`` and ``31 sqrt(n)`` if they are separated."""
    learner = study.LEARNERS[name]
    if detail == "near tie":
        return learner

    def separated(gram, moment, rows, penalty):
        return learner(gram, moment, rows,
                       np.where(penalty > sqrt(rows), 31 * sqrt(rows), penalty))
    return separated


def one_more_fit(setting, rng) -> list[float]:
    learner, (X, y) = learner_of(*setting), study.draw(rng)
    X_fold, y_fold, gram, moment = study.by_fold(X, y, np.arange(study.ROWS))
    loss, target = study.cross_validate(learner, X_fold, y_fold, gram, moment)
    fold = np.repeat(np.arange(study.FOLDS), study.SIZE)
    new = planned_fold(fold, seed=int(rng.integers(2**32)))
    beta = study.two_models(learner, gram.sum(axis=0) - X[new].T @ X[new],
                            moment.sum(axis=0) - X[new].T @ y[new], study.ROWS - study.SIZE)
    bar = onefit_from_losses(*loss.reshape(2, -1), fold, *(y[new] - beta @ X[new].T) ** 2, new)
    return [bar["estimate"], target, 0.0, bar["within"], bar["reading"]]


def many_fits(setting, rng) -> list[float]:
    """Ten rounds of ten folds, and nested cross-validation; its bias from the outer folds."""
    learner, (X, y) = learner_of(*setting), study.draw(rng)
    orders = np.vstack([np.arange(study.ROWS), study.shuffles(rng, 9)])
    loss, target = study.cross_validate(learner, *study.by_fold(X, y, orders))
    d = loss[0] - loss[1]  # round, fold, row
    means = d.mean(axis=2)
    within = [loss[i, 0].var(axis=1, ddof=1).mean() for i in (0, 1)]
    return [d[0].mean(), target[0], d[0].var(axis=1, ddof=1).mean(), *within,
            means.mean(), means.var(ddof=1),
            *study.nested_moments(learner, X, y, orders[:SPLITS])[:4]]


# -------------------------------------------------------------------------------------- the tables
def least_squares(X, y):
    centre, mean = X.mean(axis=0), y.mean()
    A = X - centre
    beta = np.linalg.solve(A.T @ A + np.eye(X.shape[1]), A.T @ (y - mean))
    return lambda new: mean + (new - centre) @ beta


def tree(X, y):
    from sklearn.tree import DecisionTreeRegressor

    return DecisionTreeRegressor(max_depth=3, min_samples_leaf=5, random_state=0).fit(X, y).predict


LEARNERS = {"least squares": least_squares, "small tree": tree}


def squared(y, prediction):
    return (y - prediction) ** 2


def zero_one(y, prediction):
    return ((prediction > 0.5) != (y > 0.5)).astype(float)


def table(name: str):
    from sklearn import datasets

    X, y = getattr(datasets, f"load_{name}")(return_X_y=True)
    return (X - X.mean(axis=0)) / X.std(axis=0), y.astype(float)


@dataclass
class Fits:
    """Losses of some learners on one sample, the learners along the first axis."""

    fold: np.ndarray  # of every row of the sample
    new: np.ndarray  # the rows of the new fold
    losses: np.ndarray  # of every row, under the model that was trained without its fold
    again: np.ndarray  # of the rows of the new fold, under the model that was trained without them
    risks: np.ndarray  # of every row outside the sample, averaged over the fold models


def cross_validate(tables, y, fits, loss, K: int, sample, rng) -> Fits:
    """``fits[i]`` on the features ``tables[i]``, for the sample and its complement."""
    inside, outside = sample
    fold, y_in, y_out = np.arange(len(inside)) % K, y[inside], y[outside]
    new = planned_fold(fold, seed=int(rng.integers(2**32)))
    runs = Fits(fold, new, np.zeros((len(fits), len(fold))), np.zeros((len(fits), len(new))),
                np.zeros((len(fits), len(outside))))
    for i, (X, fit) in enumerate(zip(tables, fits, strict=True)):
        X_in, X_out = X[inside], X[outside]
        for k in range(K):
            test = fold == k
            model = fit(X_in[~test], y_in[~test])
            runs.losses[i, test] = loss(y_in[test], model(X_in[test]))
            runs.risks[i] += loss(y_out, model(X_out)) / K
        model = fit(np.delete(X_in, new, axis=0), np.delete(y_in, new))
        runs.again[i] = loss(y_in[new], model(X_in[new]))
    return runs


def draw_sample(y, rng):
    order = rng.permutation(len(y))
    return order[:SAMPLE], order[SAMPLE:]


def difference(setting, rng, tables, y, fits, loss, K) -> list[float]:
    runs = cross_validate(tables, y, fits, loss, K, draw_sample(y, rng), rng)
    bar = onefit_from_losses(*runs.losses, runs.fold, *runs.again, runs.new)
    d = runs.risks[0] - runs.risks[1]
    return [bar["estimate"], d.mean(), d.std(ddof=1) / sqrt(len(d)), bar["within"], bar["reading"]]


def two_kinds(count: int, seed: int, jobs: int) -> Iterator[Setting]:
    """Least squares against a small tree, by two scores."""
    X, y = table("breast_cancer")
    for score, loss in ("Brier score", squared), ("0-1 error", zero_one):
        run = partial(difference, tables=(X, X), y=y, fits=tuple(LEARNERS.values()), loss=loss,
                      K=10)
        yield ({"part": "two kinds", "data": "Breast cancer", "learner": " - ".join(LEARNERS),
                "detail": score, "folds": 10, "rows": SAMPLE},
               dict(zip(RUN, replicate(run, None, seed, count, jobs).T, strict=True)))


def added_features(count: int, seed: int, jobs: int) -> Iterator[Setting]:
    """Each learner without and with five more features, almost all noise or as they are."""
    X, y = table("breast_cancer")
    base, extra = X[:, 10:20], X[:, :5]
    noise = np.random.default_rng(seed).normal(size=extra.shape)
    for name, fit in LEARNERS.items():
        for K in (10, 5):
            for t in (0.99, 0.0):  # share of the noise in the variance of the added features
                more = np.hstack([base, sqrt(1 - t) * extra + sqrt(t) * noise])
                run = partial(difference, tables=(base, more), y=y, fits=(fit, fit), loss=squared,
                              K=K)
                yield ({"part": "added features", "data": "Breast cancer", "learner": name,
                        "detail": f"noise {t:g}", "folds": K, "rows": SAMPLE},
                       dict(zip(RUN, replicate(run, None, seed, count, jobs).T, strict=True)))


# ----------------------------------------------------------------------------------- the benchmark
def both(setting, rng, X, y, loss, bounds) -> np.ndarray:
    """Two learners on one sample, with five and with ten folds.

    For every number of folds eight numbers for each learner and for their difference: estimate,
    risk of the model trained on the whole sample, mean risk of the fold models, centre and half
    length of the interval, whether it is the one for small samples, ``D`` and ``K G``.
    """
    fits, sample = tuple(LEARNERS.values()), draw_sample(y, rng)
    inside, outside = sample
    refit = [loss(y[outside], fit(X[inside], y[inside])(X[outside])).mean() for fit in fits]
    numbers = []
    for K in FOLDS:
        runs = cross_validate((X, X), y, fits, loss, K, sample, rng)
        held = np.where(np.isin(np.arange(SAMPLE), runs.new), 0, -1)
        for i in range(3):  # the third time the difference
            losses, again, risks, whole = (
                part[i] if i < 2 else part[0] - part[1]
                for part in (runs.losses, runs.again, runs.risks, refit))
            row = np.zeros(SAMPLE)
            row[runs.new] = again
            limits = None if bounds is None else bounds if i < 2 else (-1.0, 1.0)
            bar = swap_bar(np.stack([losses, row]), np.stack([runs.fold, held]), method="bound",
                           loss_bounds=limits, level=2 * norm.cdf(ONEFIT_CRITICAL) - 1)
            within = np.mean([losses[runs.fold == k].var(ddof=1) for k in range(K)])
            small = bar["branch"] != "studentized"
            numbers.append([losses.mean(), whole, risks.mean(), (bar["low"] + bar["high"]) / 2,
                            (bar["high"] - bar["low"]) / 2, small, within,
                            0.0 if small else bar["ratio"] * within])
    return np.ravel(numbers)


def benchmark(count: int, seed: int, jobs: int) -> tuple[list[Setting], list[Setting]]:
    single, pairs = [], []
    for name, kind, loss, bounds in (("breast_cancer", "classes", zero_one, (0.0, 1.0)),
                                     ("diabetes", "numbers", squared, None)):
        X, y = table(name)
        run = partial(both, X=X, y=y, loss=loss, bounds=bounds)
        runs = replicate(run, None, seed, count, jobs).reshape(count, len(FOLDS), 3, 8)
        setting = {"data": name, "detail": kind, "folds": 0, "rows": SAMPLE}
        for i, learner in enumerate((*LEARNERS, " - ".join(LEARNERS))):
            estimate, whole, risk, centre, half, small, within, reading = np.moveaxis(
                runs[:, :, i], 2, 0)
            stored = {"estimate": estimate, "within": within, "reading": reading, "centre": centre,
                      "half": half, "small_sample": small}
            if i < 2:
                single.append(({"part": "single", "learner": learner, **setting},
                               {**stored, "target": whole[:, 0], "fold_target": risk}))
            else:
                pairs.append(({"part": "pairs", "learner": learner, **setting},
                              {**stored, "target": risk}))
    return single, pairs


def write(directory: Path, count: int, seed: int, jobs: int = 1) -> None:
    """An archive in ``directory``: ``count`` runs of every simulated setting, fewer of others."""
    directory.mkdir(parents=True, exist_ok=True)

    def synthetic(run, names, count):
        for name, detail in SYNTHETIC:
            yield ({"part": "synthetic", "data": "simulated", "learner": name, "detail": detail,
                    "folds": study.FOLDS, "rows": study.ROWS},
                   dict(zip(names, replicate(run, (name, detail), seed, count, jobs).T,
                            strict=True)))

    few = max(2, count // 10)
    save(directory / "fresh_draws.npz",
         [*synthetic(one_more_fit, RUN, count), *two_kinds(few, seed, jobs),
          *added_features(few, seed, jobs)])
    names = ("estimate", "target", "within", "within_a", "within_b", "round_mean",
             "round_variance", *(f"nested_{SPLITS}_{x}" for x in ("mean", "spread", "mse", "cv")))
    save(directory / "earlier_draws.npz", synthetic(many_fits, names, few))
    single, pairs = benchmark(few, seed, jobs)
    save(directory / "benchmark_single.npz", single)
    save(directory / "benchmark_pairs.npz", pairs)
