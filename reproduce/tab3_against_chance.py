"""Supplementary table: is the score better than chance?  Labels independent of the features.

The usual one-sided 5% test rejects about twice as often as it should. Two corrections train no
extra model: one constant per score, and a factor computed for the learner at hand. The factor of a
learner that is linear in the labels needs the features and the folds only; these cells form the
main panel (``features``). The factor of logistic regression also uses the fitted curvature, hence
the training labels, and has a panel of its own (``fitted``). Scores are accuracy, AUC (computed in
each fold and averaged) and half the difference of the losses at the two labels, for squared and
logistic loss. Labels are balanced and every fold has as many cases of one class as of the other.

    python -m reproduce.tab3_against_chance --smoke
    python -m reproduce.tab3_against_chance --full --jobs 16 --download

A cell passes if its rejection rate is at most 5% plus two standard errors, clustered by draw of
the rows, because the labelings of one draw share their features.
"""

from __future__ import annotations

import sys
import time
import zlib
from dataclasses import dataclass, replace
from functools import lru_cache
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import Z, arguments, finish, replicate, show  # isort: skip

import numpy as np

SCORES = ("accuracy", "AUC", "loss")
CONSTANT = dict(zip(SCORES, np.sqrt([1 + 2 / np.pi, 1 + 3 / np.pi, 2]), strict=True))
ONE_SIDED = 1.6448536269514722
LABELINGS = 20  # labelings per draw of the rows
TABLES = ("spambase", "digits", "crop_mapping", "taiwan_credit", "newsgroups_embedding",
          "cifar100", "mnist")
PER_TRAINING_LABELS = ("logistic",)  # learners whose factor uses the training labels
SIZES = ((40, 5), (40, 10), (100, 2), (100, 5), (100, 10), (200, 5), (200, 10))
WITH_LOSS = ("ridge", "logistic")  # the others are not fitted by the loss that is evaluated


@dataclass(frozen=True)
class Setting:
    data: str  # a key of the registry, "digits", or "gaussian"
    n: int
    K: int
    learner: str
    columns: int = 0  # dimension of "gaussian"; number of leading principal components otherwise
    download: bool = False


# ---------------------------------------------------------------------------- data
@lru_cache(maxsize=4)
def _features(name, components, download):
    if name == "digits":
        from sklearn.datasets import load_digits

        X = load_digits().data
    else:
        from reproduce.datasets import load

        data = load(name, download=download)
        pick = np.random.default_rng(0).permutation(len(data))[:20_000]
        X = data.rows(np.sort(pick))
    if components:
        spread = X.std(axis=0)
        A = (X - X.mean(axis=0)) / np.where(spread > 0, spread, 1)
        X = A @ np.linalg.eigh(A.T @ A)[1][:, ::-1][:, :components]
    return X


def _rows(s: Setting, rng):
    if s.data == "gaussian":
        return rng.standard_normal((s.n, s.columns))
    X = _features(s.data, s.columns, s.download)
    return X[rng.choice(len(X), s.n, replace=False)]


def _labels(rng, n, K, count):
    """-1/+1 labels, one half of every fold in each class."""
    b = n // K
    one_fold = np.r_[np.ones(b // 2), -np.ones(b // 2)]
    return rng.permuted(np.tile(one_fold, (count, K, 1)), axis=2).reshape(count, n).T


# ---------------------------------------------------------------------------- learners
def _fold(X, k, b):
    """Rows of the test and training part, and both standardised with the training part."""
    test, train = np.arange(k * b, (k + 1) * b), np.r_[0 : k * b, (k + 1) * b : len(X)]
    spread = X[train].std(axis=0)
    spread = np.where(spread > 1e-12, spread, 1)
    A, B = ((X[i] - X[train].mean(axis=0)) / spread for i in (train, test))
    return test, train, A, B


def prediction_weights(X, K, learner) -> np.ndarray | None:
    """H such that the out-of-fold scores are H y; ``None`` if the learner is not defined.

    Features are standardised with the training rows. Folds are contiguous.  The training labels
    are balanced, so the intercept of ridge regression is zero.
    """
    n = len(X)
    b = n // K
    H = np.zeros((n, n))
    for k in range(K):
        test, train, A, B = _fold(X, k, b)
        L, d = A.shape
        if learner == "centroid":
            part = B @ A.T * (2 / L)
        elif learner == "ridge":
            if d <= L:
                part = np.linalg.solve(A.T @ A + np.eye(d), B.T).T @ A.T
            else:
                part = np.linalg.solve(A @ A.T + np.eye(L), A @ B.T).T
        else:
            if d >= L - 2:
                return None
            values, vectors = np.linalg.eigh(A.T @ A / L)
            keep = values > 1e-8
            half = vectors[:, keep] / np.sqrt(values[keep])
            part = (B @ half) @ (A @ half).T / L
        H[np.ix_(test, train)] = part
    return H


def _sigmoid(t):
    return 1 / (1 + np.exp(-np.clip(t, -500, 500)))


def _logistic(A, y, tol=1e-6):
    """Minimise ``sum log(1 + exp(-y f)) + |w|^2 / 2`` with a free intercept, for all columns of y.

    The last column of ``A`` is constant.  Newton steps with step halving.
    """
    count = y.shape[1]
    penalty = np.r_[np.ones(A.shape[1] - 1), 0.0]
    w = np.zeros((count, A.shape[1]))

    def value(w):
        return np.logaddexp(0, -y.T * (w @ A.T)).sum(axis=1) + (penalty * w**2).sum(axis=1) / 2

    now = value(w)
    for _ in range(80):
        p = _sigmoid(-y.T * (w @ A.T))
        gradient = -(y.T * p) @ A + penalty * w
        if np.abs(gradient).max() <= tol * len(A):
            return w.T
        system = np.einsum("mi,ij,ik->mjk", p * (1 - p), A, A, optimize=True)
        system += np.diag(penalty + 1e-12)
        step = np.linalg.solve(system, gradient[:, :, None])[:, :, 0]
        size = np.ones(count)
        for _ in range(30):
            trial = value(w - size[:, None] * step)
            worse = trial > now + 1e-12
            if not worse.any():
                break
            size[worse] /= 2
        w = w - size[:, None] * step
        now = value(w)
    raise RuntimeError("logistic regression did not converge")


def logistic_scores(X, y, K):
    """Out-of-fold scores of logistic regression (C = 1), and one ``H`` per labeling.

    Entry ``h_ij`` is half the change of score ``i`` between the two values of training label
    ``j``.  It is found without a refit: case ``j`` leaves the fitted curvature, and its own score
    under a new label solves one scalar equation.
    """
    n, count = y.shape
    b = n // K
    F, H = np.empty((n, count)), np.zeros((count, n, n))
    for k in range(K):
        test, train, A, B = _fold(X, k, b)
        left, d, right = np.linalg.svd(A, full_matrices=False)
        keep = d > 1e-10 * d[0]
        A = np.c_[left[:, keep] * d[keep], np.ones(len(A))]
        B = np.c_[B @ right[keep].T, np.ones(b)]
        w = _logistic(A, y[train])
        F[test] = B @ w
        score = A @ w
        p, target = _sigmoid(score), (y[train] + 1) / 2
        curvature = p * (1 - p)
        system = np.einsum("im,ij,ik->mjk", curvature, A, A, optimize=True)
        system += np.diag(np.r_[np.ones(A.shape[1] - 1), 1e-10])
        inverse = np.linalg.solve(system, np.broadcast_to(A.T, (count, *A.T.shape)))
        own = np.einsum("ij,mji->im", A, inverse)
        share = np.maximum(1 - curvature * own, 1e-9)
        length = own / share
        without = score - length * (target - p)
        ends = []
        for label in (0.0, 1.0):  # u = without + length * (label - sigmoid(u)), by bisection
            low, high = without - length, without + length
            for _ in range(45):
                middle = (low + high) / 2
                below = middle - without - length * (label - _sigmoid(middle)) < 0
                low, high = np.where(below, middle, low), np.where(below, high, middle)
            ends.append(label - _sigmoid((low + high) / 2))
        effect = (ends[1] - ends[0]) / share / 2
        H[:, test[:, None], train[None]] = (B @ inverse) * effect.T[:, None, :]
    return F, H


# ---------------------------------------------------------------------------- factors
def factors(H, K) -> dict[str, float]:
    """Factor for the standard error of each score, from the prediction weights alone.

    With V the covariance of the scores given the features, two scores of one fold agree in sign
    with a correlation from the arcsine law, and two folds share the product h_ij h_ji.
    """
    n = len(H)
    b, c = n // K, n // K / (n // K - 1)
    fold = np.arange(n) // b
    same = fold[:, None] == fold
    blocks = H.reshape(n, K, b)
    centred = (blocks - blocks.mean(axis=2, keepdims=True)).reshape(n, n)
    V = c * centred @ centred.T
    v = np.maximum(np.diag(V), 1e-300)
    scale = np.sqrt(np.outer(v, v))
    rho = np.clip(V / scale, -0.999999, 0.999999)
    inside = np.arcsin(rho[same & ~np.eye(n, dtype=bool)]).mean() * 2 / np.pi
    across = np.where(same, 0, c**2 * centred * centred.T / (scale * np.sqrt(1 - rho**2))).sum()
    accuracy = 1 - inside + 2 / np.pi * across / n
    columns = centred.reshape(K, b, n)
    double = (columns - columns.mean(axis=1, keepdims=True)).reshape(n, n)
    loss = c**2 * ((double**2).sum() + (double * double.T).sum()) / v.sum()
    found = dict(zip(SCORES, (accuracy, _auc_factor(centred, V, K), loss), strict=True))
    return {name: float(np.sqrt(max(value, 0.05))) for name, value in found.items()}


def _auc_factor(H, V, K):
    """Sum over pairs of cases in one fold and pairs in another, 60 MB at a time."""
    n = len(H)
    b, c = n // K, n // K / (n // K - 1)
    i, q = np.triu_indices(b, 1)
    folds = [slice(k * b, (k + 1) * b) for k in range(K)]
    scale = []
    for f in folds:
        block = V[f, f]
        width = np.diag(block)[i] + np.diag(block)[q] - 2 * block[i, q]
        usable = width > 1e-12 * np.diag(block).max()
        scale.append(np.where(usable, 1 / np.sqrt(np.where(usable, width, 1)), 0))
    total, step = 0.0, max(1, 2_000_000 // len(i))
    for k in range(K):
        for other in range(k):
            f, g = folds[k], folds[other]
            here = (H[f, g][:, i] - H[f, g][:, q]) * scale[other]
            back = (H[g, f][i] - H[g, f][q]).T
            mixed = (V[f, g][:, i] - V[f, g][:, q]) * scale[other]
            for a in range(0, len(i), step):
                r, s, w = i[a : a + step], q[a : a + step], scale[k][a : a + step]
                rho = np.clip((mixed[r] - mixed[s]) * w[:, None], -0.9999, 0.9999)
                product = (here[r] - here[s]) * (back[r] - back[s]) / np.sqrt(1 - rho**2)
                total += 2 * w @ product.sum(axis=1)
    return 1 + 6 / np.pi * b / (b + 1) * c**2 * total / b**2 / n


# ---------------------------------------------------------------------------- one draw of rows
def statistics(F, y, K) -> dict[str, np.ndarray]:
    """Usual test statistics, one per labeling, for out-of-fold scores ``F``."""
    from scipy.stats import rankdata

    n, count = F.shape
    b = n // K
    accuracy = ((F > 0) == (y > 0)).mean(axis=0)
    usual = np.maximum(accuracy * (1 - accuracy), 1e-12) / n
    ranks = rankdata(F.reshape(K, b, count), axis=1)
    positive, half = y.reshape(K, b, count) > 0, b // 2
    auc = ((ranks * positive).sum(axis=1) - half * (half + 1) / 2) / half**2
    noise = ((ranks - (b + 1) / 2) ** 2).sum(axis=1) / (b * (b - 1) * half**2)
    gain = y * F
    return {
        "accuracy": (accuracy - 0.5) / np.sqrt(usual),
        "AUC": (auc.mean(0) - 0.5) / np.sqrt(np.maximum(noise.sum(0), 1e-300) / K**2),
        "loss": gain.mean(axis=0) / np.sqrt(gain.var(axis=0, ddof=1) / n),
    }


def one(s: Setting, rng) -> np.ndarray:
    """(labeling, [statistics of the three scores, their three factors])"""
    X = _rows(s, rng)
    y = _labels(rng, s.n, s.K, LABELINGS)
    if s.learner == "logistic":
        F, tables = logistic_scores(X, y, s.K)
        found = [factors(H, s.K) for H in tables]
    else:
        H = prediction_weights(X, s.K, s.learner)
        F, found = H @ y, [factors(H, s.K)] * LABELINGS
    t = statistics(F, y, s.K)
    return np.column_stack([t[k] for k in SCORES] + [[f[k] for f in found] for k in SCORES])


def summarize(s: Setting, x: np.ndarray) -> list[dict]:
    rows = []
    for i, name in enumerate(SCORES):
        if name == "loss" and s.learner not in WITH_LOSS:
            continue
        t, factor = x[:, :, i], x[:, :, 3 + i]
        row = {"data": s.data + (f"-{s.columns}" if s.columns else ""), "n": s.n, "K": s.K,
               "learner": s.learner, "score": name, "tests": t.size,
               "panel": "fitted" if s.learner in PER_TRAINING_LABELS else "features"}
        for key, z in (("usual", t), ("constant", t / CONSTANT[name]), ("features", t / factor)):
            reject = z > ONE_SIDED
            row[f"level_{key}"] = reject.mean()
            row[f"mcse_{key}"] = reject.mean(axis=1).std(ddof=1) / np.sqrt(len(x))
            row[f"pass_{key}"] = int(row[f"level_{key}"] <= 0.05 + 2 * row[f"mcse_{key}"])
            row[f"coverage_{key}"] = (np.abs(z) <= Z).mean()
        row["factor"] = factor.mean()
        rows.append(row)
    return rows


def _lda_defined(s: Setting) -> bool:
    return prediction_weights(_rows(s, np.random.default_rng(0)), s.K, "lda") is not None


def settings(args) -> list[Setting]:
    if args.smoke:
        return [Setting(d, 100, K, m, c) for d, c in (("gaussian", 20), ("digits", 0))
                for K in (5, 10) for m in ("centroid", "ridge", "logistic")]
    projected = [("gaussian", 2), ("gaussian", 20)]
    projected += [(d, c) for d in ("spambase", "newsgroups_embedding") for c in (2, 5)]
    cells = [Setting(d, n, K, m) for d in TABLES for n, K in SIZES
             for m in ("centroid", "ridge", "lda")]
    cells += [Setting(d, 100, K, m, c) for d, c in projected for K in (5, 10)
              for m in ("centroid", "ridge", "lda")]
    cells += [Setting(d, 100, K, "logistic") for d in TABLES for K in (5, 10)]
    return cells + [Setting("spambase", 100, 5, "logistic", c) for c in (2, 5)]


def main(argv=None) -> int:
    def options(parser):
        parser.add_argument("--data", nargs="+", choices=("gaussian", *TABLES))
        parser.add_argument("--download", action="store_true", help="fetch missing data sets")

    args, start = arguments(__doc__, argv, options), time.time()
    count = args.replicates or (30 if args.smoke else 500)
    rows, failures = [], 0
    for s in settings(args):
        if args.data and s.data not in args.data:
            continue
        s = replace(s, download=args.download)
        name = f"{s.data}-{s.columns}-{s.n}-{s.K}"  # learners share rows and labels
        try:
            if s.learner == "lda" and not _lda_defined(s):
                continue
            x = replicate(one, s, args.seed + zlib.crc32(name.encode()), count, args.jobs)
        except (ImportError, OSError, RuntimeError) as error:
            failures += 1
            print(f"FAILED {name}: {type(error).__name__}: {error}", file=sys.stderr)
            continue
        rows += summarize(s, x)
    if args.smoke:
        show(rows, {"data": "<12s", "n": "4d", "K": "3d", "learner": "<9s", "score": "<9s",
                    "level_usual": "6.3f", "level_constant": "6.3f", "level_features": "6.3f",
                    "factor": "6.3f"})
    print("\nrejection rate of a nominal 5% test (mean / worst cell) and cells that pass")
    table = []
    for panel, name in ((p, name) for p in ("features", "fitted") for name in SCORES):
        part = [r for r in rows if (r["panel"], r["score"]) == (panel, name)]
        if not part:
            continue
        row = {"panel": panel, "score": name, "cells": len(part)}
        for key in ("usual", "constant", "features"):
            v = [100 * r[f"level_{key}"] for r in part]
            row[key] = f"{np.mean(v):.1f} / {max(v):.1f}"
            row[f"{key} pass"] = sum(r[f"pass_{key}"] for r in part)
        for key in ("usual", "features"):
            v = [100 * r[f"coverage_{key}"] for r in part]
            row[f"coverage {key}"] = f"{np.mean(v):.1f} / {min(v):.1f}"
        table.append(row)
    show(table, {"panel": "<8s", "score": "<9s", "cells": "5d", "usual": "<11s",
                 "constant": "<11s", "constant pass": "3d", "features": "<11s",
                 "features pass": "3d", "coverage usual": "<14s", "coverage features": "<17s"})
    if rows:
        finish(args.out / "tab3_against_chance.csv", rows, start)
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
