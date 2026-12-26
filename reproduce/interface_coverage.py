"""How often the intervals of ``cross_val_ci`` contain the truth, for learners of everyday use.

Every data set is simulated. The truth is the average score of the K fold models on 10,000 new rows.
``usual`` is the interval without the covariance between folds. ``length`` is the median length of
the interval relative to the usual one. ``noise`` is the median standard error of the reading of
C / D, where one is known. ``longest`` is the share of the runs in which the interval is the longest
one that can be needed, so that the extra fits did not shorten it.

    python -m reproduce.interface_coverage --smoke
    python -m reproduce.interface_coverage --full --jobs 8           coverage, 1,000 runs per row
    python -m reproduce.interface_coverage --full --jobs 8 --length  what two extra fits buy
    python -m reproduce.interface_coverage --full --jobs 8 --length --extra-fits 1

``--length`` prints only the median length after two extra fits, for data sets of three sizes, and
with ``--extra-fits 1`` that after one more model, which holds out a new fold. The tables are in
``docs/USER_GUIDE.md``.
"""

from __future__ import annotations

import sys
import time
import warnings
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from reproduce._common import arguments, replicate, show  # isort: skip

import numpy as np
from sklearn.base import clone
from sklearn.ensemble import HistGradientBoostingClassifier, RandomForestClassifier
from sklearn.linear_model import LogisticRegression, Ridge, RidgeClassifier
from sklearn.metrics import get_scorer
from sklearn.model_selection import RepeatedKFold, RepeatedStratifiedKFold
from sklearn.neighbors import KNeighborsClassifier
from sklearn.neural_network import MLPClassifier
from sklearn.svm import SVC
from sklearn.tree import DecisionTreeRegressor

from cvtrace import cross_val_ci

NEW_ROWS = 10_000
FOLDS = 5
NETWORK = MLPClassifier((16,), solver="lbfgs", alpha=1.0, max_iter=100, random_state=0)
BOOSTED = HistGradientBoostingClassifier(max_iter=30)
CELLS = [  # learner, score, rows, features, options of cross_val_ci
    ("ridge", Ridge(), "r2", 200, 100, {}),
    ("ridge classifier", RidgeClassifier(), "accuracy", 200, 100, {}),
    ("5 nearest neighbours", KNeighborsClassifier(), "accuracy", 200, 10, {}),
    ("random forest", RandomForestClassifier(60, random_state=0), "accuracy", 200, 10, {}),
    ("logistic regression", LogisticRegression(), "accuracy", 200, 50, {}),
    ("logistic regression", LogisticRegression(), "log_loss", 200, 50, {}),
    ("logistic regression", LogisticRegression(), "roc_auc", 200, 50, {}),
    ("logistic regression", LogisticRegression(), "f1", 200, 50, {}),
    ("logistic regression", LogisticRegression(), "accuracy", 1000, 200, {}),
    ("support vector machine", SVC(), "accuracy", 1000, 20, {}),
    ("network", NETWORK, "log_loss", 200, 10, {}),
    ("boosted trees", BOOSTED, "accuracy", 300, 10, {}),
    ("boosted trees", BOOSTED, "roc_auc", 300, 10, {}),
    ("decision tree", DecisionTreeRegressor(max_depth=4), "r2", 300, 10, {}),
    ("logistic, 4 rows per group", LogisticRegression(), "accuracy", 400, 20, {"groups": 4}),
    ("ridge, extra_fits=2", Ridge(), "r2", 200, 100, {"extra_fits": 2}),
    ("ridge, extra_fits=4", Ridge(), "r2", 200, 100, {"extra_fits": 4}),
    ("ridge, extra_fits=1", Ridge(), "r2", 200, 100, {"extra_fits": 1}),
    ("logistic, extra_fits=0", LogisticRegression(), "accuracy", 200, 50, {"extra_fits": 0}),
    ("logistic, extra_fits=1", LogisticRegression(), "accuracy", 200, 50, {"extra_fits": 1}),
    ("logistic, extra_fits=1", LogisticRegression(), "log_loss", 200, 50, {"extra_fits": 1}),
    ("logistic, extra_fits=1", LogisticRegression(), "accuracy", 1000, 200, {"extra_fits": 1}),
    ("network, extra_fits=1", NETWORK, "log_loss", 200, 10, {"extra_fits": 1}),
    ("boosted trees, extra_fits=1", BOOSTED, "accuracy", 300, 10, {"extra_fits": 1}),
    ("ridge, 10 rounds", Ridge(), "r2", 200, 100, {"rounds": 10}),
    ("logistic, 10 rounds", LogisticRegression(), "accuracy", 200, 50, {"rounds": 10}),
    ("logistic, 10 rounds", LogisticRegression(), "log_loss", 200, 50, {"rounds": 10}),
]
SIZES = (200, 1000, 5000)
LENGTHS = [  # learner, score, features
    ("logistic regression", LogisticRegression(), "accuracy", 50),
    ("logistic regression", LogisticRegression(), "log_loss", 50),
    ("logistic regression", LogisticRegression(), "roc_auc", 50),
    ("support vector machine", SVC(), "accuracy", 20),
    ("network", NETWORK, "log_loss", 10),
    ("boosted trees", BOOSTED, "accuracy", 10),
    ("boosted trees", BOOSTED, "log_loss", 10),
    ("boosted trees", BOOSTED, "roc_auc", 10),
]


def draw(rng, n, features, regression, per_group):
    """Rows, targets and groups. Five features carry the signal."""
    groups = np.arange(n) // per_group
    shared = rng.normal(size=(groups[-1] + 1, features))[groups]
    X = np.sqrt(0.6) * shared + np.sqrt(0.4) * rng.normal(size=(n, features)) if (
        per_group > 1) else shared
    signal = X[:, :5].sum(axis=1)
    if regression:
        return X, signal / np.sqrt(5) + rng.normal(size=n), None
    noise = rng.logistic(size=groups[-1] + 1)[groups]
    return X, (0.8 * signal + noise > 0).astype(int), groups if per_group > 1 else None


def one_run(cell, rng):
    """Covered by the usual interval, covered by ours, length, noise, longest, extra fits."""
    _, learner, score, n, features, options = CELLS[cell]
    options = dict(options)
    per_group, seed = options.pop("groups", 1), int(rng.integers(2**31))
    cv, rounds = FOLDS, options.pop("rounds", 1)
    if rounds > 1:
        splitter = RepeatedKFold if score == "r2" else RepeatedStratifiedKFold
        cv = splitter(n_splits=FOLDS, n_repeats=rounds, random_state=seed)
    X, y, groups = draw(rng, n, features, score == "r2", per_group)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        result = cross_val_ci(learner, X, y, cv=cv, scoring=score, groups=groups,
                              random_state=seed, **options)
        X_new, y_new, _ = draw(rng, NEW_ROWS, features, score == "r2", 1)
        truth, scorer = [], get_scorer("neg_log_loss" if score == "log_loss" else score)
        for train, _ in result.splits():
            fitted = clone(learner)
            if fitted.get_params().get("random_state", 0) is None:
                fitted.set_params(random_state=seed)
            truth.append(scorer(fitted.fit(X[train], y[train]), X_new, y_new))
    truth = np.mean(truth) * (-1 if score == "log_loss" else 1)
    return [result.usual_low <= truth <= result.usual_high, result.low <= truth <= result.high,
            result.widening, result.noise_sd, result.longest, result.extra_fits]


def one_length(setting, rng):
    """Length after the extra fits, relative to the usual interval."""
    cell, n, extra = setting
    _, learner, score, features = LENGTHS[cell]
    X, y, _ = draw(rng, n, features, False, 1)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return [cross_val_ci(learner, X, y, cv=FOLDS, scoring=score, extra_fits=extra,
                             random_state=int(rng.integers(2**31))).widening]


def lengths(args):
    count, rows, extra = args.replicates or (4 if args.smoke else 100), [], args.extra_fits
    for cell in args.rows or range(2 if args.smoke else len(LENGTHS)):
        if extra == 1 and LENGTHS[cell][2] == "roc_auc":
            continue  # a score of a whole fold
        row = {"learner": LENGTHS[cell][0], "score": LENGTHS[cell][2]}
        for n in SIZES[:2] if args.smoke else SIZES:
            row[f"n={n}"] = np.median(
                replicate(one_length, (cell, n, extra), args.seed, count, args.jobs))
        rows.append(row)
    print(f"median length relative to the usual interval, {count} data sets per entry, "
          f"{FOLDS} folds, extra_fits={extra}")
    show(rows, {"learner": "<26s", "score": "<8s", **{f"n={n}": "7.2f" for n in SIZES}})
    return rows


def options(parser):
    parser.add_argument("--length", action="store_true",
                        help="only the length after two extra fits, by size of the data")
    parser.add_argument("--extra-fits", type=int, default=2, help="with --length: 1, 2 or 4")
    parser.add_argument("--rows", type=int, nargs="+", help="lines of the table, counted from 0")


def main(argv=None):
    args = arguments(__doc__, argv, options)
    if args.length:
        return lengths(args)
    count, rows = args.replicates or (10 if args.smoke else 1000), []
    for cell in args.rows or range(7 if args.smoke else len(CELLS)):
        (name, _, score, n, features, _), start = CELLS[cell], time.time()
        runs = replicate(one_run, cell, args.seed, count, args.jobs)
        rows.append({
            "learner": name, "score": score, "rows": n, "features": features,
            "usual": runs[:, 0].mean(), "cvtrace": runs[:, 1].mean(),
            "extra": int(np.median(runs[:, 5])), "length": np.median(runs[:, 2]),
            "noise": np.median(runs[:, 3]), "longest": runs[:, 4].mean(),
        })
        print(f"{name}, {score}: {time.time() - start:.0f} s", file=sys.stderr, flush=True)
    print(f"{count} data sets per row, {FOLDS} folds, nominal level 95%")
    show(rows, {"learner": "<26s", "score": "<8s", "rows": "5d", "features": "9d",
                "usual": "7.1%", "cvtrace": "7.1%", "extra": "5d", "length": "6.2f",
                "noise": "6.2f", "longest": "7.0%"})
    return rows


if __name__ == "__main__":
    main()
