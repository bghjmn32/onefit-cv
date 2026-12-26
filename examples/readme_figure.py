"""Table and figure of docs/ONE_MODEL.md: how often does an error bar contain the true error?

Ridge regression with 100 features on fresh data sets of 200 rows, five folds. The true error of
every fold model is known in closed form, so each interval is right or wrong.

    python examples/readme_figure.py                      the table, about two minutes on 4 cores
    python examples/readme_figure.py --save docs/images   and the figure, for light and dark pages
"""

import argparse
from pathlib import Path

import numpy as np
from joblib import Parallel, delayed, parallel_config
from sklearn.linear_model import Ridge
from sklearn.model_selection import RepeatedKFold

from cvtrace import cross_val_ci
from cvtrace.baselines import nadeau_bengio_t, naive_fold_t

ROWS, FEATURES, FOLDS = 200, 100, 5
SHOWN = 60  # runs drawn in the figure
METHODS = {  # name: extra fits
    "standard error of the held-out rows (usual)": 0,
    "spread of the 5 fold scores, t interval": 0,
    "corrected t interval": 0,
    "cvtrace, learner with a formula": 0,
    "cvtrace, two more models": 2,
    "cvtrace, one more model, in any order": 1,
    "cvtrace, ten rounds instead of one": 0,
}


def one_run(seed):
    """Ends of the intervals minus the true error, for one simulated data set."""
    signal, rng = np.r_[np.full(5, 5**-0.5), np.zeros(FEATURES - 5)], np.random.default_rng(seed)
    X = rng.normal(size=(ROWS, FEATURES))
    y, model = X @ signal + rng.normal(size=ROWS), Ridge()

    def interval(**options):
        return cross_val_ci(model, X, y, scoring="mean_squared_error", random_state=seed, **options)

    def true_error(result):
        """Average over the fold models of the error on new data, in closed form."""
        fits = [Ridge().fit(X[train], y[train]) for train, _ in result.splits()]
        return np.mean([1 + np.sum((fit.coef_ - signal) ** 2) + fit.intercept_**2 for fit in fits])

    formula, two_more, one_more = (interval(cv=FOLDS, extra_fits=extra) for extra in ("auto", 2, 1))
    rounds = interval(cv=RepeatedKFold(n_splits=FOLDS, n_repeats=10, random_state=seed))
    table = formula.values[np.argsort(formula.folds, kind="stable")].reshape(FOLDS, -1)
    once = [formula.usual_interval, naive_fold_t(table).interval, nadeau_bengio_t(table).interval,
            formula.interval, two_more.interval, one_more.interval]
    return np.array([*(np.array(once) - true_error(formula)),
                     np.array(rounds.interval) - true_error(rounds)])


def draw(ends, covered, dark, path):
    """The usual interval and that of cvtrace for the first runs, misses in colour."""
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    page, ink, soft, right, wrong = (
        ("#0d1117", "#f0f6fc", "#9198a1", "#6e7681", "#eb6263") if dark else
        ("#ffffff", "#1f2328", "#59636e", "#8c959f", "#dc3c3d"))
    plt.rcParams.update({"font.family": "sans-serif", "font.size": 11, "svg.hashsalt": "cvtrace"})
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 3.5), sharey=True, facecolor=page)
    fig.subplots_adjust(left=0.075, right=0.985, top=0.76, bottom=0.09, wspace=0.06)
    for ax, i, name in ((axes[0], 0, "Usual error bar"), (axes[1], 3, "cvtrace")):
        low, high = ends[:SHOWN, i].T
        inside = (low <= 0) & (high >= 0)
        run = np.arange(SHOWN)
        for ok, colour, width in ((inside, right, 2.0), (~inside, wrong, 2.6)):
            ax.vlines(run[ok], low[ok], high[ok], color=colour, lw=width, capstyle="round")
        ax.plot(run[~inside], np.where(high < 0, high, low)[~inside], "o", ms=5, color=wrong,
                mec=page, mew=0.8)
        ax.axhline(0, color=soft, lw=1.5, dashes=(6, 4), zorder=0)
        ax.set_facecolor(page)
        ax.set_xlim(-1.5, SHOWN + 0.5)
        ax.set_xticks([])
        ax.tick_params(colors=soft, length=0, labelsize=10)
        for side in ax.spines.values():
            side.set_visible(False)
        ax.text(0, 1.20, name, transform=ax.transAxes, color=ink, fontsize=14, weight="bold")
        ax.text(0, 1.07, f"contains the true error in {covered[i]:.0%} of {len(ends):,} runs",
                transform=ax.transAxes, color=soft, fontsize=11)
    axes[0].set_ylabel("interval minus true error", color=soft, fontsize=10)
    fig.text(0.075, 0.02, f"{SHOWN} runs of 5-fold cross-validation, one line each: the 95% "
             "interval, relative to the true error (dashed). Red with a dot: a miss.",
             color=soft, fontsize=9.5)
    fig.savefig(path, facecolor=page, metadata={"Date": None})
    plt.close(fig)
    lines = path.read_text(encoding="utf-8").splitlines()  # matplotlib leaves blanks at their ends
    path.write_text("\n".join(line.rstrip() for line in lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--runs", type=int, default=2000, help="number of simulated data sets")
    parser.add_argument("--jobs", type=int, default=-1, help="processes (default: one per core)")
    parser.add_argument("--save", type=Path, help="folder for the two pictures (needs matplotlib)")
    options = parser.parse_args()
    with parallel_config(backend="loky", inner_max_num_threads=1):
        ends = np.array(Parallel(options.jobs)(delayed(one_run)(r) for r in range(options.runs)))
    covered = np.mean((ends[..., 0] <= 0) & (ends[..., 1] >= 0), axis=0)
    length = np.median(ends[..., 1] - ends[..., 0], axis=0)
    print(f"{options.runs} data sets, {ROWS} rows, {FEATURES} features, ridge regression, "
          f"{FOLDS} folds, nominal level 95%")
    print(f"{'error bar':45s} {'contains truth':>14s} {'extra fits':>11s} {'length':>7s}")
    for i, (name, extra) in enumerate(METHODS.items()):
        print(f"{name:45s} {covered[i]:14.1%} {extra:11d} {length[i] / length[0]:7.2f}")
    if options.save:
        options.save.mkdir(parents=True, exist_ok=True)
        for dark in (False, True):
            draw(ends, covered, dark, options.save / f"coverage-{'dark' if dark else 'light'}.svg")


if __name__ == "__main__":
    main()
