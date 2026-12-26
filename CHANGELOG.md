# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Before version 1.0 a minor version can rename
or remove a name or an option; every such change is listed here.

## 0.1.0

First public version. [README.md](README.md) shows the comparison of two learners, [docs/ONE_MODEL.md](docs/ONE_MODEL.md)
the functions for a single one.

### Added

- `cross_val_ci(model, X, y)`: score and confidence interval in place of `cross_val_score`, for estimators
  and pipelines of scikit-learn, models with the same methods, and plain training functions. No extra fit for
  ridge, least squares, kernel ridge, nearest neighbours, forests and bagging, two for other learners.
  `groups=` keeps groups together and treats them as the independent units. `params=` passes sample weights and other
  arguments to `fit`.
- `swap_bar`: an interval from repeated cross-validation without any other fit, for folds of one size or of several, and
  from a table of training rows for any other splits, such as `ShuffleSplit`. `cross_val_ci` uses it for
  `cv=RepeatedKFold(...)`, and with `extra_fits=1` for one more model that holds out a new fold. `planned_fold` names
  the rows of that fold, so that all fits can run at the same time. With as many rounds as folds or more, or many random
  splits, it measures the covariance between folds; otherwise it takes an upper bound. The upper bound is never too short
  on average for any number of rows, and the double-difference reading is never too short on average on balanced cells
  (within $O(1/n)$ on unequal random cells; see [MATHEMATICAL_GUARANTEES.md](docs/MATHEMATICAL_GUARANTEES.md)). The result
  says in `method` and `why` which one was used. `method="curve"` is a shorter bound without this guarantee.
- `onefit_bar(model_a, model_b, X, y)`: the difference of the scores of two learners, with an interval from one more fit
  of each learner. The new fold is drawn before any loss is known, evenly across the old ones, and nothing is cut off.
  The result is a dictionary that prints the difference, the interval and the verdict in one line; `decision` is `"A"`,
  `"B"` or `"undecided"`.
- `method="envelope"` in `swap_bar` and `onefit_bar`, for a new fold that takes equally many rows from every old one: the
  variance is `D (1 + swap_envelope(1 - G / D, K, b)) / n`, with the function `swap_envelope` in `cvtrace.swap`. The
  defaults are the same as before.
- `onefit_from_losses`: the same result from the losses of models that were trained elsewhere, with `better` (`"A"`, `"B"`
  or `None`) as a key as well.
- A table in the [reference](docs/API_REFERENCE.md#onefit_bar-two-learners-one-more-fit-of-each) of the numbers of rows for
  which `onefit_bar` gives an interval, and of what is proved for them.
- With `extra_fits=1`, `cross_val_ci` and `compare` draw the folds without a look at the classes. They warn about folds
  that were drawn class by class, and raise an error if a training set has no row of some class.
- Several seeds: `swap_bar`, `cross_val_ci` and `audit` average runs with the same folds before they read the rounds.
  One set of folds with several seeds is enough for an interval. `own_seeds=True` (`--own-seeds`) says that every fit
  had a seed of its own; then the variance over seeds is measured and subtracted from the bound. `extra_fits="seed"`
  trains one fold once more with a new seed for this.
- `more_rounds`: after repeated cross-validation, how much shorter the interval would be after more rounds, in a
  sentence.
- Warnings in the results and printouts: rows with a copy in another fold, a score that a handful of rows decide, a single
  row that dominates, labels or probabilities of the wrong class where a score needs a ranking.
- Scores of a whole fold in `scoring=`: AUC, average precision, F1, precision, recall, specificity, balanced
  accuracy, Matthews correlation and macro F1. `metric_bar` and `cvtrace.metrics` are the functions below.
- `compare(model_a, model_b, X, y)`: paired interval and p-value for the difference of two models on the
  same folds.
- `test_against_chance(model, X, y)`: is the score better than that of a model that ignores the inputs?
- `audit` and the command `cvtrace audit predictions.csv`: what can be said from a file of old
  predictions, and which rows to leave out in one or two more fits. `positive=` and `--positive` name the class that a
  column of probabilities belongs to.
- `cvtrace.torch` for training scripts: two extra fits for any loop or a Hugging Face `Trainer`, and
  `StreamingProbe`, which reads the covariance between folds while the networks train. See
  [DEEP_LEARNING.md](docs/DEEP_LEARNING.md).
- `selfcheck()` and `cvtrace selfcheck`: a simulation of 20 seconds that tests an installation.
- `cvtrace.size`: the size of the reaction to single training rows from one refit, and the limit it sets.
- Seven examples as scripts and notebooks, a script that puts an interval on archived runs of OpenML, figures for
  [docs/ONE_MODEL.md](docs/ONE_MODEL.md), and `reproduce/interface_coverage.py`, which measures the coverage of
  `cross_val_ci` for everyday learners.
  `reproduce/repeated_rounds.py` prints the recorded coverage of seven error bars for repeated cross-validation.
- `reproduce/five_intervals.py`: five intervals for one comparison of two learners, on the simulated data of Bayle, Janson
  and Mackey (2026). `reproduce/two_learners/`: how often seven intervals contain the true difference and name the better
  learner, from stored runs or from small ones made on the spot. `reproduce/paired_decisions.py`, `f4_onesided_direction.py`,
  `nested_cv_comparison.py` and `paper_figures.py`: the main tables and figures of the paper, from stored numbers. `reproduce/nested_ols_uniform_certificate.py`: a certified bound of the limiting
  miscoverage for one design, nested Gaussian least squares with five folds. `reproduce/xu2026_same_data_comparison.py`: OneFit beside plug-in intervals.
  `reproduce/lower_bound_certificate.py`: a lower bound on
  the expected length of an interval, checked in integer arithmetic.
- Five [tutorials](tutorials/README.md), each from a question to a verdict, with a known answer to check it against.
- A [user guide](docs/USER_GUIDE.md), [CONTRIBUTING.md](CONTRIBUTING.md), issue templates, type information
  for type checkers (`py.typed`) and tests on Python 3.10 to 3.14.

### Research layer

`cv_trace`, `echo_bar`, `CVProbe`, `StreamingProbe`, paired scores, nested feature tests, intervals after a grid search,
the scripts of the paper and the machine-checked proofs. The [research guide](docs/RESEARCH_GUIDE.md) describes them.
