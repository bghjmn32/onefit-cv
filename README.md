# cvtrace

**You compared two learners by K-fold cross-validation and one of them is ahead. `cvtrace` trains each of them once more
and gives you an interval for the difference, so that you can see whether the lead is larger than the noise.**

The usual error bar of a cross-validated score treats the folds as independent. They are not: a row that is tested in
one fold is a training row of all the other models. The losses of a finished run do not show how much this matters,
because every row was scored by one model only. One more fit of each learner, without a new fold that takes its rows from
all the old ones, shows it: the rows of the new fold are then scored by two models that were trained on different rows.

This repository belongs to the paper **One More Fit Can Eliminate Variance Overestimation in Cross-Validated Model
Comparison**. The interval with one more fit of each learner is called OneFit there, and `onefit_bar` here.

This release contains the code and results for reproducing the experiments in the paper. We plan to release an expanded software package with additional tools and tutorials.

## Install

```bash
pip install .
```

in a source checkout, that is, in the directory of this file. Python 3.10 or later with numpy, scipy and scikit-learn. Nothing else is needed.

## Quickstart: ten folds, and one more fit of each learner

Is logistic regression more accurate than a decision tree, and than a random forest?

```python
from sklearn.datasets import load_breast_cancer
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from sklearn.tree import DecisionTreeClassifier
from cvtrace import onefit_bar

X, y = load_breast_cancer(return_X_y=True)
X, y = X[:500], y[:500]  # a multiple of 10**2: the new fold takes 5 rows from every old one
a = make_pipeline(StandardScaler(), LogisticRegression())
for b in (DecisionTreeClassifier(), RandomForestClassifier()):
    bar = onefit_bar(a, b, X, y, cv=10)  # 10 fits of each learner, and one more
    print(bar)
```

```text
+0.058, 95% interval [+0.020, +0.096]: A is ahead
+0.010, 95% interval [-0.009, +0.029]: undecided
```

"Undecided" means that the interval contains zero. It does not mean that the two learners are equally good.

`bar.decision` has the verdict for your program: `"A"`, `"B"` or `"undecided"`. The numbers are the entries of a
dictionary, and attributes as well: `bar["low"]` is `bar.low`. The interval is
`estimate ± critical * sqrt((within + reading) / N)` for `N` scored rows.

| Key | Content |
|---|---|
| `estimate` | mean score of the first learner minus that of the second. The score is the accuracy for classes and the negative squared error for numbers, or what `scoring=` names; higher is better |
| `low`, `high`, `half` | the ends of the interval, and half its length |
| `within` | `D`: the sample variance, within a fold, of the difference of the two losses of a row, averaged over the folds. The usual error bar stops here |
| `reading` | `K G`, what the one more fit adds: `G` is half the sample variance of the change of this difference on the rows that an old and the new fold share, averaged over the old folds. Neither of the two models was trained on these rows |
| `critical` | the critical value, 2.05 unless you pass another one |
| `extra_fits` | 2, one for each learner |
| `balanced` | whether the new fold shares equally many rows with every old one and no row was left out |

[`examples/one_more_fit.py`](examples/one_more_fit.py) computes the same numbers step by step. If your own code trains
the models, [`planned_fold`](docs/API_REFERENCE.md#onefit_bar-two-learners-one-more-fit-of-each) names the rows of the new
fold, and
[`onefit_from_losses`](docs/API_REFERENCE.md#onefit_from_losses-the-same-interval-from-losses-and-which-learner-it-favours)
builds the interval from the losses and returns the same kind of result.

## When it applies

- **Learners.** Two estimators or pipelines of scikit-learn, models of LightGBM or XGBoost, or functions `fit(X, y)` that
  return a fitted model or its `predict`. All fits of a learner follow the same rule and have one seed; the call sees to
  that if `random_state` is left open.
- **Scores.** A mean of one value per row, such as accuracy, squared or absolute error and log loss. AUC, F1 and R squared
  are not, and the call says so.
- **Rows.** Independent draws from one population. The folds need four rows or more, otherwise the call stops before it
  trains anything. The number of rows should be a multiple of `K**2`, twice that or more. For other numbers there is an
  interval too, with `balanced` false; the statement about the variance below holds for it, the one about many rows is
  proved for `balanced` only.
- **The question.** The interval is about the `K` pairs of models that were trained, on new rows of the same population. It
  is not about the pair that is trained on all rows, about other training sets, or about other data sets.

`help(onefit_bar)` states what is proved, and under which conditions; read them before you rely on the interval. In short,
`within` plus `reading` is on average not below `N` times the variance of the error of `estimate`, for every number of rows
and every learner that meets the conditions [below](#results-of-the-paper). This is a statement about the variance. How
often the interval contains the truth is a second question. The proofs answer it for stable learners that differ, in the
limit of many rows. For learners that are nearly tied the critical value 2.05 is certified in one case and otherwise a
conjecture with numerical support. For the number of rows that you have, only simulations and tests on data can tell.

## When it does not

- **A few rare rows carry most of the spread of the losses**, as can happen with a squared error and very large features
  or targets. A sample that misses these rows gives an interval that is too short, and nothing in the sample shows it.
- **The learner itself picks the best of candidates that are nearly tied**, such as a grid search on the training rows, or
  is a Lasso with a very weak penalty and coefficients that are all zero. The interval can then be too short.
- **Rows come in groups or follow each other in time.** `onefit_bar` has no `groups=`. For groups use
  `compare(model_a, model_b, X, y, groups=...)`, for time series see `block_units` in the
  [research guide](docs/RESEARCH_GUIDE.md#before-you-rely-on-an-interval).
- **You tried many pairs and look at the best one.** The interval is for one pair that was named beforehand.

Expect the interval to be longer than it would have to be if a learner changes a lot with single training rows, as
boosted trees do, and if the score is the accuracy: the reading is an upper bound, and it is far from the truth there. A
real lead is then more often left undecided.

If you have a separate test set, you do not need this package. Its rows are independent, and the plain standard error is
right.

## Other questions

| You have | Use | Models to train in addition |
|---|---|---|
| two learners, and no time for one more fit | `compare(model_a, model_b, X, y)` | none if both are ridge, least squares, nearest neighbours or forests, otherwise two of each |
| **one** learner, and want an interval for its score | `cross_val_ci(model, X, y)` in place of `cross_val_score` | none for these four kinds, otherwise two |
| repeated cross-validation | `swap_bar(errors, folds)` with the table of all losses | none |
| only a file of old predictions | `cvtrace audit predictions.csv` | none |
| a classifier that may not have learned anything | `test_against_chance(model, X, y)` | none |
| a network trained by gradient steps | [`cvtrace.torch`](docs/DEEP_LEARNING.md) | none, or one or two |

[One model](docs/ONE_MODEL.md) introduces these functions and shows how they were tested, the
[user guide](docs/USER_GUIDE.md) has all options, and the [research guide](docs/RESEARCH_GUIDE.md) the layer below them.
[API_REFERENCE.md](docs/API_REFERENCE.md) lists every function with its arguments. The
[examples](examples/README.md) run in seconds, as scripts and as notebooks, and the [tutorials](tutorials/README.md) go
from a question to a verdict.

## Results of the paper

**A statement about the variance.** Take ten folds of 200 rows, and learners that treat their training rows alike. Consider
any nonnegative estimate of the variance that uses the table of losses only and that is on average not below the truth for
any of these learners. The worst case of its expected value over the variance, taken over the subclass of additive shifts of
the paired losses, is at least `1 + mu_bound(10, 200)`, approximately 4.52 (4.516494). This is a bound for the worst case of the
subclass; a single shift can have a smaller ratio. One more fit of each learner, with an overlap that is fixed beforehand,
reduces the ratio to 1 on this subclass. It is a ratio of expected variances. It is neither a coverage nor a ratio of lengths.

**What it is worth in decisions.** `python reproduce/paired_decisions.py` counts them again from the stored numbers, in a
few seconds:

| Comparisons | OneFit against | More correct calls | More wrong calls |
|---|---|--:|--:|
| 10,500 of seven pairs, ten folds | the table-only rule with the same guarantee | +1,765 | +4 |
| 10,500 of seven pairs, ten folds | the usual interval times 1.453, no extra fit and no such guarantee | +22 | -4 |
| 28,800 fresh ones in 96 settings, five and ten folds | the usual interval times 1.500 or 1.453 | -284 | -64 |

The net difference in the second row, +22 and -4, is not statistically distinguishable from zero: per 100 comparisons it is
+0.21 with a paired 97.5% interval from -0.45 to +0.88 for correct calls, and -0.04 with -0.10 to +0.01 for wrong ones. The same
script computes both intervals from 40,000 resamples of the stored comparisons. The difference is the
sum of different parts: more correct calls than the fixed multiple with the squared error on the three stable pairs (+370),
fewer with the 0-1 error (-342) and on the unstable pair (-6). In the 96 settings the fixed multiple makes more correct calls
without an extra fit, and more wrong ones as well.

**Conditions.** OneFit needs nothing but training and the paired losses of rows. The statement about the variance holds for
independent rows, for paired losses with a finite second moment whose distribution does not change if the training rows are
permuted, and for a new fold that is fixed without a look at the data and overlaps the old ones as `planned_fold` does.

**One design with a certified coverage.** The design is the nested least-squares comparison with five folds of Section S6.2 of
arXiv:2612.26897v1, *Cross-validation Inference for Comparing Procedures with Similar Predictive Performance*: three common and
two added features and the errors are independent standard normal, and least squares on all five features is compared with
least squares on the three, with squared loss and no intercept. `N` is a multiple of 25 and at least 50, the new fold takes
`N / 25` rows from every old one, and the interval is the full one, `estimate ± 2.05 sqrt((D + Q) / N)`, without early stopping.
For this design the worst-case asymptotic miscoverage of OneFit, the limit superior in `N` of the supremum over coefficients
`beta` of the two added features in the closed unit ball `||beta||_2 <= 1`, is at most 4.358%; `beta` may change with `N`. So the
uniform asymptotic coverage over this ball is at least 95%, and the expected length is `O(1/N + ||beta||_2 / sqrt(N))`, uniformly
over the same ball. The certificate itself bounds a limiting probability `p(tau) <= 0.04358` for all `tau` in `[0, infinity)`, where
`tau` is the drift on the scale of the limit and not a coefficient. Nothing is certified for other learners.
`python reproduce/nested_ols_uniform_certificate.py --rebuild-tables --integer-verify` computes the bound from the start, see
[its page](reproduce/nested_ols_uniform_certificate.md). A [comparison on the same
data](reproduce/xu2026_same_data_comparison.md) puts OneFit beside the plug-in intervals of that reference, which are designed
for such settings.

## Reproduce

`python -m cvtrace selfcheck` tests an installation in 20 seconds. "The paper" is the one named on the front page.

| In the paper | Command | What it gives |
|---|---|---|
| Figure 1 and Appendix C.2 parity counterexample | `python reproduce/paper_figures.py` | the factor 4.516494, the two numerical examples, and the parity ratio 11 |
| Figure 2 | `python reproduce/paper_figures.py` | 96 fresh settings 2x2 miscoverage attribution (64/96 to 4/96) and H2 loss-smoothness comparison across 0-1, Brier and log losses |
| Appendix G, one-sided tests on F4 | `python reproduce/f4_onesided_direction.py` | false calls of the seven rules of the table and one more among 286 with Wilson intervals, detections among 1,214 |
| Table 1, blocks A, B and C | `python reproduce/paired_decisions.py` | correct and wrong calls, miscoverage %, 96-setting 2x2 flags, and paired differences with 97.5% intervals in 10,500, in 28,800 and in 400,000 comparisons |
| Table 2, with the timing | `python reproduce/nested_cv_comparison.py` | OneFit, the fixed multiple and nested cross-validation on the same 1,400 comparisons, and the time ratios 244.6 to 248.2 from paired trials |
| Table 3 (Section 5) and the paired comparisons in Appendix G | `python reproduce/xu2026_same_data_comparison.py` | OneFit beside the intervals of arXiv:2612.26897v1; without a signal its length is 1.545 times that of the within-fold interval |
| Theorem 4 (Section 3, proof in Appendix D) | `python reproduce/nested_ols_uniform_certificate.py --rebuild-tables --integer-verify` | the certified bounds: at most 4.358% for OneFit, and above 5.03% without a signal for the fixed multiple 2.77 |
| All four figures, as editable vector slides | `python reproduce/paper_figures.py --render-pptx OUT` | four `.pptx` files, with `--export-pdf` also `.pdf` |

Every script compares what it computes with the numbers of the paper and ends with an error if one differs. They read stored
results and train nothing. Only drawing needs more than the package itself: `python-pptx`, and LibreOffice with `pdfcrop` for PDF
files. [`reproduce/README.md`](reproduce/README.md) has the full list, with the tables of the appendix, the stored files and the
supplementary scripts. In those a table of real data is a finite pool from which rows are drawn without replacement.
[CLAIM_TO_CODE_MAP.md](docs/CLAIM_TO_CODE_MAP.md) links the theorems to their functions and to commands that check them,
and [lean/README.md](lean/README.md) describes the machine-checked proofs.

## Citation

```bibtex
@misc{luo2026onemorefit,
  title  = {One More Fit Can Eliminate Variance Overestimation in Cross-Validated Model Comparison},
  author = {Luo, Hongyi and Cheng, Qing and Cremers, Daniel and Meng, Liqiu},
  year   = {2026}
}
```

[CITATION.cff](CITATION.cff) has the same data. The repository is hosted at <https://github.com/bghjmn32/onefit-cv>. The code was contributed by Hongyi Luo alone.

## Contributing and licence

See [CONTRIBUTING.md](CONTRIBUTING.md) for the tests and [CHANGELOG.md](CHANGELOG.md) for what is in this version. The code
has the licence in [LICENSE](LICENSE), except for one Lean file under the Apache licence in
[lean/vendor](lean/vendor/README.md). A second one, `IndicatorSolution.lean` of the project ProbabilityApproximation, commit
`a2fc5bda874d9b69186c0ba165bf79f3b9897662` (Apache-2.0), is not part of this package: run `bash lean/scripts/fetch_vendor_deps.sh`
before `lake build`. The script downloads it and checks its SHA-256.
