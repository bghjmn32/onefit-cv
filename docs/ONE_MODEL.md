# One model: an interval for its cross-validated score

This page is about the score of a single learner. The comparison of two learners is on the
[front page](../README.md).

**Do you report cross-validated scores with an error bar, such as AUC 0.81 ± 0.03? The usual bar leaves out the
covariance between the folds. `cvtrace` measures it or puts an upper bound on it.**

**You have a model and data.** One line in place of `cross_val_score`:

```python
from sklearn.datasets import load_diabetes
from sklearn.ensemble import RandomForestRegressor
from cvtrace import cross_val_ci

X, y = load_diabetes(return_X_y=True)
print(cross_val_ci(RandomForestRegressor(), X, y))
```

```text
R squared 0.452, 95% interval [0.370, 0.533]  (5-fold cross-validation, 440 rows)
  usual error bar  [0.381, 0.522]: too short, by a factor of 1.16
  models trained   5 for the folds, none extra (this learner has a formula)
  about            the average of the 5 fold models on new data, not the model refitted on all rows
  note             2 rows beyond folds of equal size train every model and are not scored
```

**You run `RepeatedKFold`.** Keep the error of every row in every round, and hand in the table. No model is trained
in addition:

```py
import numpy as np
from sklearn.model_selection import RepeatedKFold
from cvtrace import swap_bar

errors, folds = np.zeros((10, len(y))), np.zeros((10, len(y)), dtype=int)
for i, (train, test) in enumerate(RepeatedKFold(n_splits=5, n_repeats=10).split(X)):
    model = RandomForestRegressor().fit(X[train], y[train])  # the loop you have
    errors[i // 5, test] = (y[test] - model.predict(X[test])) ** 2
    folds[i // 5, test] = i % 5
bar = swap_bar(errors, folds)
print(bar["estimate"], bar["low"], bar["high"])
```

**You ran several seeds.** Hand in every run as a line of the same two tables, also if all runs had the same folds:
`swap_bar` averages the seeds first, and `own_seeds=True` makes the bar shorter if every single fit had a seed of its
own. [More](USER_GUIDE.md#when-training-itself-is-random)

**You only have a file of old predictions.** One line per row: its fold, the true value and the prediction.

```bash
cvtrace audit predictions.csv
```

![Seven error bars for repeated cross-validation, one dot per setting. Those from the spread of the fold scores are far below 95%, those of cvtrace close to it.](images/repeated-cv.png)

Each dot is one of 464 combinations of a model, a data set and a way to repeat the cross-validation, and shows how often
the 95% error bar contained the true error in 700 runs; the black marks are medians. The bar from the spread of all fold
scores contained it in 57.3% of the runs on average, that of `cvtrace` in 96.5%, from the same errors and without another
model.

## Why the usual bar is too short

It treats the folds as independent. They are not: a row that is tested in one fold is a training row of all the other
models. So a score looks more certain than it is, and one model seems to beat another too often. `cvtrace` measures the
missing part from the models you have already trained, or from one or two more.

This is how much it matters if the cross-validation is run once:

| 95% error bar | contains the true error | extra fits | length |
|---|---|---|---|
| standard error of the held-out rows (the usual one) | 81.0% | 0 | 1.00 |
| spread of the five fold scores, t interval | 85.3% | 0 | 1.28 |
| corrected t interval (doi:10.1023/A:1024068626366) | 95.0% | 0 | 1.92 |
| **cvtrace**, learner with a formula | 94.2% | 0 | 1.54 |
| **cvtrace**, two more models | 94.8% | 2 | 1.60 |
| **cvtrace**, one more model, in any order | 94.5% | 1 | 1.58 |
| **cvtrace**, ten rounds instead of one | 93.6% | 0 | 1.36 |

2,000 simulated data sets, squared error of ridge regression with 200 rows and 100 features, five folds, a hard case.
`python examples/readme_figure.py` rebuilds the table, with `--save docs/images` also the figure below, and
`python -m reproduce.repeated_rounds` prints the numbers of the picture above. For nine kinds of learners the usual bar
covers 83.6% to 93.2% and `cvtrace` 94.5% to 99.7%, see the
[user guide](USER_GUIDE.md#how-often-it-contains-the-truth).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="images/coverage-dark.svg">
  <img alt="Two panels with 60 intervals each. The usual error bar misses the true error more often than the intervals of cvtrace do." src="images/coverage-light.svg">
</picture>

## What do you have?

| You have | Use | Models to train in addition |
|---|---|---|
| the predictions of one finished run | `cvtrace audit predictions.csv` | none. You get the longest interval that can be needed, 1.64 times the usual one for five folds |
| **repeated cross-validation** | the errors of a finished run: `swap_bar(errors, folds)`, or `cvtrace audit` with a column `repeat`. A model: `cross_val_ci(model, X, y, cv=RepeatedKFold(n_splits=5, n_repeats=10))` | **none.** With as many rounds as folds or more, such as 10 × 5 or 10 × 10, you get the shortest interval. With fewer, such as 2 × 5, it errs on the long side |
| other random splits, such as `ShuffleSplit` | `swap_bar(errors, trained)`, with `trained[t, i]` true if model `t` was trained on row `i` | none |
| one round, and room for one more model at any time | `cross_val_ci(model, X, y, extra_fits=1, n_jobs=6)` | one, which holds out a new fold. The interval errs on the long side, most of all for accuracy. Not for AUC and F1 |
| one round, and time to wait for a second one | `cross_val_ci(model, X, y)` | none for ridge, least squares, nearest neighbours and forests, two for all others. [Which is shorter?](USER_GUIDE.md#what-an-extra-fit-buys) |
| a network trained by gradient steps | [`cvtrace.torch`](DEEP_LEARNING.md): `StreamingProbe` in the training loop, or `cross_val_ci(train_fn, n)` around any script | none, or one or two |

To compare two models on the same folds use `compare(model_a, model_b, X, y)`. If you repeat the folds, hand
`swap_bar` the differences of the errors of the two models. To see whether a classifier has learned anything at all use
`test_against_chance(model, X, y)`.

`model` is a scikit-learn estimator or pipeline, a model of LightGBM or XGBoost, or a function `fit(X, y)` that
returns a fitted model or its `predict`. The other arguments are those of `cross_val_score`: `cv`, `scoring`,
`groups`, `params`, `n_jobs`. Scores are accuracy, AUC, F1, balanced accuracy, log loss, R squared, the squared and
absolute errors and [others](USER_GUIDE.md#what-you-can-pass), or your own function. With `groups=patient`,
patients stay together and count as the independent observations. Results have `.score`, `.interval`,
`.usual_interval`, `.widening`, `.fold_scores`, `.warnings` and `.to_dict()`.

A line `WARNING` in the printout tells you if rows have a copy in another fold, if a handful of rows decides the
score, or if one row makes up much of the variance. Read it before you quote the number.

The [examples](../examples/README.md) are complete scripts for these cases, most of them also as notebooks.

## When you do not need this package

- You have a separate test set. Its rows are independent, and the plain standard error is right.
- Your model is small for the data. For least squares with at least 25 rows per parameter, and five folds
  or more, the usual standard error is at most 5% too small
  ([formula](MATHEMATICAL_GUARANTEES.md#readings-that-need-only-the-k-fits-and-no-deletion)).
- You only rank settings to pick one and report no number. The ranking stays the same.
- You want to know how the score varies between data sets or training runs. That is another question, and
  this interval does not answer it.

## What the interval is about, and its limits

- **It is about the K fold models, not the final model.** The interval covers the average score of the
  five models on new rows. The model that you refit on all rows is usually a little better. In a suite of 96
  settings the same interval covered the refitted model in 93.1% of the runs and the fold models in 93.4%
  ([details](MATHEMATICAL_GUARANTEES.md)). The two drift apart when the model is very flexible for the
  number of rows, with more than 0.3 parameters per row, or trains for more steps on more data. Coverage of the refitted model
  fell to 82.6% in the worst setting. Use `cv=10` then, which halves the gap.
- **Coverage is a large-sample statement.** With 200 rows it can stay a little below 95%, as in the table
  above. With fewer than 50 rows take the interval as a rough guide.
- **Two extra fits shorten the interval only if a few rows change the model smoothly.** Linear models with 50
  features do from about 1,000 rows on, boosted trees with the log loss or the AUC from about 5,000. Otherwise
  the two fits say too little, and you get the longest interval that can be needed, 1.64 times the usual
  one for five folds. The printout says so. Try `extra_fits=1` then: for the log loss of boosted trees and of a
  small network it gave [1.16 to 1.51 times](USER_GUIDE.md#what-an-extra-fit-buys) the usual length.
- **Rows must be independent**, or grouped with `groups=`. For time series see `block_units` in the
  [research guide](RESEARCH_GUIDE.md#before-you-rely-on-an-interval).
- **Rare errors and outliers.** If fewer than ten rows are wrong, or one row makes up much of the
  variance, no interval of this kind is reliable. The printout warns.

## Research behind it

The [research guide](RESEARCH_GUIDE.md) describes the layer below: `cv_trace` shows how every row moves the
errors of the others, `echo_bar` takes any training function, and there are tools for PyTorch networks that need no
extra training and for the winner of a grid search. [CLAIM_TO_CODE_MAP.md](CLAIM_TO_CODE_MAP.md) links every theorem to
its function and to a command that checks it, and [lean/README.md](../lean/README.md) describes the machine-checked
proofs: 1,436 Lean 4 modules in 25 sub-libraries, 106 headline theorems in [`lean/Headline.lean`](../lean/Headline.lean),
no `sorry` and no axiom beyond Lean's three standard ones. The scripts in [`reproduce/`](../reproduce/README.md) rebuild
the figures and tables of the paper named on the front page; the documents here call it "the paper".
There, a table of real data is a finite pool from which rows are drawn without replacement.

<details>
<summary>A PyTorch network without any extra training</summary>

`CVProbe` trains the K models and measures the missing part with a few more passes through each of them. It
needs a loss and a score that return one value per row. While it is in use, do not change `X` and `y` in
place, also not through `.data`.

```py
import torch
from cvtrace.cvprobe import CVProbe, sgd

X = torch.randn(200, 20)
y = (torch.rand(200) < torch.sigmoid(2 * X[:, 0])).float()
start = {"W": torch.randn(16, 20) / 20**0.5, "v": torch.randn(16) / 4}
net = lambda p, x: torch.tanh(x @ p["W"].T) @ p["v"]
bce = torch.nn.functional.binary_cross_entropy_with_logits
loss = lambda p, x, y: bce(net(p, x), y, reduction="none")
brier = lambda p, x, y: (torch.sigmoid(net(p, x)) - y) ** 2
result = CVProbe(start, loss, brier, sgd(1.0), X, y, steps=20, K=5).run(check=0)
print(result.interval(), result.se / result.se_within, result.n_extra_fits)
```

</details>
