# User guide

For people who run cross-validation and report a number. The theory is in
[MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md). The functions below this layer are in the
[research guide](RESEARCH_GUIDE.md) and in [API_REFERENCE.md](API_REFERENCE.md).

- [Read the printout](#read-the-printout)
- [What you can pass](#what-you-can-pass)
- [What an extra fit buys](#what-an-extra-fit-buys)
- [Repeated cross-validation](#repeated-cross-validation)
- [When training itself is random](#when-training-itself-is-random)
- [How often it contains the truth](#how-often-it-contains-the-truth)
- [The fold models and the final model](#the-fold-models-and-the-final-model)
- [Compare two models](#compare-two-models)
- [Better than guessing?](#better-than-guessing)
- [Old predictions in a file](#old-predictions-in-a-file)
- [How it works](#how-it-works)
- [Questions](#questions)

## Read the printout

```python
from sklearn.datasets import load_diabetes
from sklearn.ensemble import RandomForestRegressor
from cvtrace import cross_val_ci

X, y = load_diabetes(return_X_y=True)
result = cross_val_ci(RandomForestRegressor(), X, y, scoring="mean_absolute_error")
print(result)
```

```text
mean absolute error 46.5, 95% interval [42.9, 50.0]  (5-fold cross-validation, 440 rows)
  usual error bar  [43.4, 49.6]: too short, by a factor of 1.15
  models trained   5 for the folds, none extra (this learner has a formula)
  about            the average of the 5 fold models on new data, not the model refitted on all rows
  note             2 rows beyond folds of equal size train every model and are not scored
```

| Line | Meaning |
|---|---|
| first | the score, and the interval to report |
| `usual error bar` | the interval without the part between folds: standard deviation of the held-out losses within a fold, divided by the square root of the number of rows. Then how it compares |
| `models trained` | the K fold models, and the extra fits that were needed |
| `about` | what the interval is about. See [below](#the-fold-models-and-the-final-model) |
| `more rounds` | only after repeated cross-validation: how much shorter the interval would be after [more rounds](#repeated-cross-validation) |
| `WARNING` | a reason not to rely on the numbers: copies of rows in several folds, a score that a handful of rows decide, a single row that dominates, fewer than 50 rows |
| `note` | what you should know about the length of the interval and about the score: rows not scored, which class counts as positive |

"Too short, by a factor of 1.15" was measured. "Up to 1.64 times too short" means that nothing could be
measured, or that the measurement was too noisy, and the interval is the longest one that can be needed. "Up to
about 1.15 times" comes from repeated cross-validation, `extra_fits=1` and `extra_fits="seed"`, which measure an upper
limit.

In a program, use the attributes. `result.to_dict()` holds the same without the rows, ready for JSON.

| Attribute | Content |
|---|---|
| `score`, `low`, `high`, `interval` | the score and its interval |
| `usual_low`, `usual_high`, `usual_interval`, `widening` | the usual interval, and the length of the new one relative to it |
| `fold_scores` | one score per fold, equal to those of `cross_val_score` on the same folds |
| `extra_fits`, `fold_fits`, `rounds`, `method` | what was trained, and how the length was found: `formula`, `two_fits`, `new_fold`, `new_seed`, `repeats`, `streaming`, `worst_case`, `certificate` |
| `longest`, `noise_sd`, `ratio`, `df` | whether the interval is the longest one, and the measurement behind it |
| `values`, `folds`, `splits()` | contribution and fold of every row, and the folds for the `cv=` argument of scikit-learn |
| `warnings`, `notes`, `more_rounds` | the lines `WARNING`, `note` and `more rounds` of the printout |

## What you can pass

**`model`**

- An estimator that scikit-learn can clone: pipelines, `GridSearchCV`, and models with the same methods. LightGBM 4.6
  and XGBoost 3.2 pass `tests/test_boosting_libraries.py`. The file also has the tests for CatBoost, which we have
  not run yet. Everything inside a pipeline is refitted in every fold.
- Or a function `fit(X_train, y_train)` that returns a fitted model or a function `predict(X)`. A model that
  scikit-learn cannot clone goes in this way: `lambda X, y: MyModel(depth=3).fit(X, y)`. For classes
  `predict` returns labels, the probability of the second class, or one column of probabilities per class. A target
  with few distinct values counts as classes, so name a score such as `r2` for ratings and small counts. Training
  must be repeatable: fix its seed inside.

**`params`** are arguments of `model.fit`, as in `cross_val_score`. Those with one value per row are cut to the
training rows: `params={"sample_weight": w}`. The weights change the training only. Every row counts once in the
score. A model with weights has no formula, so two extra fits are used.

**`scoring`**

| Kind | Names |
|---|---|
| labels | `accuracy` (default for classifiers) |
| probabilities | `log_loss`, `brier_score` |
| ranking, two classes | `roc_auc`, `average_precision` |
| classes, averaged over the folds | `f1`, `precision`, `recall`, `specificity`, `balanced_accuracy`, `matthews_corrcoef`, `f1_macro` |
| numbers | `r2` (default for regressors), `mean_squared_error`, `root_mean_squared_error`, `mean_absolute_error`, `mean_absolute_percentage_error`, `mean_squared_log_error`, `root_mean_squared_log_error`, `mean_poisson_deviance`, `mean_gamma_deviance` |
| your own | a function `scorer(model, X, y)` that returns one value per row |

`compare` takes the higher value of your own function as the better one, so return the negative of a cost there.
The names of scikit-learn with `neg_`, such as `neg_log_loss`, work and give negative numbers. `r2` and the
root errors are not averages of rows, so the interval uses their first-order expansion.

The scores of the rows "ranking" and "classes" belong to a whole fold. They are computed in every fold as in
scikit-learn and averaged. The second class in sorted order is the positive one, and the printout names it: of
`"churned"` and `"stayed"` it is `"stayed"`. For the F1 of the other class pass `y == "churned"` as the target. For the
interval every row gets its share in the score; for the AUC this is the variance of DeLong and others. These scores
always need extra fits in pairs, so not `extra_fits=1`, and do not take `groups`. The printout warns if fewer than 15
rows decide the score or a class has fewer than 10 rows per fold.

**`cv`** is a number of folds, a splitter of scikit-learn, a list of `(train, test)` pairs, or one fold label per
row. The default is 5. A number means random folds, with equal shares of every class for classifiers.
The rows are shuffled first, so the folds differ from those of `cross_val_score(..., cv=5)`. For the same folds pass
the same splitter to both. `RepeatedKFold` and `RepeatedStratifiedKFold` work as well, see
[below](#repeated-cross-validation), and so do finished runs of `ShuffleSplit`. All folds are cut to one size. The few
rows beyond it train every model and are not scored.

**`groups`** has one label per row, for example the patient. Rows of a group stay in one fold, and the interval
treats groups as the independent observations. Use it whenever rows of the same person, site, document or machine
appear more than once.

**`random_state`** fixes the folds, the rows left out in extra fits, and every unset seed of the model. With repeated
cross-validation and with `extra_fits="seed"` every fit gets a seed of its own, which follows from it. Two calls with
the same value give the same result.

**`n_jobs`** is the number of processes for the K fold fits. Extra fits run one after the other, except for
`extra_fits=1` and `extra_fits="seed"`, where all K + 1 fits run together.

## What an extra fit buys

| `extra_fits` | Models trained for 5 folds | When |
|---|---|---|
| `"auto"` | 5 if there is a formula, otherwise 7 | the default |
| `0` | 5 | no more models can be trained. The interval has 1.64 times the usual length, 2.1 times for 10 folds |
| `2` | 7 | a few rows change the model smoothly, as for linear and kernel models |
| `4` | 9 | a second, independent reading. Worth it if the note suggests it |
| `1` | 6 | a few rows change the model erratically, as for boosted trees and networks. Or only one more model is possible, all fits must run at the same time, or training cannot be repeated with the same batches |
| `"seed"` | 6 | another seed changes the losses about as much as other rows do, as for deep networks on little data. See [below](#when-training-itself-is-random) |

Learners with a formula need no extra fit. The effect of every single training row on every prediction follows from the
fitted model: `Ridge`, `RidgeClassifier`, `LinearRegression`, `KernelRidge`, `KNeighborsClassifier`,
`KNeighborsRegressor`, random forests, extra trees with `bootstrap=True`, and bagging. This holds for the
estimator alone. In a pipeline the earlier steps learn from the same rows, so two extra fits are used. The time
of the formula grows with the square of the number of rows. Above 2,000 rows for the linear learners, 5,000 for
nearest neighbours and 10,000 for forests, two extra fits are used as well.

For all other learners two more models are trained, each without a few rows. If a few rows change the
predictions smoothly, the reading is precise and the interval gets short. If they change them
erratically, the reading is mostly noise, and the interval is the longest one.

`extra_fits=1` trains one more model that holds out a new fold, drawn at random across the others. It is known
before anything is trained. On the rows of the new fold two models can be compared that were trained on different rows
and saw neither of them. That measures how strongly the learner reacts to its training rows, and the interval is long
enough for a learner that reacts this strongly.

| Learner | Score | Two extra fits: 200 rows | 1,000 | 5,000 | One new fold: 200 rows | 1,000 | 5,000 |
|---|---|---|---|---|---|---|---|
| logistic regression, 50 features | accuracy | 1.65 | 1.11 | 1.01 | 1.65 | 1.38 | 1.19 |
| logistic regression, 50 features | log loss | 1.46 | 1.11 | 1.02 | 1.40 | 1.10 | 1.02 |
| logistic regression, 50 features | AUC | 1.31 | 1.11 | 1.02 | – | – | – |
| support vector machine, 20 features | accuracy | 1.65 | 1.15 | 1.06 | 1.55 | 1.42 | 1.34 |
| network, 10 features | log loss | 1.65 | 1.64 | 1.41 | 1.43 | 1.51 | 1.22 |
| boosted trees, 10 features | accuracy | 1.65 | 1.64 | 1.64 | 1.65 | 1.62 | 1.45 |
| boosted trees, 10 features | log loss | 1.65 | 1.64 | 1.17 | 1.39 | 1.32 | 1.16 |
| boosted trees, 10 features | AUC | 1.65 | 1.46 | 1.13 | – | – | – |

Median length relative to the usual interval, 100 data sets per entry. The longest interval has 1.64, or 1.65 for
200 rows. The commands are `python -m reproduce.interface_coverage --full --length`, and the same with
`--extra-fits 1`. AUC and the other scores of a whole fold need extra fits in pairs.

Two extra fits read the covariance between the folds. A new fold reads an upper limit for it, with much less noise. If
a few rows change the model erratically, as for the network and the boosted trees, the interval from a new fold is as
short or shorter at every size, with half the extra work. For the log loss of logistic regression both are the same. For
the accuracy of linear and kernel models two extra fits are shorter from about 1,000 rows on. A small change of the model
flips a few labels, and the limit counts every flip in full.

For your own jobs on a cluster, `planned_fold` writes down the rows that the extra model holds out, and `swap_bar`
turns the losses of all jobs into the interval, see the [example](../examples/all_fits_at_once.py).

## Repeated cross-validation

If you ran the cross-validation several times, with new folds each time, no other model is needed:

```python
from sklearn.model_selection import RepeatedKFold
from sklearn.svm import SVR

rounds = RepeatedKFold(n_splits=5, n_repeats=10, random_state=0)
print(cross_val_ci(SVR(C=30), X, y, cv=rounds, scoring="mean_absolute_error"))
```

```text
mean absolute error 44.3, 95% interval [40.9, 47.6]  (5-fold cross-validation repeated 10 times, 440 rows)
  usual error bar  [41.1, 47.5]: too short, by a factor of 1.06
  models trained   50 for the folds, none extra (the rounds show how far the models differ)
  about            the average of the 50 fold models on new data, not the model refitted on all rows
  more rounds      20 rounds instead of 10 would hardly make the interval shorter
  note             10 rounds of 5 folds are enough to measure what the usual bar leaves out
  note             2 rows beyond folds of equal size train every model and are not scored, others in every round
```

The score is the average of all rounds. How the length is found depends on the number of rounds and folds, never on the
losses, and the note says which way was taken:

| Rounds × folds | For example | What you get |
|---|---|---|
| as many rounds as folds, or more | 10 × 5, 10 × 10, 5 × 5, 5 × 2 | what the usual bar leaves out is **measured**. Two rows that are tested in the same fold do not train each other's models. In another round they are in different folds, and then they do. The difference shows how much rows move each other's losses |
| fewer rounds than folds | 2 × 5, 3 × 10 | an **upper bound**. There are too few such pairs of rounds for a steady measurement. The rounds only show how strongly the model reacts to its training rows, and the interval covers the variance that such a reaction can cause in a learner that treats its training rows alike |

**How many rounds?** For an accurate score two or three are enough. If the interval you report should be short as well,
do as many rounds as folds. Rounds in between hardly shorten it, because up to there it is an upper bound. In 232
settings (eight learners on four tables, 500 and 1,000 rows, five and ten folds, two losses, 1,000 data sets each) this
was the price of stopping early, compared with ten rounds:

| Stop after | The error of the score is larger by | The reported interval is longer by |
|---|---|---|
| 2 rounds | 4.8% | 33% |
| 3 rounds | 2.8% | 31% |
| as many rounds as folds | 0.8% | 3.6% |

The line `more rounds` of the printout, and `bar["more_rounds"]` of `swap_bar`, estimates the second column from your
own rounds, for example "10 rounds instead of 3 would make the interval about 25% shorter". It looks ahead to ten
rounds, to as many as there are folds if that is more, and to twice as many as you have after that. Take it as a rough
figure: after three rounds, in the same settings, the length it foresaw was 1.01 times the real one in the median, and
0.85 to 1.28 times in four out of five data sets. For deciding when to stop, a forecast of this kind was about as good
as always stopping after two rounds.

Folds with equal shares of every class, as from `RepeatedStratifiedKFold`, need no other formula. In simulations with four
learners, two or three classes, and five rounds of five or ten rounds of ten such folds, the interval contained the truth
95.8% of the time on average and 93.0% at worst.

For runs that are over, two tables are enough: the loss of every row in every round, and its fold, both of shape
(rounds, rows). `swap_bar(losses, folds)` returns the interval, see the
[example](../examples/repeated_cross_validation.py). Folds may differ in size. To compare two learners that were tested on
the same folds, pass the differences of their losses. A file with one line per row and round works with
[`cvtrace audit`](#old-predictions-in-a-file). `bar["method"]` is `"read"` or `"bound"`, and `bar["why"]` gives the reason in
a sentence.

Other random splits work too. Pass one line per model instead of one per round, and for the folds a table of booleans,
true where the model was trained on the row. With test sets of 20% of the rows, 25 splits are enough to measure what the
usual bar leaves out, with 10% it takes 100. With fewer splits you get the upper bound:

```py
from cvtrace import swap_bar
from sklearn.model_selection import ShuffleSplit

trained, losses = np.zeros((25, len(y)), dtype=bool), np.full((25, len(y)), np.nan)
for t, (train, test) in enumerate(ShuffleSplit(25, test_size=0.2, random_state=0).split(X)):
    trained[t, train] = True
    losses[t, test] = abs(y[test] - SVR(C=30).fit(X[train], y[train]).predict(X[test]))
bar = swap_bar(losses, trained)
print(bar["estimate"], bar["low"], bar["high"])
```

- All models must be trained in the same way. The seed may be one for all or a new one for each. A learner that
  shuffles or resamples its training rows should get a new one for each, as with `random_state=None` in scikit-learn.
  Several runs with the same folds count as one round, see [the next section](#when-training-itself-is-random).
- It needs one value per row, so not the AUC, F1 and other scores of a whole fold. Rows may be grouped with `groups=`.
- Beyond as many rounds as folds, more rounds make the interval only a little shorter. They do not add data. The spread
  of the averages of the rounds shows how much the choice of the folds matters. It is not an error bar for new rows, and
  usually far too short.
- With fewer rounds than folds the interval errs on the long side, most of all for accuracy.
- The learner must not care about the order of its training rows, or shuffle them. The folds must be drawn at random, if
  you like with equal shares of every class.
- Both ways rest on theorems for every number of rows: on average the interval is not too short, for any such learner.
  Where the covariance is measured, random folds can miss this by a share of the order 1/n. For learners that no few
  rows change much, the coverage in large samples is not below the nominal one with the upper bound. Where the
  covariance is measured it can be lower by up to half a point. Every result also has `safe_half`, the
  length by the upper bound. Take it for small samples or losses with heavy tails.
- `swap_bar(losses, folds, method="curve")` is a shorter upper bound, which adds what is known about the most
  unfavourable learner. It has no guarantee for small samples. Do not use it to compare two models that differ in one or
  two parameters: there it covered as little as 89.5%.

## When training itself is random

With another seed a network gives other predictions, for the same rows and the same folds. The intervals of this guide
remain long enough then. But the upper bounds are longer than necessary: they take every change of the losses for a
reaction to the training rows, and part of it is only the seed. A second seed for the same fold shows how large that
part is, and it can be subtracted.

**You ran the same folds with several seeds.** Hand in all runs, one line per run. No further model is needed:

```py
bar = swap_bar(losses, folds, own_seeds=True)  # both tables have a line per run, lines of `folds` may be equal
```

The losses of every row are first averaged over the runs with the same folds. After that, only different folds count as
rounds: ten runs with five different sets of folds are read like five rounds, and three seeds of one set of folds like a
single round, which gives an upper bound. `bar["why"]` says how the runs were counted, whether the part of the seeds was
subtracted, and if not, why not. Numbers of seeds may differ. `cross_val_ci` takes such runs as well, as
`cv=folds * 3` for a list `folds` of `(train, test)` pairs, and `cvtrace audit` as rounds of the column `repeat`.

**Say `own_seeds=True` only if every single fit had a seed of its own**, the folds of one run included, as with
`seed = 100 * run + fold`. The tables do not show which seeds were used, so `cvtrace` cannot check it, and nothing is
subtracted unless you say so. If it is not true, the interval can come out at 60% of the length it needs:

| Seeds | `own_seeds=True`? |
|---|---|
| another one for every fit, or none set at all | yes |
| one per run, `seed = run`, the same for all folds of the run | **no** |
| one per fold, `seed = fold`, the same in every run | **no** |
| all fits start from the same weights, everything else has a seed of its own | yes, if the runs that repeat the folds start from these weights too |

**You have one run and room for one more model.** `extra_fits="seed"` trains the first fold once more, with another
seed. All six fits get seeds of their own, can run together, and nothing has to be known about the first five:

```py
cross_val_ci(model, X, y, extra_fits="seed", n_jobs=6)
```

A function `fit(X, y)` gets no seed from `cvtrace`. It must draw a new one in every call, which `extra_fits=2` does not
allow. In `cvtrace.torch` the same switch [works for any training script](DEEP_LEARNING.md#which-route).

How long the interval gets depends on the share of the seed in the variance of the losses within a fold:

| Share of the seed | 0% | 25% | 50% | 75% |
|---|---|---|---|---|
| length for one set of five folds, relative to the usual interval | 1.64 | 1.51 | 1.36 | 1.19 |

So it pays off if training is mostly chance. For models that hardly depend on the seed the other extra fits are far
shorter: for the mean absolute error of a network with 50 hidden units (`MLPRegressor`, standardised inputs) on the
table of 440 rows above, `extra_fits="seed"` gave 1.63 times the usual length and `extra_fits=1` 1.07 times.

Measured on real networks, five folds, always with the usual interval of the same fits for comparison:

| Training | Rows | Score | Usual | cvtrace | Extra fits | Length |
|---|---|---|---|---|---|---|
| ResNet-20, one more seed for one fold | 500 | accuracy | 93.7% | 97.4% | 1 | 1.26 |
| | 1,000 | accuracy | 94.0% | 98.7% | 1 | 1.30 |
| | 2,000 | accuracy | 93.9% | 98.7% | 1 | 1.35 |
| | 500 | log loss | 92.0% | 98.8% | 1 | 1.42 |
| | 1,000 | log loss | 93.8% | 99.5% | 1 | 1.47 |
| | 2,000 | log loss | 93.8% | 99.9% | 1 | 1.48 |
| ResNet-20, two seeds for every fold | 500 | accuracy | 93.2% | 98.7% | 0 | 1.35 |
| | 500 | log loss | 91.3% | 99.0% | 0 | 1.50 |
| DistilBERT, one more seed for one fold | 500 | accuracy | 96.6% | 100.0% | 1 | 1.42 |
| | 500 | log loss | 96.4% | 99.0% | 1 | 1.41 |

ResNet-20 was trained on random subsets of CIFAR-10 with batch normalisation, momentum, random crops and flips, and
early stopping on a tenth of the training rows, DistilBERT was fine-tuned on subsets of SST-2. The log loss of a row
was cut at 10. There were 840 subsets per line, 384 for DistilBERT, so the standard errors of the coverage are at most
1.0 points. The order of the batches, the crops and the rows for early stopping had their own seed in every fit. The
starting weights were the same for all fits of a subset, except in the lines with two seeds for every fold, where they
differed as well. Without the subtraction all these intervals have 1.64 times the usual length, and so they have for
ResNet-20 with `extra_fits=2`. For DistilBERT `extra_fits=2` gave 1.45 and 1.34 times, so there the second seed gains
nothing.

With several rounds the gain is larger. Five rounds of five folds on 500 images and one more seed for one fold gave
0.95 times the usual length of a single round for the accuracy, with a coverage of 95.8%, and 1.03 times with 97.3% for
the log loss (336 subsets, all seeds different in every fit). Without the subtraction it was 1.25 and 1.20 times.

- The subtraction needs enough rows with a second seed. For one set of five folds one fold of 24 rows is enough, for
  three rounds of five folds it takes 1,352 rows. With fewer nothing is subtracted, and `bar["why"]` says how many are
  missing. The numbers of rounds and rows decide this, never the losses. The limit was chosen on simulated data.
- Repeat a fold completely. In a table, the line of such a run has the losses of this fold, and `-1` in `folds`
  elsewhere. It shows the part of the seed and does not enter the score.
- The part of the seed is not subtracted for random splits, for `method="curve"`, and if a new fold was drawn as with
  `extra_fits=1`. There the seeds of equal splits are only averaged.
- What the interval is about does not change: the average of the models that were trained, now over folds and seeds. It
  does not describe the best of several seeds.

## How often it contains the truth

A 95% interval should contain the true average score of the fold models in 95% of all data sets. Simulated data show
how close it comes. The truth is computed on 10,000 new rows.

| Learner, default settings | Score | Rows × features | Usual | cvtrace | Extra fits | Length | Longest |
|---|---|---|---|---|---|---|---|
| ridge | R squared | 200 × 100 | 87.3% | 95.0% | 0 | 1.36 | 0% |
| ridge classifier | accuracy | 200 × 100 | 88.7% | 94.7% | 0 | 1.21 | 0% |
| 5 nearest neighbours | accuracy | 200 × 10 | 91.4% | 95.0% | 0 | 1.13 | 0% |
| random forest | accuracy | 200 × 10 | 91.9% | 97.2% | 0 | 1.44 | 0% |
| logistic regression | accuracy | 200 × 50 | 89.7% | 96.1% | 2 | 1.65 | 51% |
| logistic regression | log loss | 200 × 50 | 83.6% | 94.5% | 2 | 1.54 | 42% |
| logistic regression | AUC | 200 × 50 | 87.5% | 95.2% | 2 | 1.33 | 17% |
| logistic regression | F1 | 200 × 50 | 90.8% | 95.6% | 2 | 1.14 | 5% |
| logistic regression | accuracy | 1,000 × 200 | 90.7% | 98.3% | 2 | 1.64 | 51% |
| support vector machine | accuracy | 1,000 × 20 | 91.4% | 95.3% | 2 | 1.16 | 27% |
| network | log loss | 200 × 10 | 86.7% | 96.5% | 2 | 1.65 | 78% |
| boosted trees | accuracy | 300 × 10 | 92.4% | 99.7% | 2 | 1.64 | 93% |
| boosted trees | AUC | 300 × 10 | 91.7% | 98.7% | 2 | 1.61 | 46% |
| decision tree | R squared | 300 × 10 | 93.2% | 98.9% | 2 | 1.64 | 79% |
| logistic, 4 rows per group | accuracy | 400 × 20 | 90.5% | 97.3% | 2 | 1.65 | 51% |

| Learner, other extra fits | Score | Rows × features | Usual | cvtrace | Extra fits | Length | Longest |
|---|---|---|---|---|---|---|---|
| ridge, extra_fits=2 | R squared | 200 × 100 | 87.3% | 96.4% | 2 | 1.65 | 62% |
| ridge, extra_fits=4 | R squared | 200 × 100 | 87.3% | 97.0% | 4 | 1.65 | 51% |
| logistic, extra_fits=0 | accuracy | 200 × 50 | 89.7% | 99.1% | 0 | 1.65 | 100% |
| ridge, extra_fits=1 | R squared | 200 × 100 | 87.3% | 96.3% | 1 | 1.49 | 25% |
| logistic, extra_fits=1 | accuracy | 200 × 50 | 89.7% | 98.9% | 1 | 1.65 | 57% |
| logistic, extra_fits=1 | log loss | 200 × 50 | 83.6% | 94.1% | 1 | 1.41 | 15% |
| logistic, extra_fits=1 | accuracy | 1,000 × 200 | 90.7% | 99.4% | 1 | 1.64 | 62% |
| network, extra_fits=1 | log loss | 200 × 10 | 86.7% | 95.5% | 1 | 1.46 | 22% |
| boosted trees, extra_fits=1 | accuracy | 300 × 10 | 92.4% | 99.4% | 1 | 1.64 | 54% |
| ridge, 10 rounds | R squared | 200 × 100 | 91.3% | 95.6% | 0 | 1.23 | 1% |
| logistic, 10 rounds | accuracy | 200 × 50 | 94.9% | 95.2% | 0 | 1.05 | 0% |
| logistic, 10 rounds | log loss | 200 × 50 | 86.3% | 93.7% | 0 | 1.25 | 0% |

`python -m reproduce.interface_coverage --full`, 1,000 data sets per row, so a coverage of 95% has a standard
error of 0.7 points. `length` is the median length relative to the usual interval, `longest` how often the
interval was the longest one.

What to take from the tables:

- The usual interval contained the truth in 83.6% to 93.2% of the runs. It falls short most for models with many
  parameters.
- With the default settings of cvtrace it was 94.5% to 99.7%. Where the reading is noisy, as for single and boosted
  trees, the coverage is above 95%, and the noise is paid with length.
- One more model that holds out a new fold gave 94.1% to 99.4%. For the log loss and R squared the intervals were shorter
  than those after two extra fits. For accuracy they were as long, and covered more than 95%.
- Ten rounds of cross-validation gave 93.7% to 95.6% without any extra model, and by far the shortest intervals. The
  average of ten rounds varies less than one round, so the usual interval around it also contained the truth more often
  than around one round, in 86.3% to 94.9%.

The picture on the page [One model](ONE_MODEL.md) is from another experiment, on repeated cross-validation only: eight kinds of
learners on three tables of real data and a simulated one, with 500 and 1,000 rows, five losses and four ways to repeat. The
error bar was compared with the average error of the same fold models on thousands of other rows of the table, in 700 runs
per setting. Coverage is the average over the 116 settings of a line, with the lowest one in brackets, and length is relative
to the shortest interval that covers 95%:

| Rounds × folds | Spread of the fold scores | Nadeau and Bengio | cvtrace | cvtrace, `method="bound"` |
|---|---|---|---|---|
| 10 × 5 | 42.7% (30.2%), 0.29 | 95.2% (83.2%), 1.06 | 95.6% (91.1%), 1.05 | 98.1% (94.0%), 1.32 |
| 10 × 10 | 41.4% (21.0%), 0.28 | 93.3% (73.3%), 0.98 | 95.8% (91.5%), 1.08 | 98.4% (93.5%), 1.43 |
| 5 × 2 | 65.5% (45.2%), 0.51 | 98.5% (93.1%), 1.69 | 96.4% (93.7%), 1.09 | 97.7% (93.7%), 1.22 |
| 2 × 5 | 79.6% (59.5%), 0.69 | 96.6% (88.4%), 1.29 | 98.1% (93.4%), 1.31 | the same |

In 24 of the 464 settings cvtrace is below 94%, in 21 of these with 500 rows. `python -m reproduce.repeated_rounds` prints
these numbers, for the other error bars of the picture too, from the recorded coverage of every setting.

Nadeau and Bengio made their interval for another target, the average error over all training sets of this size. For this
target it covers 94.8% on average and 58.0% at worst, cvtrace 95.1% and 81.2%. It is below 94% in 123 settings, cvtrace in
145. So do not read the interval of cvtrace as one for models that others will train on other data.

## The fold models and the final model

The interval is about the average score of the K models that were trained in cross-validation. People often use another
model in the end: the same recipe trained on all rows. It has seen K/(K−1) times as many rows and is usually a
little better.

In a suite of 96 settings with real and simulated data, the interval contained the score of the refitted model
in 93.1% of the runs and that of the fold models in 93.4%. In six settings the refitted model was missed
at least two points more often, down to 82.6% coverage in the worst one
([source](MATHEMATICAL_GUARANTEES.md), `python -m reproduce.suite_96cells_and_probes --full --part deployed`).
In all six the model had at least 0.3 effective parameters per row. The two also differ if the final model is trained for
the same number of epochs, because more rows then mean more steps.

What to do in such a case: use `cv=10`, which halves the gap, or say in the report that the interval is about
models trained on 80% of the data.

## Compare two models

```python
from sklearn.linear_model import Ridge
from cvtrace import compare

result = compare(Ridge(alpha=0.1), RandomForestRegressor(), X, y, scoring="mean_absolute_error")
print(result)
```

```text
mean absolute error: A 44.3, B 46.5  (5-fold cross-validation, 440 rows)
  A - B            -2.2, 95% interval [-4.8, +0.5], p = 0.10: no clear winner, the interval contains zero
  usual error bar  [-4.2, -0.2]: too short, by a factor of 1.31; it gives p = 0.034
  models trained   10 for the folds, none extra (this learner has a formula)
  about            the average difference of the 5 pairs of fold models on new data
  note             2 rows beyond folds of equal size train every model and are not scored
```

Both models see the same folds, and the interval is computed from the differences of the rows. It is much
shorter than two separate intervals suggest. `difference`, `interval`, `p_value` and `better` (`"A"`, `"B"` or
`None`) are attributes. For accuracy, the p-value is never below that of the exact sign test on the rows where
the models disagree.

`compare` takes one run of cross-validation. If you repeated the folds, pass the differences of the losses of the two
models to `swap_bar`, see [repeated cross-validation](#repeated-cross-validation).

[`onefit_bar`](API_REFERENCE.md#onefit_bar-two-learners-one-more-fit-of-each) builds another interval for the same
difference. It trains each model once more, without a new fold, and `print` shows which one is ahead. Its docstring
states the conditions. `compare(..., extra_fits=1)` trains one more model of each as well. Its interval is somewhat
shorter for the same score, with the critical value 1.96 in place of 2.05 and a cap on the variance, and the statements
of that docstring are not about it.
[`onefit_from_losses`](API_REFERENCE.md#onefit_from_losses-the-same-interval-from-losses-and-which-learner-it-favours)
builds the interval of `onefit_bar` from losses that you already have.

The p-value is for one comparison. With ten candidates, use `level=1 - 0.05 / 10`. For the winner of a grid, see
[`select_winner`](RESEARCH_GUIDE.md#which-function-for-which-question).

## Better than guessing?

```python
import numpy as np
from sklearn.linear_model import RidgeClassifier
from cvtrace import test_against_chance

rng = np.random.default_rng(0)
noise, label = rng.normal(size=(200, 50)), np.arange(200) % 2
print(test_against_chance(RidgeClassifier(), noise, label))
```

```text
accuracy 0.445 against 0.500 for guessing: p = 0.89, one-sided  (5-fold cross-validation, 200 rows)
  usual test       p = 0.94: treats the folds as independent
  correction       standard error times 1.28, no extra fit
```

Without any signal the score still varies more than that of independent guesses, because the folds share training rows.
For two classes of equal size the standard error is too small by a constant, 1.28 for accuracy and 1.40 for the
area under the ROC curve. The constants hold for learners that are nearly linear in the labels, such as ridge,
linear discriminants and linear support vector machines, with many effective features. For classes of unequal
size or with `groups` the test uses the largest factor that can be needed. For other scores, compare the model
with `DummyClassifier()`.

## Old predictions in a file

```bash
cvtrace audit predictions.csv
```

One line per row of the data. The columns are found by their names, or given with an option.

| Column | Names that are found | Option |
|---|---|---|
| fold | `fold`, `folds`, `cv_fold`, `split`, ... | `--fold` |
| true value | `y_true`, `y`, `target`, `label`, `truth`, ... | `--truth` |
| predicted label or number | `y_pred`, `pred`, `prediction`, ... | `--pred` |
| probability of the second class | `y_prob`, `proba`, `probability`, `y_score`, ... | `--proba`, also `p_a,p_b,p_c` for more classes |
| or a loss per row | `loss`, `error`, ... | `--loss` |
| group, if there is one | `group`, `patient`, `subject`, `participant`, ... | `--group` |
| round of repeated cross-validation, and name of the row | `repeat`, `repetition`, `round`, ... and `id`, `row`, `index`, ... | |

The score is the accuracy for labels, R squared for numbers and the log loss for probabilities. `--metric` changes it,
for example `--metric roc_auc` for a file with probabilities. A probability belongs to the second class in sorted order.
If your column is the probability of the other one, say so: `--positive churned`. The report warns if the numbers point
the wrong way.

Two models in old files, tested on the same folds? Make a column with the loss of the first minus the loss of the second,
row by row, for example 1 for a wrong label and 0 for a right one. `cvtrace audit differences.csv --loss change` gives the
interval for the difference. If it omits zero, the models differ.

Commas, semicolons and tabs separate the columns. In files with semicolons or tabs, numbers may have a decimal comma.
Every row needs a fold, a true value and a prediction of the model that did not train on it. The command refuses files
with gaps, or with the rows of a single test set.

With several rounds of cross-validation the report has the interval from the
[differences between the rounds](#repeated-cross-validation), and nothing is left to train. Rounds with the same folds
and other seeds are averaged first; add `--own-seeds` if
[every fit had a seed of its own](#when-training-itself-is-random). With one round it has the usual interval, the
longest one that can be needed, and how much of it typical learners need. One round cannot show how much this learner
needs. If it can still be trained, two more models measure it:

```bash
cvtrace audit predictions.csv --plan next.csv        # which rows to train on, and which to predict
# train, save the predictions as extra1.csv with the columns row and y_pred
cvtrace audit predictions.csv --extra extra1.csv --plan next.csv
# train once more, save extra2.csv
cvtrace audit predictions.csv --extra extra1.csv extra2.csv
```

The rows of the second model depend on the predictions of the first. If only one model can be trained, add
`--extra-fits 1` to both calls. `--json` prints the report for programs. In Python, `audit(...)` takes a path, a data
frame or a dictionary of columns. The [example](../examples/audit_old_predictions.py) does all steps.

## How it works

1. Cross-validation gives every row one loss, from the model that did not see it. The score is their average.
2. The variance of this average has two parts, (D + C) / n. D is the variance of the losses within a fold. The usual
   error bar has only D.
3. C is the covariance between folds. A row that is hard to predict raises its own loss, and as a training row it also
   moves the losses in the other folds.
4. C can be written with the changes of the losses when single training rows are left out. For ridge, nearest neighbours,
   forests and others these changes follow from the fitted models.
5. Otherwise two models are trained. The first leaves out random rows of one fold, and its losses show where the
   predictions react. The second leaves out the rows that this reaction points to. The product of both changes
   estimates C without a systematic error in large samples.
6. The noise of this estimate enters the interval through Student's t with the degrees of freedom that the reading
   leaves.
7. With as many rounds of cross-validation as folds, C is measured without any further model. Two rows that are tested in
   one fold do not train each other's models, in another round they do. A two-way table, one round by the other, shows the
   difference: without C, the averages of its cells would vary just as the rows within the cells let expect.
8. With fewer rounds, or one more model that holds out a new fold, only the size of the changes is measured: two models
   that differ in some training rows are compared on rows that neither has seen. C is a sum of products of two such
   changes, so their size limits it.
9. For any learner that treats its training rows alike, C is at most 1.69 D for five folds. With extra fits the interval
   therefore never gets longer than 1.64 times the usual one, the square root of 1 + 1.69. For random folds this holds
   for every learner. An interval by formula has no such limit. On small data it can be a little longer, because
   Student's t there also allows for the noise in the variance itself.

The statements with their conditions are in [MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md).

## Questions

**Why is my interval exactly 1.64 times the usual one?** A few rows change your model erratically, as with trees on small
data, and two extra fits cannot tell how much of the factor is needed. `extra_fits=1` often gives a shorter one. More
rows, a smooth score such as the log loss, or a model with a formula help too. `extra_fits=0` gives the same interval
without the extra time.

**Why does the score differ slightly from `cross_val_score(...).mean()`?** The folds are shuffled here, the rows beyond
folds of equal size are not scored, and R squared has one denominator for all folds instead of one per fold.
`cross_val_score(model, X, y, cv=result.splits())` gives `result.fold_scores`.

**Can I use my own folds?** Yes, as pairs, labels or a splitter. The bound of 1.64 is meant for folds that were made at
random, or for learners that ignore the order of the rows. If your folds are blocks of an ordered file and the
learner depends on the order, shuffle first.

**Is it worth to repeat the cross-validation?** If you can afford it, yes. Five rounds of five folds are 25 fits instead
of seven, and enough to measure what the usual bar leaves out. In the [tables](#how-often-it-contains-the-truth) for 200
rows ten rounds gave by far the shortest intervals of all ways that train again, and the score depends less on the folds.
If you have repeated it already, use [all rounds](#repeated-cross-validation).

**Five folds or ten?** Ten folds are closer to the final model and cost twice as much. The longest interval is 1.64 times
the usual one for five folds and 2.1 times for ten, so without a formula five folds give shorter intervals.

**A model tuned by grid search?** `cross_val_ci(GridSearchCV(...), X, y)` tunes in every fold, and the interval is
about the whole procedure. To report the winner of a finished grid, see `select_winner` in the [research
guide](RESEARCH_GUIDE.md#which-function-for-which-question).

**Time series?** Rows that depend on their neighbours need blocks. See `block_units` in the
[research guide](RESEARCH_GUIDE.md#before-you-rely-on-an-interval).

**A network?** For PyTorch and Hugging Face see [DEEP_LEARNING.md](DEEP_LEARNING.md). `cvtrace.torch.cross_val_ci` takes a
training function and the number of rows, where `cvtrace.cross_val_ci` takes a model, `X` and `y`. There is also a way
without any refit.
