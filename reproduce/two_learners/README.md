# Two learners, one more fit of each

How often does an interval for the difference of two learners contain the true difference, how often does it name the
better learner, and how long is it? These programs compute the tables of this comparison from stored runs.

```bash
python -m reproduce.two_learners                               # small runs made now, 10 seconds, no download
python -m reproduce.two_learners --data-dir DIR                # the stored runs, 2 seconds
python -m reproduce.two_learners --data-dir DIR --check OLD    # and compare every cell with the tables in OLD
```

Both ways use the same code and print the same four tables. `--smoke`, the default, first makes a small archive in a
temporary directory: the simulated settings below with 200 data sets each, 20 for repeated and nested cross-validation,
and 20 samples from two tables that come with scikit-learn. Its shares are off by several points.
`--replicates 20000 --jobs 16` makes it larger.

## Intervals

`N` rows are scored in `K` folds, and `d` is the difference of the two losses of a row. `D` is the variance of `d`
within a fold, `K G` the reading of the new fold, see
[`onefit_bar`](../../docs/API_REFERENCE.md#onefit_bar-two-learners-one-more-fit-of-each). A fit counts once per learner.

| Name in the tables | Centre and half length | Fits |
|---|---|---|
| `conventional` | mean of `d`; `1.96 sqrt(D / N)` | `K` |
| `one more fit` | mean of `d`; `2.05 sqrt((D + K G) / N)`, as `cvtrace.onefit_bar` | `K + 1` |
| `envelope read-out` | the same fits, as `cvtrace.onefit_bar(..., method="envelope")` | `K + 1` |
| `fixed inflation` | the conventional one times `sqrt(1 + K / (K - 1))` | `K` |
| `guaranteed inflation` | the conventional one times 1.639 for five folds and 2.123 for ten | `K` |
| `two intervals`, `10 x 10, corrected t`, `nested` | see [five_intervals.md](../five_intervals.md) | 10; 100; 1,375 with 25 splits, 11,400 with 200 |

The last row was computed on other data sets, drawn earlier. The column `draws` tells `fresh` from `earlier`. The first
three intervals were fixed before the results of the fresh data sets were read.

## Settings

- **Simulated.** The data and the learners of [five_intervals.md](../five_intervals.md): 1,000 rows, ten folds, 200,000
  data sets for every setting. In a *near tie* the penalties of the two versions are `sqrt(n)` and `sqrt(n) + 1`.
  *Separated* versions have `sqrt(n)` and `31 sqrt(n)`.
- **Two kinds of learners.** Logistic regression against LightGBM with 60 trees, on 300 samples of 2,000 rows from Higgs
  (OpenML 23512, 98,050 rows), ten folds, by the Brier score and by the 0-1 error.
- **Added features.** The same learner without and with five more features, five and ten folds, on 300 samples of 2,000
  rows from 200,000 rows of each of eight tables: MSLR, Rossmann, FPS, SF Police, Porto Seguro and hls4ml (OpenML 45579,
  45647, 42737, 42732, 42742, 42468), SUSY and HEPMASS (UCI 279, 347). The learners are a linear model with penalty 1,
  one with a penalty chosen among 1, 10, ..., 10,000 on a fifth of the training rows, and LightGBM. The score is the
  Brier score for two classes and the squared error for numbers. The five features are `sqrt(1 - t) x + sqrt(t) noise`,
  once with `t = 0` and once with the `t` for which a pilot on other samples found the difference closest to zero.
- **Public benchmark.** 18 kinds of data, samples of 500, 1,000 and 5,000 rows, and four learners: linear, ridge,
  decision tree and random forest. It is that of H. Schulz-Kümpel et al.,
  [Constructing Confidence Intervals for "the" Generalization Error](https://openreview.net/forum?id=x7kCj9OU2c), 2025.
  There are 500 samples for every setting, and 200 or 225 for the differences of two learners. Three kinds of data are
  left out, as by its authors, and in the table for one learner the linear models on `adult`, where the published
  logistic regressions diverged.

## Definitions

- **Target.** The mean, over the `K` pairs of fold models, of the difference of their risks. It is computed exactly for
  simulated data, and measured on all rows that were not drawn for a table. In the benchmark for one learner it is the
  risk of the model trained on all rows of the sample, as there.
- **`coverage`, `error`.** Percent of the runs whose interval contains the target, and its standard error. For several
  tables together a table counts as one draw.
- **`right`, `wrong`, `undecided`.** The interval lies on the same side of zero as the target, on the other side, or
  contains zero, in percent of the runs.
- **`length`, `ideal`.** The mean half length divided by that of the conventional interval in the same runs, and by 1.96
  standard deviations of the estimate minus the target.
- **`sign settled`.** One of the two is better in every run, by more than two standard errors of the measured target.
  The other settings with added features are `near zero`.
- **`above`, `not above`, `open`.** Settings in which the share of missed targets is above 5% by two standard errors,
  below it by as much, or neither. For the pairs of the benchmark the standard error is that of a share of 5%.
- **Benchmark.** `classes` and `numbers` count the settings with a coverage of at least 95% minus two standard errors,
  93.05%. `corrected` counts those with a numerical outcome again, after a correction of the target for the error of the
  hold-out set. `length` is relative to the conventional interval with ten folds, median over the settings.

## Output

`results/two_learners/` (`--out` changes `results`):

| File | Rows |
|---|---|
| `settings.csv` | every setting and interval: the runs, and how many are right, wrong, undecided and missed; `lead`, the mean target in standard deviations of the estimate minus the target |
| `comparison.csv` | the first printed table |
| `over_5_percent.csv` | the second printed table |
| `added_features_by_learner.csv`, `added_features_by_data.csv` | the 96 settings with added features, by learner and folds, by table and learner |
| `benchmark_settings.csv`, `benchmark.csv` | one learner: every setting, and the third printed table |
| `benchmark_pair_settings.csv`, `benchmark_pairs.csv` | differences of two learners: every setting, and the last printed table |

`--check OLD` compares every number with the tables in the directory `OLD`, to one part in a billion. It lists the
differences, and the exit code is 1 if there are any.

## Stored runs

The archive is not part of this repository. It has five files, 60 MB. A table is left out if its file is missing.

| File | Runs | Numbers stored for every run |
|---|---|---|
| `fresh_draws.npz` | 1,029,400 in 103 settings | `estimate`, the mean of `d`; `target` and its standard error `target_error`; `within`, `D`; `reading`, `K G` |
| `earlier_draws.npz` | 190,600 in 7 settings | `estimate`, `target`, `within`; `within_a` and `within_b`, `D` of each learner; `round_mean` and `round_variance` of the 100 fold means in ten rounds; `mean`, `spread`, `mse` and `cv` of nested cross-validation with 25 and with 200 splits, for 20,000 runs of a simulated setting and, with 25 splits, for Higgs |
| `benchmark_single.npz` | 108,000 in 216 settings | `estimate`, `within`, `reading`; `fold_target`, the mean risk of the fold models; `centre` and `half` of the interval with one more fit; `small_sample`, whether it is the one for few errors; each for five and for ten folds; `target` |
| `benchmark_pairs.npz` | 67,500 in 324 settings | the same for differences, with the `target` of the fold models |
| `benchmark_published.csv` | none | coverage and median length of eight methods in twelve versions, from the results that the benchmark publishes |

The arrays `part`, `data`, `learner`, `detail`, `folds` and `rows` describe the settings, and `setting` is the number of
the setting of a run. `archive.load` in this directory reads a file, and the functions in `intervals.py` take the arrays
as they are:

```python
from reproduce.two_learners import archive, intervals

for setting, runs in archive.load("DIR/fresh_draws.npz"):
    half = intervals.around_the_mean(runs["within"], runs["reading"], setting["rows"], setting["folds"])
```

`collect.py` made the archive from the files of the original runs, 2.5 GB.
