# Tutorials

Five workflows, each from a question to a verdict, and each with a known answer to check the verdict against. A workflow is
one file that runs in seconds, needs no download and leaves no file behind.

| Script | You have | You ask |
|---|---|---|
| [01_feature_engineering_decision.py](01_feature_engineering_decision.py) | a pipeline, and new columns that lower its error a little | Do the columns help, or were the folds kind to them? |
| [02_external_pytorch_or_llm_logs.py](02_external_pytorch_or_llm_logs.py) | log files of your own training loop, one loss per example | Which recipe is better? |
| [03_when_zero_extra_fit_suffices.py](03_when_zero_extra_fit_suffices.py) | a finished comparison | Is one more fit needed at all? |
| [04_hyperparameter_tuning_winners_curse.py](04_hyperparameter_tuning_winners_curse.py) | the best of twenty settings | Is it better than the baseline, or only the luckiest? |
| [05_pandas_summary_report.py](05_pandas_summary_report.py) | a baseline and seven candidates | One table for a report: who is ahead, how sure is it, what did it cost? |

## Run them

From a checkout, in an environment in which `cvtrace` is installed (`pip install .`):

```bash
python tutorials/01_feature_engineering_decision.py           # prints its tables
python tutorials/01_feature_engineering_decision.py --test    # and checks its own statements
for f in tutorials/0*.py; do python "$f" --test; done         # all five
```

With `--test` the last line is `all checks passed` and the exit code is 0. A statement that does not hold ends the script
with an `AssertionError` and the exit code 1.

## What they need

| Script | Packages besides `cvtrace` and what it installs | Data | Time |
|---|---|---|---|
| 01 | none | diabetes table of scikit-learn, and simulated rows | 11 s |
| 02 | none; PyTorch is not needed | digits of scikit-learn | 2 s |
| 03 | none | breast cancer and iris tables of scikit-learn, and simulated rows | 11 s |
| 04 | none | simulated rows | 11 s |
| 05 | pandas (`pip install pandas`) | digits of scikit-learn | 3 s |

The times are for one core and all five at the same time. Without pandas, 05 prints one line that starts with `skipped:`,
computes nothing, and ends with the exit code 0. A skipped workflow is not a checked one: count the lines
`all checks passed`, five with pandas and four without.

## What you should see

Python 3.12, NumPy 2.5.5, SciPy 1.18.1 and scikit-learn 1.10.0 printed these lines. With other versions the last digits
can differ.

**01.** The six blood values help. For the 45 products the error bar contains zero.

```text
six blood values, added to four columns    +626   +/- 274   +/- 585   +/- 300   keep them
45 products, added to all ten columns      -190   +/- 256   +/- 545   +/- 397   undecided
```

Then two sets of 80 simulated projects. In the one without a true gain, the usual bar contains the truth in 80% and the bar
from one more fit in 96%.

**02.** One more run settles the first question and not the second, which could have been known without it.

```text
decay         +0.023      +/-0.015     +/-0.025      +/-0.020        +0.034         base is better
wide          +0.010      +/-0.014     +/-0.022      +/-0.031        +0.004         undecided
```

**03.** Four comparisons, four different answers. Only the third may gain from one more fit.

```text
cancer, logistic over tree   +0.048  +/-0.022  +/-0.047     +/-0.037    28:4    decided
cancer, Bayes over tree      +0.010  +/-0.021  +/-0.045     +/-0.036    17:12   too close
cancer, logistic over Bayes  +0.038  +/-0.021  +/-0.044     +/-0.022    24:5    one more fit
iris, SVM over tree          +0.027  +/-0.026  +/-0.871     +/-0.103     4:0    count the rows
```

Then two simulated worlds. In the first, the bar without an extra fit names the better model more often (74%) than the bar
from one more fit (42%). In the second it is the other way round (21% and 56%).

**04.** With nothing to find, the best of twenty settings is ahead of the baseline all the same.

```text
called better by the usual bar                        35%             100%
... by the bar from one more fit                      14%             100%
... by that bar for the best of twenty                 0%              96%
```

**05.** One line for each of the seven candidates, and the number of fits.

```text
80 fits for the folds of 8 models, 5 more where they could change a verdict
on 1297 other digits: raw direction right for 7 of 7, interval contains the lead for 7
```

## Before you rely on one

- The intervals are about the models of the folds: the average difference of the `K` pairs on new rows. See the conditions
  of [`onefit_bar`](../docs/API_REFERENCE.md#onefit_bar-two-learners-one-more-fit-of-each).
- In 03 and 05 a look at the losses decides who gets one more fit. The guarantees of the two bars hold for a rule that was
  fixed before the losses were seen. They do not carry over to this choice by themselves; the simulations in 03 and the
  other digits in 05 check it for these data only.
- With a separate test set you need none of this. Score both models on it.
