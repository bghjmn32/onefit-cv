# Interface

Inputs, options and return values. The statistical statements are in
[MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md), rounding and overflow in
[NUMERICAL_CONTRACTS.md](NUMERICAL_CONTRACTS.md).

Confidence intervals for K-fold cross-validation that account for the dependence between folds.

| You want | Function | Described in |
|---|---|---|
| an interval for the difference of two learners, from one more fit of each | `onefit_bar(model_a, model_b, X, y, cv=10)` | [this page](#onefit_bar-two-learners-one-more-fit-of-each), and an example on the [front page](../README.md) |
| the same, if your own code trains the models: the rows of the new fold, then the interval | `planned_fold(fold)`, `onefit_from_losses(...)` | [this page](#onefit_from_losses-the-same-interval-from-losses-and-which-learner-it-favours) |
| the same difference without that fit, an interval for one learner, a test against chance, old predictions | the front layer below | [user guide](USER_GUIDE.md) |
| an interval from repeated cross-validation, or from any set of splits | `swap_bar(losses, folds)` | [this page](#swap_bar-repeated-cross-validation-or-one-more-fold) |

The rest of this page describes the functions of the research layer. The front layer chooses among them. Its docstrings
have the details:

```python
cross_val_ci(model, X, y, cv=5, scoring=None, groups=None, extra_fits="auto", level=0.95, random_state=0, n_jobs=None,
             params=None)
compare(model_a, model_b, X, y, ...)           # the same options, a paired difference and its p-value
test_against_chance(model, X, y, ...)          # one-sided test of no signal, without extra fits
audit(table, fold=None, truth=None, pred=None, proba=None, loss=None, group=None, metric=None, positive=None, extra=(),
      ...)
selfcheck(seconds=20)
supported_scores()                             # names for scoring=
```

The results are immutable objects of the classes `CrossValCI`, `Comparison`, `ChanceTest`, `AuditReport` and `SelfCheck`. Each
prints a summary in words and has `to_dict()`. `warnings` are reasons not to rely on it, `notes` are remarks. `AuditReport.next_fit` is a `NextFit`: the rows for the next model to train.

| Front layer | Uses |
|---|---|
| ridge, least squares, kernel ridge, neighbours, forests, bagging | the deletion formulas and the estimator of `cv_trace` |
| any other learner, two extra fits | `echo_bar` with `limit=1 + mu_bound(K, b)` |
| repeated cross-validation, or one extra fit (`extra_fits=1` or `"seed"`) | `swap_bar`, and `planned_fold` for the new fold |
| AUC, F1 and other scores of a whole fold | `metric_bar` with the same limit |
| `groups=` | `group_units`, `unit_losses`, `unit_fit` |
| accuracy of two models | also `paired_score_interval` |
| almost no errors | `ZeroBridge` |

## Installation

```bash
pip install .                         # the package: numpy, scipy, scikit-learn
pip install ".[benchmarks,test]"      # dependencies for benchmarks and tests
pip install ".[torch]"                # optional PyTorch trajectory and paired comparisons
```

Python 3.10 or later is required. Run the tests and benchmark commands from a source checkout.
Only the library under `src` is installed. The `benchmarks` extra installs dependencies for
the scripts in the checkout.

## `cv_trace`

```python
import cvtrace as cv
from sklearn.datasets import make_regression
X, y = make_regression(200, 50, noise=30.0, random_state=0)
result = cv.cv_trace(cv.Ridge(lam=0.1), X, y, K=5)
print(result.estimate, result.interval(level=0.95), result.instability)
```

`result.interval()` is a 95% interval for the average risk of the K fitted models on new data.
`result.instability` is the ratio |C|/D: how large the cross-fold term is relative to the part that
the usual standard error sees.

Pass a cloneable scikit-learn estimator or a function `fit(X, y) -> predict`. Each fit needs
an independent predictor. If constructor parameters share mutable state, preserve those ties
in `__sklearn_clone__` or rebuild them inside the function. `BlackBox` checks the public
constructor parameters, public state and slots recursively. It checks container structure,
shared NumPy storage and mutable aliases along every path, including repeated immutable
containers and unordered collections. Learned estimator attributes ending in an underscore
are excluded from the parameter comparison. It checks for reuse across all live weak-referenceable clones
and the 64 most recent clones that lack weak-reference support. Enum members must have
immutable values and attributes. It supplies private writable arrays for fitting, prediction and loss
evaluation, including a copy of the predictions. Callbacks and their external state
are reused. You remain responsible for hidden state and aliases in native extensions.

### Inputs

The sample counts of `X` and `y` must match and be positive. Scalar-response native
learners need `y.shape == (n,)`. Ridge, kernel ridge and nearest-neighbour regression
also accept `(n, outputs)` with at least one output. For numeric predictions
`loss="brier"` requires 0/1 targets. Classifiers returning class probabilities use their
class labels to build indicators.

Named losses take a response of shape `(n,)`, except for the native learners with several outputs listed
above. If the parameters of an estimator hold overlapping views of one array, a clone must keep the
overlap; otherwise an error is raised. Rebuild the views in `__sklearn_clone__` in that case.

Passing `loss=None` selects the learner's default loss. Any supplied callable is a custom loss.
With `bootstrap=True`, `RandomForest*`, `ExtraTrees*` and `Bagging*` use out-of-bag
deletion with zero extra fits by default for `squared`, `zero_one` and, for classifiers,
`brier`. Other losses, including `log_loss` and custom callables, route through
`BlackBox`, which refits after deleting sampled training points.

```python
import numpy as np
from sklearn.ensemble import RandomForestClassifier
from sklearn.neural_network import MLPRegressor

labels = np.where(y > 0, 1, -1)
forest = cv.cv_trace(RandomForestClassifier(300, random_state=0), X, labels)   # 5 fits, 0 extra
network = cv.cv_trace(MLPRegressor(hidden_layer_sizes=(8,), max_iter=50, random_state=0), X, y, m=2)  # 5 + 40
print(forest.n_base_fits, forest.n_extra_fits, network.n_base_fits, network.n_extra_fits)
```

### Losses of classifiers

**Losses of classifiers.** Every scikit-learn classifier, forest or not, is scored in the same way.
The default loss is the Brier score on the 0/1 scale, Σ_c (p_c − 1{y = c})² / 2, which for two classes
is (p − y)² with y in {0, 1}, however the labels are coded.
Probability columns follow the estimator's `classes_` order. For `loss="log_loss"` the
wrapped classifier uses the negative log of the true class probability, with a floor
of float64 machine epsilon for tiny or zero probabilities, including unseen labels.
Native `Logistic(loss="log_loss")` evaluates the exact logistic log-loss without a probability floor.
`loss="zero_one"` is the
misclassification indicator. A classifier without `predict_proba` puts all mass on its predicted
label, and members of a bagging ensemble without it vote. `paired_cv_test` and `select_winner` stop
when the learners report different losses. For example, squared error of a regression on labels in
{−1, 1} is four times a Brier score; code the labels {0, 1} to compare the two. A loss function of
your own must return one value per observation. A custom `Model` with neither a named `loss` nor
a `loss_scale(y)` override reports an unknown scale, as does a callable `BlackBox` loss.
For custom losses with no scale name,
check compatibility and explicitly pass `allow_custom_loss_mismatch=True` or implement
`Model.loss_scale`. Manual tables without loss metadata are assumed to share a scale.
Squared error with 0/1 targets is Brier-scaled, but is a bounded probability score only
when predictions lie in [0, 1].

Native logistic and neural classifiers use the nonpositive-margin convention for
`zero_one`. A score of zero counts as an error for either label (`margin <= 0`).
Wrapped classifiers and nearest neighbours score the class chosen after tie-breaking.

### Counting fits

Every result separates the fits that cross-validation needs anyway (`n_base_fits`: K for one learner,
2K for a paired difference) from the refits made only to estimate the variance (`n_extra_fits`);
`n_fits` is their sum. Folds are contiguous unless `seed` is given; pass a seed when the rows are
ordered. `zero_retrain` means that `n_extra_fits` is zero. For a table supplied via
`CVTraceResult.from_table`, both counts default to zero. Pass the counts explicitly to
record the fits used to construct the table.

### Inference options

Both `cv_trace` and `paired_cv_test` check `clip`, `loss_bounds`, `finite_holdout` and
`holdout_losses` before training. On `cv_trace` these options supply inference defaults.
A supplied holdout size must be a positive integer. Holdout losses have shape `(m,)` or
`(K, m)` with m ≥ 2 and must agree with any supplied size. Passing either holdout option
to the result replaces both holdout defaults.

### Very large folds

`C` is summed exactly. For many learners, among them `Logistic`, the sums use Python integers of arbitrary
size. Time and memory grow with b², the square of the number of rows per fold. See
[Cost of exact sums](NUMERICAL_CONTRACTS.md#cost-of-exact-sums) for measurements before running folds with
several thousand rows.

### Exact comparison by refitting

`cv_trace(..., method="refit")` deletes every point and refits, which is the reference that the
formulas can be compared with on small data.

### Kernel ridge with a precomputed Gram matrix

For a fixed precomputed Gram matrix, pass row indices as features and use a callable
to retrieve the block for each pair of index sets. For example, with the quickstart data:

```python
gram = X @ X.T
indices = np.arange(len(y))[:, None]

def kernel_block(a, b):
    return gram[np.ix_(a[:, 0], b[:, 0])]

kernel_result = cv.cv_trace(cv.KernelRidge(kernel_block, lam=0.1), indices, y, K=5)
```

## Two learners, and the winner of a grid

Compare two learners on the same folds, or report the winner of a grid search:

```python
test = cv.paired_cv_test(cv.Ridge(0.1), cv.Ridge(1.0), X, y)
print(test.difference, test.interval, test.p_value)

grid = cv.select_winner([cv.cv_trace(cv.Ridge(v), X, y) for v in (0.01, 0.1, 1.0)])
print(grid.winner, grid.interval())   # interval corrected for the selection
```

## `cvtrace.torch`: training scripts for PyTorch and Hugging Face

`cross_val_ci(train_fn, n, cv=5, extra_fits=2, ...)`, `DropRows`, `masked_sampler`, `refit_noise`, `trainer_fit` and `StreamingProbe` are described in
[DEEP_LEARNING.md](DEEP_LEARNING.md). The module needs the `torch` extra, and `import cvtrace` does not load it. Its
`cross_val_ci` takes a training function and the number of rows. `cvtrace.cross_val_ci` takes a model, `X` and `y`.

## `cvtrace.cvprobe`: PyTorch trajectories and paired records

For larger or multi-layer models, use `from cvtrace import cvprobe` with the optional
`torch` extra. `cvprobe.CVProbe` trains K models and propagates several deletions together
using shared forward and reverse passes. Supply repeatable training steps and a twice
differentiable, per-row loss. Keep the training loss connected to the parameters.
Scores may define a surrogate derivative, as in `zero_one`, provided forward and reverse
derivatives agree. The sampled checks can miss non-smooth points and detached paths.
Give each parameter independent storage and keep `X` and `y` unchanged. The probe checks
reported storage ranges for parameters and PyTorch version counters for data. Aliased
storage mapped at different addresses can escape these checks. Do not write through
tensor `.data` aliases, other aliases with independent version counters, NumPy or
native code. Such writes can bypass the version checks. See
[the mini-batch example](../benchmarks/cvprobe_example.py). For two probes on the same ordered
rows and folds, `cvprobe.PairedProbe(a, b).run()` estimates the risk of a minus that of b.

To compare runs made separately, use `rec_a = a.record(seed=2027)` and
`rec_b = b.record(seed=2027)`, then `cvprobe.compare(rec_a, rec_b)`. Use the same public
seed, fold count K, sources per fold h, mode and round count. Rows are recognised by the bytes of
`y` and `X`; if the two procedures use different features of the same rows, pass matching unique
row identifiers via `rows=` to both. Each record stores n held-out losses, metadata, the
self-check and **2 K (K-1) h scalars per round** (`mode="pairs"`, the default), or 2 K h with
`mode="pooled"`, which is cheaper and more biased. By default `run()` makes three diagnostic
refits per learner and `record()` makes up to four. For positive `check`, a record uses
`check` shared draws plus up to `check` distinct influential rows from the 64 retained
entries. Set `check=0` to skip diagnostics requiring refits.

`compare` validates every record, including a single one. The row digest is
`meta["rows"]` and fold size is derived from `n / K`. Paired records must match on every
metadata field, including the digest of the sources and signs. The format checks structure
and digest compatibility. It provides no cryptographic provenance. Unavailable diagnostics
use `None`. Regenerate saved records containing NaN or infinity before comparing them.

#### Record formats 2 and 3

A record is a dictionary that `torch.save` stores. A `CVProbe` writes format 2, for one procedure. A
`PairedProbe` writes format 3, which keeps the two procedures apart along a first axis of length two, because
their difference may not be representable in floating point. `compare` reads both and computes the difference
exactly. Paired records saved before format 3 have to be made again.

| Key | Format 2 | Format 3 |
|---|---|---|
| `meta` | `format` = 2, `n`, `K`, `h`, `rounds`, `seed`, `mode`, `rows`, `design` | the same keys, `format` = 3 |
| `loss` | `(n,)`, held-out losses, fold after fold | `(2, n)`: first and second procedure |
| `alpha`, `beta` | `(rounds, K (K-1) h)`, or `(rounds, K h)` with `mode="pooled"`: readings of the forward and the reverse passes | the same with a first axis of length 2 |
| `check_linear`, `check_true` | `(check, b)`, centred loss changes of the shared draws, linearised and refitted | the same, for the difference |
| `learner` | `exchangeable`, `symmetric`, `agreement`, `adjoint`, `growth`, `near_zero`, `base_fits`, `refits`, `rounding` | the same; `base_fits` = 2K |

`meta["rows"]` is the digest of the rows and `meta["design"]` that of the sources and signs. `compare(record)`
gives the interval of one record: the risk of a procedure in format 2, the difference of two in format 3.
`compare(a, b)` takes two records with equal metadata, apart from the format number.

**Memory.** By default the parameters of all steps are kept, `K * steps` copies. `store_every=r` keeps every
r-th step and recomputes the others. `store_updates=True`, together with `store_every=r`, stores the parameter
updates between two kept steps in the next narrower precision. The forward pass is then unchanged and the
reverse pass is approximate, so keep r within a few dozen. A custom `Optimizer` supports it if it defines
`adjoint` or `rewind`.

**Optimisers.** `sgd` and `adam` follow the PyTorch updates. `adam` differentiates a smoothed version of its step.
`theorem_adamw` puts the damping under the root, so that training and both passes use one smooth formula. Its
trained model differs from that of `torch.optim.AdamW`.

## `onefit_bar`: two learners, one more fit of each

```python
from sklearn.datasets import load_diabetes
from sklearn.linear_model import Lasso, Ridge
from cvtrace import onefit_bar
X, y = load_diabetes(return_X_y=True)
bar = onefit_bar(Ridge(alpha=0.1), Lasso(alpha=0.1), X, y, cv=5)
print(bar)                                     # the difference, the interval and the verdict
print(bar.decision, bar["low"], bar["high"])   # "A", "B" or "undecided", and the numbers
```

```text
onefit_bar(
    model_a, model_b, X, y, cv=5, scoring=None, critical=2.05, random_state=0,
    n_jobs=None, shuffle_train_rows=True, method="bound",
)
```

1. `random_state` fixes `K` folds of one size and, before any loss is known, a new fold of the same size whose rows come
   evenly from the old ones (`planned_fold`). Up to `K - 1` rows that are left over train every model and are not scored.
2. Each learner is trained `K + 1` times: on the training sets of the `K` folds, and without the new fold.
3. `d` is the difference of the losses of a row under the two learners. `D` is the mean over the folds of its sample
   variance. `G` is the mean over the old folds of half the sample variance of the change of `d` between the old and the
   new model, on the rows that both held out.
4. The interval is `estimate ± critical * sqrt((D + K G) / N)` for `N` scored rows. Nothing is cut off.

| Argument | Meaning |
|---|---|
| `model_a`, `model_b` | learners as in `compare`: estimators of scikit-learn, or functions `fit(X, y)` that return a fitted model or its `predict` |
| `cv` | the number of folds `K`. The folds are not drawn class by class. For folds of your own train the models and use `onefit_from_losses` |
| `scoring` | a score that is a mean over rows. Default: the accuracy for classes, the negative squared error for numbers. `compare` takes R squared for numbers, which is not a mean over rows |
| `critical` | the critical value. It takes the place of a `level`: 2.05 was found for 95% only |
| `random_state` | seed for the folds, the new fold, the order of the training rows and, if they leave it open, the learners. All `K + 1` fits of a learner get the same one |
| `n_jobs` | processes. All fits can run at the same time |
| `shuffle_train_rows` | hand the training rows to every fit in a new random order, the same for both learners |
| `method` | `"bound"`: step 4 as above. `"envelope"`: `D (1 + swap_envelope(1 - G / D, K, b))` takes the place of `D + K G`, with `b` rows in a fold and [`swap_envelope`](#swap_bar-repeated-cross-validation-or-one-more-fold) from `cvtrace.swap`, which is `"curve"` in the table there. The number of rows must be a multiple of `K**2`, twice that or more |

The result is a `OneFitResult`, a dictionary with the keys `estimate` (A minus B), `low`, `high`, `half`, `within` (`D`),
`reading` (`K G`), `critical`, `extra_fits` (over both learners) and `balanced`. Besides:

| Attribute | Content |
|---|---|
| `bar.decision` | `"A"` or `"B"` if the whole interval lies on the side of this learner, otherwise `"undecided"`. For a loss, such as `scoring="brier_score"`, the lower one is the better one |
| `bar.better` | the same, with `None` in place of `"undecided"`, as in the result of `compare` |
| `bar.low`, `bar.half`, … | every key is an attribute too |

`str(bar)` is the difference, the interval and the verdict in one line.

If the number of rows is not a multiple of `K**2`, or not at least twice that, `balanced` is false: the new fold shares more
rows with some old folds than with others, or rows are left over that train every model. The reading weights the old folds by
the numbers of shared rows. The paper takes weight 1 for every cell when `K` divides `n` and `n >= 2 K**2`; the size weights
here satisfy the same variance condition when cell sizes differ, and leftover rows train every model so the bound holds
conditionally on those rows. The docstring states the conditions behind the interval.

**Numbers of rows.** What the call does depends on the number of rows `n` and on `K` only. A fold has `b = n // K` rows,
`N = K b` rows are scored, and the `n - N` rows left over train every model:

| Rows in a fold | What `onefit_bar` does | `balanced` | `D` plus the reading is on average not below `N` times the variance | The statement about coverage in large samples |
|---|---|---|---|---|
| `b < 2`; leaving out one row at a time is `K = n` | error, before any fit | | | |
| `b = 2` or `3` | error, before any fit: a new fold needs four rows | | | |
| `4 ≤ b < 2 K` | an interval. The new fold takes two rows or more from each of `b // 2` old folds and none from the others. An example is `n = 100` with `K = 10`: two rows from each of five old folds | false | yes | needs equal cells, so it does not apply |
| `b ≥ 2 K`, and `K` does not divide `b` or rows are left over | an interval. The new fold takes rows from every old one; the numbers differ by one, or rows are left over | false | yes | needs equal cells and no row left over, so it does not apply |
| `b ≥ 2 K`, `K` divides `b`, no row is left over: `n` is `2 K**2`, `3 K**2`, … | an interval. The new fold takes `b / K` rows from every old one. `method="envelope"` is possible for these numbers only | true | yes | under the conditions in the docstring |

The fourth column takes the conditions of the docstring: independent rows, folds and new fold fixed in advance, not class by
class, and a learner that does not care about the order of its training rows or gets them in a new random order in every fit.
It is about `method="bound"`.
[`tests/test_onefit_range.py`](../tests/test_onefit_range.py) checks the table: which numbers of rows give an interval, where
the new fold takes its rows from, and the mean over all data sets for learners that add up products of training rows.

For models that are trained elsewhere, `planned_fold` names the rows of the new fold, and `onefit_from_losses` builds the
interval from the losses. `swap_bar(losses, folds, method="bound")` has the same variance and the critical value of its
`level`. `compare(model_a, model_b, X, y, extra_fits=1)` also trains one more model of each. For the same score its interval
is somewhat shorter: the critical value is 1.96 for 95%, and the variance is cut at the largest value that any learner can
need. What is said here about 2.05 does not hold for it.

## `onefit_from_losses`: the same interval from losses, and which learner it favours

```python
import numpy as np
from sklearn.datasets import load_diabetes
from sklearn.linear_model import Lasso, Ridge
from cvtrace import onefit_from_losses, planned_fold
X, y = load_diabetes(return_X_y=True)
X, y = X[:400], y[:400]
fold = np.random.default_rng(0).permutation(400) % 5
rows = planned_fold(fold)                      # before any model is trained
def losses(model, test):
    fitted = model.fit(np.delete(X, test, axis=0), np.delete(y, test))
    return (y[test] - fitted.predict(X[test])) ** 2
a, b = Ridge(alpha=0.1), Lasso(alpha=0.1)
old_a, old_b = np.zeros(400), np.zeros(400)
for k in range(5):
    test = np.flatnonzero(fold == k)
    old_a[test], old_b[test] = losses(a, test), losses(b, test)
bar = onefit_from_losses(old_a, old_b, fold, losses(a, rows), losses(b, rows), rows)
print(bar)
```

```text
onefit_from_losses(
    losses_a, losses_b, fold, new_losses_a, new_losses_b, new_rows,
    critical=2.05, method="bound",
)
```

| Argument | Meaning |
|---|---|
| `losses_a`, `losses_b` | loss of every row under each learner, from the model that was trained without the fold of the row. Lower is better; pass the negative of a score |
| `fold` | fold of every row, `0 .. K-1`, folds of one size, and `-1` for rows that train every model. The losses of these rows are not used |
| `new_losses_a`, `new_losses_b` | loss of the rows `new_rows`, in the same order, under the one more model of each learner |
| `new_rows` | numbers of the rows of the new fold: as many as a fold has, from two old folds or more, fixed before any loss is seen |
| `critical`, `method` | as in `onefit_bar`, with the same defaults |

The result is that of `onefit_bar`, and here `better` is a key as well.

| `better` | When |
|---|---|
| `"A"` | `high < 0`: the whole interval lies below zero |
| `"B"` | `low > 0`: the whole interval lies above zero |
| `None` | the interval contains zero, an end at zero included, or has width zero |

`estimate` is the mean loss of A minus that of B. In `onefit_bar` it is the difference of two scores, so the sign is the
opposite one; `better` and `decision` name the same learner in both. Folds of different sizes, a new fold of another size,
a new row that trains every model and a loss that is not finite are errors. The table of `onefit_bar` for the numbers of
rows holds here as well, for the new folds of `planned_fold`.

## `swap_bar`: repeated cross-validation, or one more fold

```python
import numpy as np
from sklearn.datasets import make_regression
from sklearn.linear_model import Lasso
from cvtrace import planned_fold, swap_bar
X, y = make_regression(200, 50, noise=30.0, random_state=0)
fold = np.random.default_rng(0).permutation(200) % 5
again = np.full(200, -1)                       # a second round with a single fold; -1: not held out
again[planned_fold(fold)] = 0
folds, losses = np.stack([fold, again]), np.zeros((2, 200))
for r in range(2):
    for k in range(folds[r].max() + 1):
        test = folds[r] == k
        losses[r, test] = (y[test] - Lasso().fit(X[~test], y[~test]).predict(X[test])) ** 2
bar = swap_bar(losses, folds)
print(bar["estimate"], bar["low"], bar["high"], bar["why"])
```

`swap_bar(losses, folds, level=0.95, limit=None, loss_bounds=None, method="auto", own_seeds=False)` trains nothing. The
two tables have the same shape. What a line of them stands for depends on the type of `folds`:

| `folds` | A line is | Entries | Which models count for the score |
|---|---|---|---|
| integers | a round of cross-validation | the fold of the row, or `-1` if no model of the round held it out, so that all of them were trained on it | those of the rounds in which every fold was held out. A round with fewer folds only helps to measure |
| booleans | a model | whether it was trained on the row. A row that it neither trained on nor scored has the loss `nan` | all, by the number of rows they scored |

Booleans cover every way of splitting, such as `ShuffleSplit`. All training sets need about one size. For a comparison
pass the differences of the losses of two learners that were tested on the same rows.

The variance of the score is a sum over pairs of models. Write `D` for the variance of the losses within the test rows
of a model, and `G` for half the variance of the change of the loss between two models over the rows that both were
tested on. A row that two models both test counts with `D - G`. What remains is the covariance of two rows that train
each other's models. There are three ways to it, and `method="auto"` takes one of the first two by the splits alone:

| `method` | What it does | Taken by `"auto"` |
|---|---|---|
| `"read"` | measures the covariance: rows that are tested together do not train each other's models, rows that are tested apart do. For rounds of folds this is a two-way analysis of variance for every two rounds | if rows are tested as often as there are folds or more: at least K rounds of K folds, or at least (n / size of the test sets)² random splits of equal size that train on all other rows. Two test sets must share a row or more on average |
| `"bound"` | takes the most that it can be, given how strongly the models react to their training rows | otherwise |
| `"curve"` | a shorter bound that assumes the most unfavourable learner for the reaction that was measured | never. Too short for the comparison of two models that differ in one or two parameters |

`method="envelope"` is `"curve"` for one kind of splits, and an error for all others: one round of `K` folds of `b` rows
and one new fold that takes `b / K` rows, two or more, from every one of them. The variance is
`D (1 + swap_envelope(1 - G / D, K, b)) / n`, where `cvtrace.swap.swap_envelope(alike, K, b)` is the curve as a
function. `"auto"` never takes it.

The result names the way in `method` and the reason in `why`. Taking the shorter one after looking at the losses would
not be safe.

**The bound.** Take two models that were trained on different rows and tested on some of the same, `P`. They share `c`
of their `L` training rows. Half the variance of the change of the loss over `P`, divided by `L - c`, shows how fast
the errors of two models become alike when they share more rows. That limits the covariance between any two models that
share `c` rows or fewer. The variance of the score is a sum over pairs of models, and every pair takes its own reading,
or the average of those that apply to it. For folds of one size, with one complete round, this is `(D + S) / n`, where
`S` is the mean reading times `L`. If all folds of `R` rounds overlap evenly, it is `(D + S (1 - 2/K (1 - 1/R))) / n`.
[MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md#the-reading-from-a-second-random-split) has the formula for
uneven folds and other splits.

**The reading.** For even rounds of folds the variance is `(D + K G / R + (1 - 1/R) (M - G)) / n`, where `M` is
`(K - 1)²` times the difference between half the mean square within the cells and half that of the interaction, and
zero if this is negative. A cell holds the rows that a fold of one round and a fold of the other have in common.
[MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md#as-many-rounds-as-folds) has the form for uneven cells, which
the function uses. Random splits are read with two rows at a time, and the interval takes a quantile of Student's t for
the noise.

Both are on average not below the variance of the score, for any learner that does not care about the order of its
training rows, or shuffles them anew in every fit, and for any number of rows. The reading can miss this by a share of
the order 1/n if the cells differ in size, as they do for random folds. For learners that no few rows change much, the
coverage in large samples is not below the nominal one with the bound, and with the reading at most by a term of the
order 1/R². Any single reading is noisy and can be too low.

**Runs with the same folds**, or the same training sets, differ by the seed only. Their losses are averaged before
anything else, and `K` rounds of `K` folds means `K` different ones. If nothing but the seed changes between any two
runs, one partition is left, and the method is `"bound"` with the largest covariance that any learner can have:
`(D + μ D) / n`, with `μ = mu_bound(K, b)`. With `own_seeds=True`, which says that every single fit had a seed of its
own, the variance `W` of a loss over seeds is measured where two runs held out a row in the same fold. For the average
of `T` runs `W / T` is subtracted wherever a change of the losses bounds a covariance: `D + μ max(D - W / T, 0)` for
one partition, `K max(G - W / T, 0) / R` for the folds of one round. The terms `D - G` and `M` stay as they are. It is
done if the number of rows with a second seed is at least 8 times the square of the factor in front of `W / T`: `μ` for
one partition, `K / R` for the reading, `(K - 1) R + 1` for the bound with `R` rounds. Otherwise nothing is subtracted,
and `why` names the number that is needed. A line of the tables with one fold and `-1` elsewhere is enough if this fold
is the same as in a complete run. Not subtracted for booleans, for a new fold, and for `method="curve"`.
[When it is wrong to say `own_seeds=True`](USER_GUIDE.md#when-training-itself-is-random).

`limit` cuts the variance at this value, in units of the usual one. `cross_val_ci`, `audit` and `cvtrace.torch` cut it
at the entry `limit` of the result, the largest value that any learner can need with these splits. `safe_half` is
always half the length by the uncut bound.

`planned_fold(fold, labels=None, seed=0)` draws the rows of a new fold across the others, evenly by class if `labels`
are given. All `K + 1` models can be trained at the same time.

The returned dictionary has the keys `estimate`, `low`, `high`, `half`, `safe_half`, `conventional_half`, `method`,
`why`, `ratio` (what the interval adds to `D`, in units of `D`), `noise_sd` (its standard error in large samples, not a
number for a bound), `df`, `size_ratio` (`S / D`, not a number for one partition), `limit`, `rounds` (all complete
runs), `seed_noise` (`W`, zero if nothing was subtracted), `more_rounds` and `branch`. `more_rounds` is a sentence: how
much shorter the interval would be after ten rounds, after `K` if that is more, or after twice as many as there are. It
is empty for one round, for booleans, for `method="bound"` or `"curve"` by request, for runs with several seeds, and if
the folds of two rounds share less than two rows on average.
[How far to trust it](USER_GUIDE.md#repeated-cross-validation).

## `metric_bar`: AUC, F1 and other scores of a whole fold

`metric_bar(fit, y, fold, metric="roc_auc", ...)` is `echo_bar` for the average of K fold scores. `fit(w)` returns the
scores of all rows, not their losses. `metric` is a name in `cvtrace.metrics.METRICS` or a `Metric`. The dictionary has the
keys of `echo_bar`, and `check` with the number of rows that carry the variance. The docstrings describe the options.

## `cvtrace.size.size_bar`: one refit without a few rows

```python
import numpy as np
from sklearn.datasets import make_regression
from sklearn.linear_model import Lasso
from cvtrace.size import planned_fit, size_bar
X, y = make_regression(200, 50, noise=30.0, random_state=0)
fold = np.random.default_rng(0).permutation(200) % 5

def fit(w):
    use = w > 0
    return (y - Lasso(alpha=1.0).fit(X[use], y[use]).predict(X)) ** 2

bar = size_bar(fit, fold, n_jobs=2)
print(bar["estimate"], bar["low"], bar["high"], bar["size_ratio"])
```

The same reading of `S` from a refit of one fold model without `h` rows, with a closed limit for each value of `S`.
`cross_val_ci` uses `swap_bar` instead, which needs no second fit with the same batches.

`planned_fit(fold, size=None, seed=0)` names the extra model before anything is trained: the fold `k`, the rows
that are left out of its training set, and the weights. All `K + 1` models can then be trained at the same time.
`size_bar(fit, fold, size=None, level=0.95, envelope=True, seed=0, loss_bounds=None, n_jobs=None)` takes the same
`fit(w)` as `echo_bar`, or the `K + 1` vectors of losses of finished jobs in the order of the folds, with the planned
model last.

The variance of the changes of the losses of fold `k`, times the number `L` of training rows and divided by the
number `h` of rows left out, reads `S`: the sum over training rows of the squared effect of one row on a held-out
loss. The covariance between folds is at most `kappa(S / D) D`, with `kappa = size_envelope(., K, b, h)`, and the
interval uses that limit. With `envelope=False` the variance is `D + S`. For a learner that ignores the order of its
training rows, and all folds trained with the same rule and seed, `D + S` is on average not below the variance of the
estimate, for any number of rows. A single reading of `S` is noisy and can be lower.

The returned dictionary has the keys `estimate`, `low`, `high`, `half`, `conventional_half`, `size_ratio` (`S / D`),
`ratio` (the limit used for `C / D`), `models`, `fold`, `left_out` and `branch`.

## `echo_bar`: any learner, two extra fits

For a procedure that can only be retrained: no gradients, checkpoints or deletion formula are needed.

```text
echo_bar(
    fit, fold, rounds=1, size=None, level=0.95, small_sample=True, seed=0, limit=None,
    loss_bounds=None,
)
```

`fit(w)` trains on the rows with `w[i] == 1` and returns the evaluation loss of that model at all n rows. It is
called K times for the cross-validation and at most `2 * rounds` times more. In each round a few rows of one
fold are removed; the rows whose loss changes most then determine which rows the second extra fit leaves out.
Keep the seed, the batches and the starting value equal in all calls, and refit everything that is learned from
data. `fold` holds the labels 0 to K-1, folds of one size.

| Argument | Meaning |
|---|---|
| `rounds` | readings of the covariance; each uses its own pair of folds while they last |
| `size` | expected number of rows removed at a time, by default `ceil(sqrt(n))`, at most half a fold |
| `small_sample` | Student's t with the degrees of freedom left by the noise of the readings; otherwise 1.96 |
| `limit` | cap on `(D + C) / D`: K by default. `1 + mu_bound(K, b)` gives shorter intervals; it holds if the rows were assigned to folds at random, or if training treats all rows alike |
| `loss_bounds` | known range `(lo, hi)` of the loss. A `fit` that returns booleans has the range (0, 1) without saying so. The numbers 0.0 and 1.0 do not declare a range, because a continuous loss can take them too |

The result is a dictionary:

| Key | Meaning |
|---|---|
| `estimate`, `low`, `high`, `half` | cross-validation estimate, interval, half its length |
| `conventional_half` | half-width without the covariance between folds |
| `ratio` | reading of `C / D` before truncation; it can be negative |
| `noise_sd` | standard error of `ratio`: below 0.6 the length is close to ideal, above 2 the reading is mostly noise |
| `df` | degrees of freedom |
| `models` | calls of `fit`, the K ordinary ones included |
| `branch` | `studentized`; `zero_bridge`, the certificate for a loss of known range that is rare or constant; or `undetermined` |

If every held-out row is right, or every row is wrong, the variance within folds is zero and so is the usual
width. With a known range the interval is then `[lo, lo + (hi - lo) u]` or `[hi - (hi - lo) u, hi]`, see
`ZeroBridge`. Without one, `branch` is `undetermined`, the width is zero and a `RuntimeWarning` says so. A round
that removes no row, or whose sampling weights are all zero, is skipped: its reading and its noise are 0. If
every round is skipped, the variance is that of the usual interval, D/n.

The interval covers the average risk of the K fold models. The reading is unbiased if deletions act additively
on the losses. See [`examples/05_blackbox_two_extra_fits.py`](../examples/05_blackbox_two_extra_fits.py).

## Groups and time blocks

For repeated observations, assign a fold to each independent group. For example, these
50 patients have one to three visits each. The model predicts the mean of the training
responses. The estimate gives every held-out visit equal weight.

```python
import numpy as np
from cvtrace import echo_bar, group_units, unit_fit

patient = np.repeat(np.arange(50), 1 + np.arange(50) % 3)
y = np.random.default_rng(42).normal(size=len(patient))
unit = group_units(patient)
fold = np.arange(50) % 5

def fit_rows(w):
    return (y - np.average(y, weights=w)) ** 2

fit = unit_fit(fit_rows, unit, fold)
result = echo_bar(fit, fold)
```

Use the same `fold` vector for both calls, with at least two units in each equal-sized fold.
`unit_fit` caches the K ordinary fits. With unequal sizes, `unit_losses` centers the group
totals using the overall held-out row mean. Any `loss_bounds` passed to `echo_bar` must hold
for the resulting unit losses, which can extend beyond the range of individual row losses.

For ordered observations, `block_units(N, m, gap=g)` keeps complete blocks of m rows and
labels the g rows between blocks and the incomplete tail with −1. Those rows get zero
training weight and do not enter the estimate. Alternatively, `block_units(N, m)` with
`unit_fit(fit_rows, unit, fold, gap=g)` retains all complete blocks for evaluation.
`row_weights` then excludes training rows within g positions of the held-out fold on
either side. See the [assumptions and tests](CLAIM_TO_CODE_MAP.md#8-groups-and-time-blocks).

## `paired_score_interval`: error rates that rest on few rows

```text
paired_score_interval(loss_a, loss_b=None, folds=None, cross=0.0, alpha=0.05, comparisons=1)
```

Returns `(low, high, info)` for the error rate of `a` minus that of `b`, or for the error rate of `a` alone. The
losses are 0 or 1, one per row, and `folds` (required) has one label per row. When two classifiers differ on a
handful of rows the usual interval is close to a point; two exact binomial limits keep this one from
collapsing. With many disagreements it is the usual interval.

- `cross` is the covariance between folds of the loss difference, for example `C` of a paired result. It is
  clipped to `[0, mu_bound(K, b) * within]`, and to the upper end if it is not finite. The default 0 leaves the
  covariance out.
- `comparisons` divides `alpha` (Bonferroni), for example 28 for all pairs of eight models.
- `info` has `diff`, `disagreements` (rows on which the losses differ), `within`, `cross` after clipping, and
  `plain_half_width`, the half-width without the binomial limits.

The binomial limits are exact for independent losses with a common error rate. Within a cross-validation run they
are a safeguard. `ZeroBridge` has the unconditional certificate.

## `cvtrace.baselines`: reference methods

`cvtrace.baselines` contains two groups. `naive_point_z`, `naive_fold_z`, `naive_fold_t`,
`nadeau_bengio_t`, `bayle_within`, `bayle_all_pairs`, `austern_zhou_within` and
`table_only_worst_case_mu` need only the table of losses. `dietterich_5x2`, `five_x_two_cv`,
`corrected_resampled_t`, `bates_nested_cv` (also `nested_cv`), `austern_zhou_half_sample` and
`fava_brs` receive a function `evaluate(train, test) -> losses`, built by
`make_evaluator(model, X, y)`.

The Nadeau–Bengio correction multiplies the naive fold variance by 1 + K/(K−1), which is 2.25 for
K = 5. The attribute `target` says what a method was derived for: the average risk of the fitted
models, the expected risk, the risk of models trained on half of the data, or, for
`bates_nested_cv`, the risk of the model trained on the full sample. Coverage of a
different target is a comparison, not a test of the method's own claim.

The authors of nested cross-validation publish their own implementation, the R package
[nestedcv](https://github.com/stephenbates19/nestedcv) (MIT License, Copyright (c) 2020 Stephen Bates).

## Signatures

The defaults below are read from the source. `...` means that the option chosen in `cv_trace` is
used. Learners, functions and building blocks are attributes of `cvtrace`.

### Running cross-validation

```text
cv_trace(
    learner, X, y, K=5, *, loss=None, method='auto', m=None, folds=None, seed=None,
    keep_fits=False, clip=True, finite_holdout=None, holdout_losses=None, loss_bounds=None,
)
as_model(learner, loss=None)
paired_cv_test(
    first, second, X, y, K=5, *, null=0.0, level=0.95, df='satterthwaite', clip=True,
    finite_holdout=None, loss_bounds=None, holdout_losses=None,
    allow_custom_loss_mismatch=False, **kwargs,
)
select_winner(results, clip='overlap', screen=False, *, allow_custom_loss_mismatch=False)
echo_bar(
    fit, fold, rounds=1, size=None, level=0.95, small_sample=True, seed=0, limit=None,
    loss_bounds=None,
)
paired_score_interval(
    loss_a, loss_b=None, folds=None, cross=0.0, alpha=0.05, comparisons=1,
)
fold_indices(n, K, rng=None)
fixed_risk_variance(X, y, K=5, lam=0.5, fits=None)
```

### Learners

```text
Ridge(lam=0.5, form='auto', linearized=False)
KernelRidge(kernel, lam=0.5)
Logistic(lam=0.25, loss='brier', tol=1e-10, max_iter=100)
ElasticNet(
    alpha=1.0, l1_ratio=0.5, tol=1e-08, max_iter=100000, kkt_tol=1e-05,
    deletion_policy='strict', refit_leverage=None, leverage=True,
)
Lasso(alpha=1.0, **kwargs)
NearestNeighbors(k=1, loss='squared')
OneStepNet(width=1, tau=2.0, **kwargs)
TrajectoryNet(
    width=1, tau=2.0, steps=5, task='classification', loss='brier', init=None, seed=0,
    check_refits=0,
)
BaggedEnsemble(estimator, loss='squared', oob_missing='raise')
BlackBox(learner, loss='squared')
Standardized(model, passthrough=None, clip=None, row_norm=False)
```

### Methods of `CVTraceResult`

```text
interval(level=0.95, **options)
interval_report(
    level=0.95, link='identity', df='satterthwaite', clip=..., finite_holdout=None,
    loss_bounds=None, holdout_losses=None,
)
summary(level=0.95, **options)
variance(clip=..., lower=None)
df(clip=..., truncate=True)
evaluation_variance(m=None, losses=None)
expected_risk_variance(population=None)
from_table(losses, delta, folds, **kwargs)
```

### Building blocks

```text
cross_fold_trace(delta, folds)
chunked_trace(block, folds)
within_fold_variance(losses, folds)
mu_bound(K, b, exact=False)
mu_limit(K, exact=False)
clip_variance(D, C, K, b, lower=None)
overlap_floor(D, n)
instability_ratio(D, C)
satterthwaite_df(losses, q, folds, variance=None, truncate=True)
studentized_interval(estimate, se, quantile, link='identity')
ZeroBridge(bounds, level=0.95)
```

### `cvtrace.cvprobe`

Needs the `torch` extra.

```text
CVProbe(
    params, loss, score, optimizer, X, y, steps, K=5, *, batches=None, stochastic=False,
    exchangeable=None, chunk=None, store_every=1, store_device=None, seed=0,
    store_updates=False,
)
PairedProbe(a, b, seed=0, *, rows=None, exchangeable=None)
compare(a, b=None, *, exchangeable=None, signed=False)
covariance_cap(K, b)
sgd(lr, momentum=0.0, weight_decay=0.0)
adam(lr, b1=0.9, b2=0.999, eps=1e-08, smoothing=0.1)
theorem_adamw(lr, wd=0.0, mask=None, b1=0.9, b2=0.999, eps=0.001, clip=None, pool=0.0)
zero_one(margin, bandwidth=None)
CVProbe.run(
    h=None, rounds=None, mode='pairs', check=2, fallback=None, tol=0.3, max_rounds=8,
    signed=False,
)
CVProbe.record(seed, h=None, rounds=2, check=2, rows=None, mode='pairs')
CVProbe.cross_term(h=None, rounds=2, mode='pairs')
CVProbe.forward(fold, signs, removed, growth=False)
CVProbe.reverse(fold, weights, removed)
CVProbe.refit(fold, drop=None)
CVProbe.refit_cross_term(m=5)
CVProbe.check_against_refits(pairs=2, h=None, mode='pairs')
ProbeResult.interval(level=0.95, log=False, loss_bounds=None)
ProbeResult.p_value(null=0.0)
```

### `cvtrace.baselines`

```text
naive_point_z(losses, level=0.95)
naive_fold_z(losses, level=0.95)
naive_fold_t(losses, level=0.95)
nadeau_bengio_t(losses, level=0.95, inflation=None)
bayle_within(losses, level=0.95)
bayle_all_pairs(losses, level=0.95)
austern_zhou_within(losses, level=0.95)
table_only_worst_case_mu(losses, level=0.95)
make_evaluator(learner, X, y, loss=None, log=None)
dietterich_5x2(evaluate, n, rng=0, level=0.95)
five_x_two_cv(evaluate, n, rng=0, level=0.95)
corrected_resampled_t(evaluate, n, K=5, repeats=5, rng=0, level=0.95)
bates_nested_cv(evaluate, n, K=10, repeats=200, rng=0, level=0.95)
austern_zhou_half_sample(evaluate, n, K=5, rng=0, level=0.95)
fava_brs(evaluate, n, repeats=500, rng=0, level=0.95)
```

## Returned objects

### `CVTraceResult`

| Field or property | Type | Meaning |
|---|---|---|
| `estimate` | float | cross-validation estimate |
| `losses` | array (n,) | held-out loss of every row |
| `folds` | array (K, b) | row numbers of every fold |
| `D` | float | within-fold variance |
| `C` | float | cross-fold trace; it can be negative |
| `q` | array (n,) | share of every row in `C`, rounded separately |
| `column_sums` | array (n,) or None | total effect of deleting each row; needed by `select_winner` |
| `raw_variance` | float | `D + C` before truncation |
| `instability` | float | `abs(C) / D` |
| `fold_means` | array (K,) | average loss of every fold |
| `n`, `K`, `b` | int | rows, folds, rows per fold |
| `n_base_fits`, `n_extra_fits`, `n_fits` | int | fits of cross-validation, refits for the variance, their sum |
| `zero_retrain` | bool | `n_extra_fits == 0` |
| `method` | str | how the deletions were obtained: `analytic`, `refit`, `subsample`, ... |
| `loss_bounds` | pair or None | known range of the loss: (0, 1) for `"zero_one"` and for a loss function that returns booleans |
| `frozen_preprocessing` | bool | the deletions held learned preprocessing fixed |
| `info` | dict | learner-specific diagnostics, such as `support_lock_rate` |
| `fits` | tuple or None | the K models, with `keep_fits=True` |

### `IntervalReport`, from `interval_report()`

| Field or property | Meaning |
|---|---|
| `lower`, `upper`, `interval`, `width`, `level` | the interval and its nominal level |
| `branch` | `studentized`, `zero_bridge` (certificate for a bounded loss that is rare or constant) or `undetermined` |
| `guarantee` | `asymptotic`, `finite_sample` or `trivial` |
| `raw_variance`, `cv_variance` | `D + C` before and after truncation |
| `truncated` | which end of the range was hit, or None |
| `evaluation_variance`, `evaluation_source` | n times the variance of a finite evaluation set, and how it was obtained |
| `variance` | `cv_variance + evaluation_variance` |
| `df` | degrees of freedom of the t quantile, or None |
| `uses_variance` | whether `variance` determined the width |

### `PairedTestResult`, `GridSelection` and `ProbeResult`

`paired_cv_test` returns a `PairedTestResult` with `trace`, `null`, `statistic`, `df`, `p_value`, `interval`, `branch` and the property `difference`.

`select_winner` returns a `GridSelection` with `results`, `winner`, `limits`, `winner_locked`, `winner_locked_training`, `variance_used`, `exact_tie`, `capped`, the properties `estimate`, `frozen_preprocessing`, `n_base_fits`, `n_extra_fits`, `result`, `standard_error`, and `interval(level=0.95, kind='joint')`.

`CVProbe.run` and `compare` return a `ProbeResult`:

| Field | Meaning |
|---|---|
| `estimate` | cross-validation estimate |
| `n` | rows |
| `D` | mean within-fold variance of the held-out losses |
| `C` | covariance between folds, as the interval uses it: C_raw clipped to its range |
| `C_raw` | the estimate before clipping; it may be negative, or not finite |
| `C_se` | estimated Monte Carlo standard error of C_raw; nan for one round |
| `C_max` | upper bound of C: covariance_cap * D if `exchangeable`, (K - 1) * D otherwise |
| `exchangeable` | training treats all rows alike, see `CVProbe` |
| `signed` | the range of C starts at -D instead of 0, see `CVProbe.run` |
| `h` | sources per fold |
| `rounds` | independent rounds of sources and signs |
| `method` | where C comes from: "trajectory", "records", "refit", or "bound" for C = C_max |
| `n_base_fits` | the K fits of cross-validation |
| `n_extra_fits` | refits made for the self-check or the fallback |
| `pair_correlation` | self-check, worst deletion: linearised against true; nan: no check |
| `pair_slope` | the same check, slope of true on linearised losses |
| `separate_checks` | after compare(a, b): the same for a and b |
| `adjoint_error` | relative disagreement of the forward and the reverse recursion |
| `growth` | growth of the forward recursion; at most 1 when every step contracts |
| `effective_errors` | rows that carry the loss, by its skewness |
| `effective_tails` | the same by its kurtosis |
| `nonnegative` | no held-out loss is negative, so the log interval is allowed |
| `warnings` | what the checks found; an empty tuple is not a certificate |

Its properties are `se` (standard error with `C`), `se_within` (without it), `se_upper` (with `C_max`),
`instability`, `n_fits` and `zero_retrain`.

## JSON from `summary()`

`result.summary(level=0.95, **options)` takes the options of `interval_report` and returns a flat
dictionary with exactly these keys, in this order. It passes `json.dumps(..., allow_nan=False)`.

| Key | JSON type | Meaning |
|---|---|---|
| `estimate` | number | cross-validation estimate |
| `lower` | number or null | lower end; null when unbounded |
| `upper` | number or null | upper end; null when unbounded |
| `level` | number | nominal level |
| `branch` | string | `studentized`, `zero_bridge` or `undetermined` |
| `D` | number | within-fold variance |
| `C` | number | cross-fold trace |
| `raw_variance` | number | `D + C` |
| `variance` | number | variance behind the width, evaluation noise included |
| `cv_variance` | number | variance after truncation |
| `evaluation_variance` | number | part due to a finite evaluation set, 0 by default |
| `truncated` | string or null | end of the range that was hit |
| `instability` | number or null | `abs(C) / D` |
| `mu` | number | μ_{K,b}, the cap on C/D |
| `df` | number or null | degrees of freedom; null for infinitely many or none |
| `n` | integer | rows |
| `K` | integer | folds |
| `method` | string | how the deletions were obtained |
| `n_base_fits` | integer | fits that cross-validation needs anyway |
| `n_extra_fits` | integer | refits made for the variance |
| `n_fits` | integer | sum of the two |

Every floating-point value that is not finite is written as `null`. A finite value in extended
precision that overflows or underflows a double is written as a decimal string, for example
`"1.2e+400"`, so readers should accept a string wherever the table says number.
