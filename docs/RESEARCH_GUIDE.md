# Research guide

**The covariance between the folds of a cross-validation, read from the K models that you already trained.**

The usual error bar treats the losses of different folds as independent. They are not. Every case that
is scored in one fold is a training case of all the other models, so removing it would change their
losses too. `cvtrace` adds this missing covariance between folds. For ridge, lasso, elastic net, logistic
regression, nearest neighbours, small networks and bootstrap forests it needs **no extra fit**.

| Ridge regression (λ = 0.03), 200 rows, 200 features, pure noise, five folds, 3,000 data sets | 95% interval covers | Models trained |
|---|--:|--:|
| usual: within-fold standard deviation / √n | 80.0% | 5 |
| `cvtrace` | 93.2% | 5 |

`python -m reproduce.tab2_matched_cost` compares thirteen intervals in seven such settings.

[CLAIM_TO_CODE_MAP.md](CLAIM_TO_CODE_MAP.md) lists every main result with the code behind it and a one-line command that checks it.
`python -m reproduce.leave_one_group_out` tests, in one second, whether a constant learned on other data could replace the reading.

## Install

```bash
pip install .            # numpy, scipy, scikit-learn
pip install ".[torch]"   # adds the PyTorch probe for networks
```

Python 3.10 or later. The package installs `src/cvtrace` only. Run the examples, tests and `reproduce/`
from a source checkout.

## Quickstart: scikit-learn style

```python
import cvtrace as cv
from sklearn.datasets import make_regression
X, y = make_regression(200, 50, noise=30.0, random_state=0)
result = cv.cv_trace(cv.Ridge(lam=0.1), X, y, K=5)
print(result.interval(), result.summary())
```

`interval()` is a 95% interval for the average risk of the K fitted models on new data. `summary()` is a flat
dictionary for JSON with the estimate, both parts of the variance (`D` within folds, `C` between folds),
the degrees of freedom and the number of fits.

Any cloneable scikit-learn estimator works, and so does a function `fit(X, y) -> predict`. Bootstrap forests
use their out-of-bag trees. Other learners refit after deleting `m` cases per fold:

```python
import numpy as np
from sklearn.ensemble import RandomForestClassifier
from sklearn.neural_network import MLPRegressor

labels = np.where(y > 0, 1, -1)
forest = cv.cv_trace(RandomForestClassifier(300, random_state=0), X, labels)
network = cv.cv_trace(MLPRegressor(hidden_layer_sizes=(8,), max_iter=50, random_state=0), X, y, m=2)
print(forest.n_base_fits, forest.n_extra_fits, network.n_base_fits, network.n_extra_fits)  # 5 0 5 40
```

## Quickstart: PyTorch

`CVProbe` trains the K models, keeps their trajectories, and reads the covariance between folds with forward
and backward passes. It needs a loss and a score that return one value per row.

```py
import torch
from cvtrace.cvprobe import CVProbe, sgd

inputs = torch.randn(200, 20)
targets = (torch.rand(200) < torch.sigmoid(2 * inputs[:, 0])).float()
start = {"W": torch.randn(16, 20) / 20**0.5, "v": torch.randn(16) / 4}
net = lambda p, x: torch.tanh(x @ p["W"].T) @ p["v"]
bce = torch.nn.functional.binary_cross_entropy_with_logits
loss = lambda p, x, y: bce(net(p, x), y, reduction="none")
brier = lambda p, x, y: (torch.sigmoid(net(p, x)) - y) ** 2
result = CVProbe(start, loss, brier, sgd(1.0), inputs, targets, steps=20, K=5).run(check=0)
print(result.interval(), result.se / result.se_within, result.n_extra_fits)
```

`run()` reads all pairs of folds. If training is expensive, one pair is enough for an estimate:
[`examples/04_pytorch_two_fold_probe.py`](../examples/04_pytorch_two_fold_probe.py) reads two of the five models once
in each direction. [`examples/06_streaming_two_fold_probe.py`](../examples/06_streaming_two_fold_probe.py) gets the same
number while the two models train: it keeps one more vector in memory for every round and stores no checkpoint. `check=0` skips the three refits of the self-check, which is worth running once per recipe.
Keep `inputs` and `targets` unchanged while a probe is in use, also through `.data` or
NumPy views of the same memory.

## Which function for which question?

The first five rows need no refit for learners with a deletion formula. The last four also work without one.

| Question | Use | What the interval or test is about | Extra fits | Conditions |
|---|---|---|--:|---|
| How good is my model? | `cv_trace(...).interval()` | average risk of the K fitted models | 0 | independent rows, stable learner |
| How good is the model I refit on all n rows? | same interval | risk of the final model | 0 | same number of optimisation steps as the fold models, and effective parameters / n ≤ 0.3; otherwise use K = 10 |
| Is it better than chance? | multiply the usual standard error by 1.28 (accuracy) or 1.40 (AUC) | the hypothesis of no signal | 0 | balanced labels, stratified folds, many effective features |
| Is A better than B? Does one more feature help? | `paired_cv_test(A, B, X, y)` | difference of the average risks | 0 | common folds, same loss |
| Which setting of a grid won, and how good is it? | `select_winner([...]).interval()` | risk of the selected setting | 0 | common folds, same loss |
| How good is a black box that I can only retrain? | `echo_bar(fit, fold)` | average risk of the K fitted models | 2 | the same seed and batches in every fit; reported `noise_sd` below 2, better below 0.6 |
| I repeated my cross-validation, used other random splits, or can train one more model at any time. How good is the learner? | `swap_bar(losses, folds)` | average risk of the K fitted models, or of all K·R models | 0, or 1 | the same training procedure in every fit; no common seed or batches needed |
| Is A better than B, if I can train each of them once more? | `onefit_bar(A, B, X, y)`, or `onefit_from_losses(...)` for models trained elsewhere | difference of the average risks of the K fitted models | 1 each | a score that is a mean over rows; the docstring of `onefit_bar` has all conditions |
| Which of two classifiers errs less, if they differ on few rows? | `paired_score_interval(a, b, folds, cross=C)` | difference of the error rates | 0 | 0–1 losses on common folds |

Three targets are easily confused. They are the average risk of the fold models, the risk of the final model,
and the risk averaged over training sets (`expected_risk_variance`). In the 96-cell suite the first two were
covered in 93.4% and 93.1% of the runs, and the final model fell to 82.6% in the worst cell. It lost at least
two points against the fold models in 6 of the 96 cells, all six flagged by `r/n >= 0.3`. The thresholds were
found on the same cells and are not theorems; see
[MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md#which-risk-an-interval-is-about) for the statements and their limits.

Two learners on the same folds, and the winner of a grid:

```python
test = cv.paired_cv_test(cv.Ridge(0.1), cv.Ridge(1.0), X, y)
print(test.difference, test.interval, test.p_value)

grid = cv.select_winner([cv.cv_trace(cv.Ridge(v), X, y) for v in (0.01, 0.1, 1.0)])
print(grid.winner, grid.interval())   # corrected for the selection
```

If no row is an error, or if every row is, a normal interval would have width zero. For a loss with a known range,
`cvtrace` then returns a finite-sample certificate instead, `[0, u]` or `[1 - u, 1]` for an error rate:

```python
errors = cv.cv_trace(cv.NearestNeighbors(3, "zero_one"), 5 * X, np.ones(200))
print(errors.estimate, errors.interval(), errors.interval_report().branch)   # zero_bridge
```

Kernel ridge accepts any kernel function, also one that looks up a precomputed Gram matrix:

```python
gram = X @ X.T
indices = np.arange(len(y))[:, None]

def kernel_block(a, b):
    return gram[np.ix_(a[:, 0], b[:, 0])]

kernel_result = cv.cv_trace(cv.KernelRidge(kernel_block, lam=0.1), indices, y, K=5)
```

## What to decide and save before training

If you plan a single $K$-fold run and want a valid interval afterward without guessing a multiplier:

1. **Fix before fitting**: shuffle i.i.d. rows (or group/stratify explicitly), fix the fold split, preset the ordered fold pair `(1, 2)` if storing only two neural trajectories (post-hoc picking the smallest pair reading loses 2.5–3.5 points of finite-sample coverage), give each fold an independent batch-shuffle seed (never reuse one shared positional permutation across folds), and fix an exogenous step count without validation early stopping.
2. **Save during the run (0 extra fits)**:
   - *Linear / ridge / kernel / GLM*: the $n$ held-out losses plus the prediction-weight norm $\hat v$ (or hat diagonals; `< 1%` runtime overhead).
   - *Random forests / bagging*: the $n$ held-out losses plus per-tree bootstrap row lists (`estimators_samples_`, stored by default in scikit-learn; `0` new trees, `+12%–14%` wall time).
   - *PyTorch networks (`CVProbe`)*: the per-example training loss, the $n$ held-out scores, and checkpoints + batch indices for the two preset folds (`~2.6 GB` fp16 per stored fold on `DistilBERT`, `+0.98×` / `+1.64×` five-fold training time for 1 / 2 probe rounds on one pair; `+25%` on frozen-feature `ViT-B/16`). If that is too much to store, carry the tangents during training as in [`examples/06_streaming_two_fold_probe.py`](../examples/06_streaming_two_fold_probe.py): no checkpoint, one vector of the size of the parameters in memory per round.
3. **Only black-box training code left**: call `echo_bar(fit, fold)` (`2` adaptive extra fits, `1.4×` total cost at $K=5$). By default `echo_bar` uses `limit=K` (safe for any learner and split); the symmetric-learner ceiling is `limit=1 + mu_bound(K, n // K)`.
4. **Built-in fallbacks**: two-fold probe estimates clip between-fold readings to `[0, μ_{K,b} D]` and cap half-width at the symmetric ceiling (`1.64×` at $K=5$, `2.12×` at $K=10$); full-table unclipped estimates fall back to `D` if `D + C ≤ 0` and switch to the finite-sample `ZeroBridge` certificate when all rows are right or all rows are wrong (`D = 0`) on bounded losses. `echo_bar` does the same for boolean losses and with `loss_bounds=(lo, hi)`.

## Before you rely on an interval

- Row-level intervals assume independent rows. For repeated visits by the same patient, use
  `group_units(patient)`. For time series with decaying dependence, keep the time order and use
  `block_units`. Both work with [`unit_fit` and `echo_bar`](CLAIM_TO_CODE_MAP.md#8-groups-and-time-blocks).
  The estimate averages the held-out losses over the rows used.
- Learn scaling inside the folds with `Standardized(model)`. Its deletion formula holds the scales fixed;
  `method="refit"` includes them.
- Coverage of the studentised interval is asymptotic. In small samples it can stay below 95%, as in the table above.
- Very few rows with very high leverage, or very few errors, make every interval of this kind less reliable.
- `result.instability` is |C|/D, the size of the covariance between folds relative to what the usual bar sees.

## Examples

Each script runs offline on one thread, takes seconds and prints one table. The first five have at most 60 lines.

| Script | Question |
|---|---|
| [`01_ridge_one_number.py`](../examples/01_ridge_one_number.py) | How much of the interval does one label-free number repair? |
| [`02_test_against_chance.py`](../examples/02_test_against_chance.py) | How often does a useless classifier look better than chance? |
| [`03_nested_feature_addition.py`](../examples/03_nested_feature_addition.py) | How often does a useless feature seem to help or to hurt? |
| [`04_pytorch_two_fold_probe.py`](../examples/04_pytorch_two_fold_probe.py) | How wide is the bar of a network, from one pair of folds? |
| [`05_blackbox_two_extra_fits.py`](../examples/05_blackbox_two_extra_fits.py) | How wide is the bar of a black box, from two extra fits? |
| [`06_streaming_two_fold_probe.py`](../examples/06_streaming_two_fold_probe.py) | Can a network be read while it trains, with no checkpoint on disk? |

## Rebuilding the paper

[`reproduce/README.md`](../reproduce/README.md) says which command belongs to which table of the paper. The scripts with a name
that begins with `fig` or `tab` are supplementary and make no figure or table of the paper.

Simulation scripts offer `--smoke` (default: simulated data, offline, about half a minute or less) or `--full`.
Commands that read recorded results have one size.

| Item | Command |
|---|---|
| Table 1 | `python -m reproduce.paired_decisions`, from recorded results |
| Figure 2 | `python -m reproduce.paper_figures`, from recorded results |
| Appendix G, one-sided tests | `python -m reproduce.f4_onesided_direction`, from recorded results |
| Table 2 | `python -m reproduce.nested_cv_comparison`, from recorded results |
| All figures | `python -m reproduce.paper_figures`, from recorded results |
| Theorem 4 | `python -m reproduce.nested_ols_uniform_certificate --rebuild-tables --integer-verify` |
| Table 3 | `python -m reproduce.xu2026_same_data_comparison`, from recorded results |
| Supplementary: one error table, two widths | `python -m reproduce.fig1_ordinary_pair --full --jobs 8` |
| Supplementary: one number and the lost coverage | `python -m reproduce.fig2_one_number_curve --full --jobs 16 --download` |
| Supplementary: matched training cost | `python -m reproduce.tab2_matched_cost --full --jobs 16 --download` |
| Supplementary: better than chance? | `python -m reproduce.tab3_against_chance --full --jobs 16 --download` |
| One added feature | `python -m reproduce.added_feature --full --jobs 16 --download` |
| 96-cell suite | `python -m reproduce.suite_96cells_and_probes --full --part deployed --jobs 16 --download` |
| Two folds, leaderboard | the same script with `--part networks` or `--part leaderboard` |
| Fine-tuning | `python -m reproduce.finetune_two_folds --full` |
| Memorizing learners | `python -m reproduce.memorizing_networks --full --jobs 16` |
| Supplementary figures | `python -m reproduce.figA_disagreement`, `figA_cost`, `figA_echo`, each with `--full --jobs 16` |
| Adaptive vs preset extra fits, paired on the same runs | `python -m reproduce.adaptive_vs_preset`, from recorded results |
| Learned constant against the reading | `python -m reproduce.leave_one_group_out`, from recorded results, one size |
| Two learners, one more fit of each | `python -m reproduce.two_learners --data-dir DIR`, from stored runs, see [its page](../reproduce/two_learners/README.md) |

[`reproduce/README.md`](../reproduce/README.md) lists the outputs, seeds, SHA-256 hashes of the data, and what each
`--full` run leaves out. On real tables a dataset is treated as a finite pool: rows are drawn without
replacement, and the risks of the fitted models are measured on the rows left out. The earlier commands `python -m benchmarks.<name>` keep working.

## From theorems to functions

Analytical results implemented across the single-model and paired modules:

| Result | Statement implemented | Function |
|---|---|---|
| Variance decomposition | V = D + C from K fits; studentised interval | `cv_trace(method="analytic")`, `core.cross_fold_trace` |
| Symmetric overlap ceiling | V\* ≤ (1 + μ_{K,b}) E[D] for fold-blind, permutation-invariant training with a shared rule and seed | `mu_bound`, `mu_limit`, `clip_variance` |
| Bounded-loss zero-variance bridge | Unconditional finite-sample certificate for rare and constant bounded losses | `ZeroBridge` |
| Subsampled deletion trace | Unbiased estimate of C from m deletions per fold, with control variate | `cv_trace(method="subsample")`, `models.subsample_trace` |
| Proportional-dimension ridge | Ridge, squared error, d proportional to n | `Ridge` |
| Penalised classification | L2-penalised classification: Brier, log and 0–1 loss | `Logistic` |
| Locked-support lasso and elastic net | Elastic net and lasso with a locked active set | `ElasticNet`, `Lasso`, `ElasticNetFit.support_locked` |
| Nearest neighbours | k nearest neighbours, classification and regression | `NearestNeighbors` |
| Out-of-bag ensembles | Forests and bagging, out-of-bag deletion | `BaggedEnsemble` |
| Common-fold paired difference | Difference of two learners on common folds | `paired_cv_test`, `LossDifference` |
| Post-selection grid interval | Interval after grid selection: truncation limits, near ties | `select_winner`, `GridSelection.interval` |
| Fixed-dimension expected risk | Expected risk in fixed dimension, smooth learners | `CVTraceResult.expected_risk_variance` |
| Proportional-dimension ridge expected risk | Expected risk for ridge in proportional dimension | `fixed_risk_variance` |
| Single-step two-layer network | Two-layer network after one joint gradient step | `OneStepNet`, `models.one_step_trace` |

## Repository

```text
src/cvtrace/    the package: cv_trace, learners, tests, baselines, cvprobe (PyTorch)
examples/       six short scripts
reproduce/      figures, tables, data registry
benchmarks/     earlier entry points, forwarded to reproduce/
lean/           Lean 4 library with 1,436 modules, 267,475 lines, 13,623 theorems and lemmas
docs/           statements and conditions, numerical behaviour, interface
tests/          unit and regression tests
```

The library has 25 sub-libraries. Its [106 headline theorems](../lean/Headline.lean) include
[`double_difference`](../lean/Headline.lean#L501),
[`any_folds_read_their_variance`](../lean/Headline.lean#L590),
[`coupled_fits_never_short`](../lean/Headline.lean#L3530),
[`nonneg_estimate_must_widen`](../lean/Headline.lean#L1190),
[`half_width_ge_even_folds`](../lean/Headline.lean#L4284),
[`two_more_fits_clipped`](../lean/Headline.lean#L4418),
[`few_fits_adamw`](../lean/Headline.lean#L4515) and
[`adaptive_beats_every_schedule`](../lean/Headline.lean#L4542).
The [library audit](../lean/logs/axioms.txt) reports 0 custom axioms, and no proof uses `sorry`. Lean's kernel accepts
1,439 of 1,439 modules; the independent kernel `nanoda` accepts 114,228 declarations.

| Document | Content |
|---|---|
| [CLAIM_TO_CODE_MAP.md](CLAIM_TO_CODE_MAP.md) | every main result: function, test, script, one-line check |
| [MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md) | targets, assumptions, truncation, deletion formulas of every learner |
| [NUMERICAL_CONTRACTS.md](NUMERICAL_CONTRACTS.md) | rounding, extreme scales, solver tolerances, checks |
| [API_REFERENCE.md](API_REFERENCE.md) | signatures, returned fields, JSON keys, probe records, baselines |
| [REPRODUCIBILITY.md](REPRODUCIBILITY.md) | benchmark options, datasets, tests |
| [lean/README.md](../lean/README.md), [lean/BUILD.md](../lean/BUILD.md), [lean/TRUST.md](../lean/TRUST.md) | Lean 4 build (`bash scripts/fetch_vendor_deps.sh`, then `lake build`), how to look up a theorem, `Audit.lean` axiom walk, the main theorems in `Headline.lean` |
| [lean/THEOREM-MAP.md](../lean/THEOREM-MAP.md) | what each of the 106 headline theorems says, the module that proves it, and the function of the package |
| [Lean index](LEAN_INDEX.md) | the line of each of the 106 headline theorems in `Headline.lean`, its sub-library, and the scope of the repeated cross-validation theorems |

Development: `pip install -e ".[dev]"`, then `ruff check .` and `python -m pytest`.

## Citation and licence

Please cite the paper named on the [front page](../README.md). The code has the MIT licence, see `LICENSE`.
The datasets keep their own licences.
