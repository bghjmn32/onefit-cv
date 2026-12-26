# From claims to code

For the main results of the paper and of the wider package: the code behind each result, a command that checks it, and
what the command prints. The table directly below and Sections 9 and 10 cover the paper; Sections 1 to 8 cover the
wider single-model and adaptive-refit modules in `cvtrace`.
Run the commands from the root of a checkout, after

```bash
pip install -e ".[dev]"
```

No command needs a GPU or a download, and none takes much longer than a minute. The times were measured with
two threads on a busy machine. [`tests/test_claim_map.py`](../tests/test_claim_map.py) fails if this page names a file,
a function, a test or a theorem that does not exist.

The evidence is of four kinds:

- **exact**: complete enumeration, or agreement with refitted models up to rounding;
- **simulated**: a small simulation. Its coverages can be off by several points; `--full` runs the full size of the experiment;
- **recorded**: tables recomputed from the stored results in [`reproduce/frozen/`](../reproduce/README.md#recorded-results);
- **Lean**: a machine-checked theorem in [`lean/Headline.lean`](../lean/Headline.lean).

No run can show that *every* valid interval must be long. The lower bounds are proofs. Their commands show the two
populations of the proof and the size of the factor.

| Paper theorem | Code and Lean declarations | Check |
|---|---|---|
| Theorem 1 (table-only lower bound `1 + mu_{K,b}`) | `cvtrace.mu_bound`, `Headline.widened_estimate_never_short`, `Headline.nonneg_estimate_must_widen` | `python reproduce/paper_figures.py` |
| Theorem 2 (OneFit expected variance control and shift exactness) | `cvtrace.onefit.onefit_bar`, `Headline.coupled_fits_never_short` | `python -m pytest tests/test_onefit_range.py -k mean` |
| Theorem 3 (studentised coverage and `2.05` calibration) | `cvtrace.onefit.onefit_from_losses`, `Headline.swap_interval_covers` | `python reproduce/paired_decisions.py` |
| Theorem 4 (uniform unknown-signal coverage in nested least squares) | [`nested_ols_uniform_certificate.py`](../reproduce/nested_ols_uniform_certificate.py) | `python reproduce/nested_ols_uniform_certificate.py` |

| Claim | Code | Check | Evidence | Time |
|---|---|---|---|--:|
| [1. The missing covariance has a ceiling](#1-the-missing-covariance-has-a-ceiling) | `cvtrace.mu_bound`, `cvtrace.mu_limit` | `python -m pytest tests/test_overlap_ceiling.py` | exact, Lean | 2 s |
| [2. The same table, two widths](#2-the-same-table-two-widths) | [`figA_two_worlds.py`](../reproduce/figA_two_worlds.py) | `python -m reproduce.figA_two_worlds` | recorded, Lean | 1 s |
| [3. The training run is enough, with no refit](#3-the-training-run-is-enough-with-no-refit) | `cvtrace.cvprobe.CVProbe`, `cvtrace.cv_trace` | `python examples/06_streaming_two_fold_probe.py` | simulated, exact, Lean | 7 s |
| [4. Two more fits, chosen in sequence](#4-two-more-fits-chosen-in-sequence) | `cvtrace.echo_bar` | `python -m reproduce.figA_echo --smoke` | simulated, Lean | 3 s |
| [4. Adaptive vs preset, paired](#4-two-more-fits-chosen-in-sequence) | [`adaptive_vs_preset.py`](../reproduce/adaptive_vs_preset.py) | `python -m reproduce.adaptive_vs_preset` | recorded | <1 s |
| [5. Forests need no new tree](#5-forests-need-no-new-tree) | `cvtrace.BaggedEnsemble` | `python -m pytest tests/test_models.py -k out_of_bag` | exact, Lean | 2 s |
| [6. All right or all wrong](#6-all-right-or-all-wrong) | `cvtrace.ZeroBridge` | `python -m pytest tests/test_zero_variance_both_ends.py` | exact | 5 s |
| [7. A learned constant against the reading](#7-a-learned-constant-against-the-reading) | [`leave_one_group_out.py`](../reproduce/leave_one_group_out.py) | `python -m reproduce.leave_one_group_out` | recorded | 1 s |
| [8. Groups and time blocks](#8-groups-and-time-blocks) | `cvtrace.units.unit_fit`, `cvtrace.echo_bar` | `python -m pytest tests/test_units.py` | exact, simulated | 2 s |
| [9. Correct and wrong calls](#9-correct-and-wrong-calls): Table 1 | [`paired_decisions.py`](../reproduce/paired_decisions.py) | `python reproduce/paired_decisions.py` | recorded | 5 s |
| [9. One-sided test on an unstable pair](#9-correct-and-wrong-calls): Appendix G, one-sided tests | [`f4_onesided_direction.py`](../reproduce/f4_onesided_direction.py) | `python reproduce/f4_onesided_direction.py` | recorded | 1 s |
| [9. Beside nested cross-validation](#9-correct-and-wrong-calls): Table 2 and its timing | [`nested_cv_comparison.py`](../reproduce/nested_cv_comparison.py) | `python reproduce/nested_cv_comparison.py` | recorded | 1 s |
| [9. The figures](#9-correct-and-wrong-calls): Figures 1 and 2, and two of the appendix | [`paper_figures.py`](../reproduce/paper_figures.py) | `python reproduce/paper_figures.py` | recorded, exact | 5 s |
| [10. Nested least squares with an unknown signal](#10-nested-least-squares-with-an-unknown-signal) | [`nested_ols_uniform_certificate.py`](../reproduce/nested_ols_uniform_certificate.py) | `python reproduce/nested_ols_uniform_certificate.py` | exact | 60 s |
| [10. Beside plug-in intervals](#10-nested-least-squares-with-an-unknown-signal): Table 3 | [`xu2026_same_data_comparison.py`](../reproduce/xu2026_same_data_comparison.py) | `python reproduce/xu2026_same_data_comparison.py` | recorded | 1 s |

Throughout, K folds of b rows give n = Kb losses. D is the variance within the folds, which the usual interval
uses. C is the covariance between the folds, which it leaves out. A *reading* is an estimate of C from the training runs.

## 1. The missing covariance has a ceiling

*Reciprocal deletion identity and sharp overlap ceiling. Two gradient steps of a small network attain the ceiling.*
C is a sum over pairs of rows from different folds. Each pair adds the expected product of two single deletions,
divided by n. If training treats all rows alike, C lies between −D and μ_{K,b} D. The variance of the usual interval
times 1 + μ_{K,b} is therefore on average not below that of the error, for every number of rows. Two gradient steps of a
small network need all of it.

```bash
python -c "import cvtrace as cv; print([(K, round(cv.mu_limit(K), 3), round((1 + cv.mu_limit(K)) ** 0.5, 3)) for K in (2, 5, 10)])"
# [(2, 1.0, 1.414), (5, 1.688, 1.639), (10, 3.508, 2.123)]
python -m pytest tests/test_overlap_ceiling.py
python -m pytest tests/test_core_identities.py -k test_mu
```

The first line prints K, μ_K and the width factor. The tests go through all 2^n label vectors. The identity holds to
ten digits, the network has C/D = μ_{4,b} with four folds, and 75 random symmetric rules stay below the ceiling.
Lean: `Headline.two_steps`, `Headline.two_steps_any_width`; the ceiling is `mu_isGreatest` in `lean/PriceLean/Mu.lean`.

## 2. The same table, two widths

*An open rule, one loss, every held-out prediction. Networks that fit their training sets exactly.*
Two populations give labels and held-out predictions that cannot be told apart. The usual interval is right on the
first, and on the second it must be √(1 + μ_K) times as wide: 1.639 for five folds, 2.123 for ten. An interval
computed from this table alone that is valid on both is therefore too long on the first by that factor. If every model
fits its training set without error, the factor is still 1.573 and 2.076.

```bash
python -m reproduce.figA_two_worlds              # training error zero, 4,000 recorded runs per population
python -m reproduce.fig1_ordinary_pair --smoke   # an ordinary ridge classifier, 6 s
python -m reproduce.memorizing_networks --smoke  # rules that memorize, 16 s
```

- `figA_two_worlds`: the mean held-out margin is 0.515 and 0.516, yet the usual interval covers 94.1% and 81.7%. With
  the reading from the training runs it is 94.8% and 95.9%. The first line prints the factor as a share of
  √(1 + μ_K): 0.9598 × 1.639 = 1.573 and 0.9779 × 2.123 = 2.076.
- `fig1_ordinary_pair`: the usual interval covers 84.6% in population A and 91.5% in B. It is too short by a factor of
  1.31 in A and 1.03 in B.
- `memorizing_networks`, last two rows: a lookup rule has the same error rate (0.455) and the same D (0.248) in two
  populations. The usual interval covers 95.9% if no type of row repeats and 82.3% if types repeat.

Lean: `Headline.open_rule`, `Headline.open_rule_fixed_n`, `Headline.trained_to_zero`. For intervals that see only the
losses: `Headline.main`, `Headline.exact_price`.

## 3. The training run is enough, with no refit

*Bounded amplification is enough. Algorithm: Two-Fold Shared-Operator Readout.*
One forward pass along the stored run of a fold and one backward pass along that of another fold read C. The same
number can be read while the two models train. Then nothing is stored.

```bash
python examples/06_streaming_two_fold_probe.py         # no checkpoint
python examples/04_pytorch_two_fold_probe.py           # stored trajectories, 4 s
python -m pytest tests/test_streaming_probe.py         # both give the same number, 7 s
python -m pytest tests/test_zero_retrain_sentinel.py   # counts every fit, 10 s
```

- Example 06, 400 data sets: the usual interval has 0.77 of the right width and covers 85.8%. The streamed one has 1.02
  and covers 95.2%. It writes 0 bytes to disk.
- Example 04: C/D is 0.66 from one pair of folds and 0.63 from all ten.
- The streamed number agrees with the two stored passes to nine digits. For learners with a deletion formula the
  counters show K fits and no other.

Lean: `Headline.stable_training`, `Headline.stable_training_one_round`, `Headline.two_folds`, `Headline.single_pass`.

## 4. Two more fits, chosen in sequence

*Two more fits, if the second looks at the first, implemented by `cvtrace.echo_bar`.*
Some learners can only be retrained. If all extra training sets are fixed in advance, then for any fixed number of fits
there are learners for which the error of C/D does not vanish as n grows. Two fits are enough if the first decides what
the second leaves out.

```bash
python -m reproduce.figA_echo --smoke             # in sequence against planned
python -m reproduce.adaptive_vs_preset            # recorded pairs, two and four extra fits
python -m pytest tests/test_adaptive_vs_preset.py
python examples/05_blackbox_two_extra_fits.py     # an interval from 5 + 2 fits, 2 s
python -m pytest tests/test_echo_bar.py           # 4 s
```

- `figA_echo`, median error relative to C for n = 250, 500, 1000: 0.48, 0.40, 0.32 for two fits in sequence and 0.90,
  0.86, 0.92 for two planned fits.
- The tests include rounds in which the first fit changes no loss. Such a round counts as zero, nothing is divided, and
  the usual variance D/n remains.

Lean: `Headline.two_more_fits` uses [`EchoFit.two_more_fits_spelled`](../lean/EchoFit/Spell.lean#L217)
for the adaptive construction under its deletion and symmetry assumptions.
`Headline.two_more_fits_clipped` bounds the correction, and `Headline.few_fits_adamw` checks the conditions
for fixed-step AdamW fine-tuning. `Headline.adaptive_beats_every_schedule` gives the
[lower bound for fits planned in advance](../lean/BlindFit/Statements.lean#L20).

The [recorded comparison](../reproduce/frozen/adaptive_vs_preset.json) pairs the methods on the same samples.
Both use the same normal critical value (1.96) and clip the covariance estimate to [0, 1.6875 D].
Each of the six settings gets equal weight. Differences use unrounded coverage rates.

| Extra fits | Adaptive coverage | Preset coverage | Adaptive minus preset | Relative width, adaptive / preset |
|---|---:|---:|---:|---:|
| 2 | 92.33% | 90.86% | +1.48 percentage points | 0.975 / 0.942 |
| 4 | 93.06% | 91.36% | +1.69 percentage points | 0.994 / 0.965 |

The command also prints paired standard errors by setting. In `spam` the differences are negative at both budgets.

## 5. Forests need no new tree

*Forests: exact deletions at any tree count.*
The trees that did not draw a row form the forest without that row. This is exact for any number of trees.

```bash
python -c "import cvtrace as cv; from sklearn.datasets import make_classification as data; from sklearn.ensemble import RandomForestClassifier as Forest; X, y = data(300, random_state=0); r = cv.cv_trace(Forest(200, random_state=0), X, 2 * y - 1); print(r.n_base_fits, r.n_extra_fits, round(r.C / r.D, 2), [round(v, 3) for v in r.interval()])"
# 5 0 0.06 [0.022, 0.05]
python -m pytest tests/test_models.py -k out_of_bag
python -m pytest tests/test_zero_retrain_sentinel.py -k trees
```

The first line prints the forests grown, the extra fits, C/D and the 95% interval.
Lean: `Headline.forest_deletions`, `Headline.forest_bias`.

## 6. All right or all wrong

*Rare-loss boundary and two-branch certificate.*
If no row is an error, or if every row is, D = 0 and the usual interval is a single point. For losses in [lo, hi],
`ZeroBridge` returns [lo, lo + (hi − lo) u] at the lower end and the mirror image [hi − (hi − lo) u, hi] at the upper
end. Here u = log(4/δ)/b while that is below 0.8, and δ = 0.05/(log log(e^e + n))² at level 95%. It counts the b rows
of one fold and not all n, because the folds can fail together.

```bash
python -c "import cvtrace as cv; z = cv.ZeroBridge((0, 1)); print([[round(v, 4) for v in z.interval([e] * 200, 0.0, 5, 40)] for e in (0.0, 1.0)])"
# [[0.0, 0.1355], [0.8645, 1.0]]
python -m pytest tests/test_zero_variance_both_ends.py
```

`cv_trace` and `echo_bar` switch to it by themselves for 0–1 losses. For any other known range pass `loss_bounds=(lo, hi)`
to them or to `interval` of a `CVProbe` result. A constant loss of unknown range is never taken for a 0–1 loss.

## 7. A learned constant against the reading

*Comparison at equal average width.*
Could one factor, learned on other data, replace the reading? Each group of data sets is left out in turn, and the
factor is chosen on the others so that both rules are equally wide there.

```bash
python -m reproduce.leave_one_group_out             # both tables
python -m reproduce.leave_one_group_out --by-group  # every group that was left out
python -m pytest tests/test_leave_one_group_out.py
```

| Left out in turn | Learned factor | Coverage, factor → one pair | Mean distance from 95% | Closer |
|---|--:|--:|--:|--:|
| 96 tabular settings, 19 groups | 1.095–1.125 | 94.08% → 94.74% | 2.27 → 0.99 | 16 of 19 |
| the same, related data sets merged | 1.080–1.125 | 94.00% → 94.74% | 2.35 → 0.99 | 13 of 15 |
| the same, without Higgs | 1.075–1.090 | 94.37% → 94.70% | 1.71 → 1.08 | 14 of 17 |
| 35 networks on tables, 6 groups | 1.045–1.075 | 92.43% → 92.34% | 3.05 → 2.99 | 2 of 6 |

The reading is closer on the tabular settings. On the 35 networks the two are level.

| Lower tail of all 206 settings | usual | usual × 1.16 | one pair | all ten pairs |
|---|--:|--:|--:|--:|
| mean of the lowest 10% (21 settings) | 84.19% | 89.30% | 90.40% | 90.62% |
| 10th percentile | 85.65% | 90.67% | 92.09% | 92.50% |

## 8. Groups and time blocks

*The unit need not be a row.* [`cvtrace.units`](../src/cvtrace/units.py) assigns
one fold per group or time block. The folds have equal numbers of units, at least two each.
`cvtrace.unit_fit` reuses the K ordinary fits and centers the unit losses at the held-out row mean.
This common center for unequal groups assumes equal expected risks across folds.

- `cvtrace.group_units` keeps each independent group together. With unequal group sizes, each used row
  still has equal weight in the estimate. The grouped guarantee assumes bounded sizes and losses.
- `cvtrace.block_units` can leave a gap of g unused rows between complete blocks. For M such blocks
  from a beta-mixing series, the additional coverage error is at most (M − 1) β(g + 1).
  A gap passed to `unit_fit` only excludes nearby training rows. That case needs separate stability
  assumptions. The target is risk over the observed periods.

The [tests](../tests/test_units.py) check the row mean, the fit count, both ways to leave gaps,
and agreement with ordinary cross-validation for singleton units. A seeded simulation checks the
estimated standard error for unequal groups. See the [usage example](API_REFERENCE.md#groups-and-time-blocks).

## 9. Correct and wrong calls

One more fit of each learner makes 1,765 more correct calls and 4 more wrong ones than the table-only rule with the same
guarantee, in 10,500 comparisons with ten folds. Against the usual interval times 1.453, which has no such guarantee, the
numbers are +22 and -4, a net difference that is not statistically distinguishable from zero: the paired 97.5% intervals per 100
comparisons, [-0.45, +0.88] and [-0.10, +0.01], contain it. In the 96 fresh settings they are -284 and -64. On two sparse
simulated benchmarks OneFit calls 78.1% and 79.7% correctly, the fixed multiple 15.2% and 16.7%, and the table-only rule none.
The script computes the intervals of every comparison from the stored estimate, variance and reading, counts, and resamples.

On the pair with an unstable network a one-sided 5% test with OneFit calls the network better in 4 of the 286 comparisons in which
it is not, and in 10 of the other 1,214. The fixed multiple does so in 15 and in 23, the usual interval in 54 and in 97.
On 600 comparisons of three stable pairs, nested cross-validation with 2,850 fits detects 222 differences, OneFit with 11
fits 195, the fixed multiple 128; 176 are detected by both of the first two. `paper_figures.py` checks every plotted number, and
with `--render-pptx` it draws the figures.

## 10. Nested least squares with an unknown signal

For one design, nested Gaussian least squares with five folds, three common and two added variables, the worst-case asymptotic
miscoverage of `onefit_bar` over added coefficients in the closed unit ball `||beta||_2 <= 1` is at most 4.358%. The programs bound
the limiting probability for all drifts `tau` in `[0, infinity)`. A fixed multiple of the usual half length needs more than 2.77 to
miss at most 5% at `beta = 0`. The
[page of the certificate](../reproduce/nested_ols_uniform_certificate.md) has the definitions and says what the bound does not
cover. A [comparison on the same data](../reproduce/xu2026_same_data_comparison.md) shows OneFit beside intervals that are
designed for such settings.

## Other results

| Result | Check | What it prints | Time |
|---|---|---|--:|
| No signal: the usual test calls useless classifiers good | `python examples/02_test_against_chance.py` | false positives at 5%: accuracy 10.3% → 5.0% with the factor 1.28, AUC 14.7% → 7.3% with 1.40 | 5 s |
| Supplementary table: is the score better than chance? | `python -m reproduce.tab3_against_chance --smoke` | small version of the table | 26 s |
| Supplementary figure: one number of a ridge fit gives C/D | `python examples/01_ridge_one_number.py` | coverage 65.0% → 92.5% | 5 s |
| | `python -m reproduce.fig2_one_number_curve --smoke` | coverage 89.1% → 93.7% over the settings | 13 s |
| Supplementary table: matched training cost | `python -m reproduce.tab2_matched_cost --smoke` | thirteen intervals in three small settings | 13 s |
| Does one more feature help? | `python examples/03_nested_feature_addition.py` | coverage 80.0% → 96.7% | 5 s |
| 96-cell suite, deployed model, networks | `python -m reproduce.suite_96cells_and_probes --smoke` | small version of each part | 29 s |
| Models kept: their disagreement bounds C | `python -m reproduce.figA_disagreement --smoke` | no point above the bound by more than two standard errors | 15 s |
| Repeated cross-validation shows the covariance between folds: `cvtrace.swap_bar` | `python -m pytest tests/test_swap_bar.py -k exact_on_average` | exact: over all data sets of small examples the mean of the reading is the covariance | 2 s |
| Few rounds, one new fold or any other splits bound it | `python -m pytest tests/test_swap_bar.py -k never_too_short` | exact: over all data sets of small examples the mean of the bound is not below the variance | 6 s |
| One more fit of each of two learners, for the numbers of rows that `cvtrace.onefit_bar` takes | `python -m pytest tests/test_onefit_range.py -k mean` | exact: over all data sets of small examples the mean of `D` plus the reading is `N` times the variance for sums of single rows, and not below it for products; `N` rows are scored | 5 s |
| Two learners: coverage, verdicts and length of seven intervals | `python -m reproduce.two_learners --smoke` | small version of every table, from runs made on the spot | 10 s |
| Runs that differ only in the seed: averaged, and what the seeds change is subtracted | `python -m pytest tests/test_seeds.py -k on_average` | exact: over all data sets and seeds of small examples the mean is not below the variance | 11 s |
| Repeated cross-validation: seven error bars in 464 settings | `python -m reproduce.repeated_rounds` | recorded: the usual bar covers 57.3% on average, `cvtrace` 96.5% | 1 s |
| Unbiasedness threshold | `python -m pytest tests/test_core_identities.py -k unbiased_at` | a reading from K fits has no bias for training sets one row smaller | 2 s |
| Fine-tuning | `python -m reproduce.finetune_two_folds --smoke` | runs the code on a tiny model | 15 s |

More theorems in Lean: `Headline.deployed` (the model refitted on all rows), `Headline.no_unbiased_estimate` (the
threshold), `Headline.four_rungs` (what is kept decides what is paid), `Headline.public_records` (comparing two runs),
`Headline.transformer` and `Headline.adamw` (fine-tuning), `Headline.any_learner` (coverage from deletions).

- What the usual interval leaves out is a slope times a reciprocity: `Headline.slope_times_reciprocity`, bounded by one
  correlation in `Headline.omitted_covariance_le_envelope`, a bound attained in `Headline.envelope_attained`.
- One more fit planned in advance, on a second split of the rows or on one fold without some of its rows, gives a
  variance estimate that is never too short on average: `Headline.swap_never_short`,
  `Headline.any_second_split_never_short_own_seeds`, `Headline.planned_refit_never_short`. The same holds for the
  difference of two learners (`Headline.swap_never_short_difference`), and with rows that are only trained on, any
  second split with suitable weights, and seeds that depend on each other in any way
  (`Headline.coupled_fits_never_short`). If the second split takes equally many rows from every fold,
  `Headline.swap_surplus` gives the exact amount by which the mean of the estimate exceeds the variance.
- How often the interval from one more fit misses: `Headline.swap_interval_covers` gives an explicit bound for such a
  split. That the error is within ε of a normal law, and that the standard deviation of the estimate is at most c times
  its mean, are hypotheses of this theorem. They are not proved for a learner.
- A smaller estimate from the same fit, with a concave bound in place of a line: for every sample its ratio to the true
  variance is at least the smaller one of the two ratios of its readings to their means
  (`Headline.envelope_reading_mean`). Its mean can be below the true variance
  (`Headline.envelope_reading_short_example`).
- How large C can be, in the limit of many rows, if one or two correlations of models with common training rows are
  known: `Headline.one_reading`, `Headline.two_readings_log`, `Headline.two_limits_solved`. The passage from finitely
  many rows to this limit is not proved in Lean.
- Without another fit: a nonnegative variance estimate that reads only the held-out losses and is never too short on
  average has, for some population, a mean of nearly 1 + μ_{K,b} times the true variance
  (`Headline.nonneg_estimate_must_widen`). The usual estimate times 1 + μ_{K,b} is never too short on average if
  training treats all rows alike (`Headline.widened_estimate_never_short`). Two populations can give exactly the same
  law of the losses and different values of C. If all fits share one seed, these can be any two values strictly between
  −D and μ_{K,b} D (`Headline.same_table_any_covariance`); for a learner without randomness, any values strictly between
  −D and D (`Headline.same_table_no_seed`); with zero-one losses and a learner without randomness they can differ by
  (K − 1)/(22 K²) or more for every fold size (`Headline.zero_one_same_table`).
- The length of an interval without another fit: for a learner made for this purpose, a confidence set from the held-out
  losses that covers with the nominal probability on one population is on another one, on average, at least
  √(1 + μ_{K,b}) − η times as long as the textbook interval, which is valid there up to η
  (`Headline.price_constant`). For five folds the factor is at least 1.639 (`Headline.five_fold_price`).
- The corrected t interval for repeated cross-validation, if all models have the same risk and share one seed: the mean
  of its variance estimate, and the exact condition for it to be large enough (`Headline.corrected_t_any_plan`).
- How short an interval can be: `Headline.half_width_ge_of_covariances` proves one step of the
  [certificate for the expected length](../reproduce/lower_bound_certificate.md), from numerical bounds on the covariance
  matrices of two jointly normal models to a mean length. The numerical bounds are hypotheses in Lean.
  `Headline.half_width_ge_even_folds` verifies such bounds for two explicit covariance matrices, for ten folds and a new
  held-out set with twenty rows from every fold: a bar that misses with probability at most 5% under the second law has
  under the first one a mean of at least 2.06 times the uncorrected half width. That the two laws come from learners is
  not proved in Lean.
- Two models with two or more common test rows show the covariance of their errors: `Headline.double_difference`, and
  for weighted sums of many models `Headline.variance_of_shared_tests`. For repeated cross-validation Lean checks the
  reading from two-way tables when every cell of two rounds has the same number of rows
  (`Headline.two_way_tables_own_seeds`, `Headline.two_way_tables_read_variance`), and for `K ≥ 3` folds of one size with
  cells of different sizes, each of two rows or more, the bar for uneven cells (`Headline.any_folds_read_their_variance`).
  The leverage-weighted reading that `swap_bar` uses when the cells differ in size is a paper proof; its mean can be
  short by a term of order 1/n.
- Labels without signal: `Headline.no_signal_class_means` (the factor √(1 + 2/π) ≈ 1.28 for the nearest-class-mean rule
  with normal features) and `Headline.no_signal_selection`.
- One more fit planned after the held-out losses are read: `Headline.one_more_fit`, `Headline.last_fit`.
- Contracting training steps and choices made during training: `Headline.constant_step_coverage`,
  `Headline.frozen_coverage`, `Headline.any_stopping_rule`.

## Checking the proofs

```bash
cd lean && bash scripts/fetch_vendor_deps.sh && lake exe cache get && lake build
lake env bash scripts/check.sh 8              # axioms, and two kernels
```

[BUILD.md](../lean/BUILD.md) gives the versions, the time and the disk space. For the opposite direction, from a theorem
to its function, see [THEOREM-MAP.md](../lean/THEOREM-MAP.md).

The [Lean 4 library](../lean/README.md) contains 1,436 modules in 25 sub-libraries, 267,475 lines and 13,623
explicitly written theorems and lemmas. The [axiom audit](../lean/logs/axioms.txt) reports 0 custom axioms, and no
proof uses `sorry`. Lean's kernel accepts 1,439 of 1,439 modules, and the independent kernel `nanoda` accepts 16,239
theorems of the library with everything they use, 114,228 declarations.
[`lean/Headline.lean`](../lean/Headline.lean) restates 106 headline theorems; 78 of them are stated with Mathlib
definitions only. [`lean/TRUST.md`](../lean/TRUST.md) locates all 446 definitions used in the other statements, and the
[Lean index](LEAN_INDEX.md) links every headline theorem to its line. Some Lean
statements are narrower than the general analytical formulations, for example linear subnetworks instead of smooth activations. The
comments in `lean/Headline.lean` say what exactly is proved.

## What no command here shows

- *Training objective kept secret at one step* is proved in Lean (`Headline.hidden_objective`,
  `Headline.hidden_objective_returned`) and has no program.
- Coverage theorems speak about n → ∞. The simulations illustrate them at one size.
- The tables on real data need `--full --download`. [`reproduce/README.md`](../reproduce/README.md) has the commands.
