# Lean index

The [Lean 4 library](../lean/README.md) has 1,436 modules in 25 sub-libraries, with 267,475 lines and 13,623
explicitly written theorems and lemmas. [`lean/Headline.lean`](../lean/Headline.lean) restates 106 headline theorems.
[`lean/THEOREM-MAP.md`](../lean/THEOREM-MAP.md) describes each of them and names the function it is about, and the
[trust tables](../lean/TRUST.md) give the source location of each of the 446 definitions used in their statements.
This page links every headline theorem to its line in `Headline.lean`, in the order and under the headings of
that file, and names the sub-library that proves it. The last column counts the definitions of the library that
the statement uses, as listed in the trust tables; 78 of the 106 statements use none and need Mathlib only.

The [axiom audit](../lean/logs/axioms.txt) finds 0 custom axioms and the library contains no `sorry`.
Lean's kernel accepts 1,439 of 1,439 modules ([`leanchecker`](../lean/logs/leanchecker.txt)), and the independent
kernel [`nanoda`](../lean/logs/nanoda.txt) accepts 16,239 theorems of the library with everything they use, 114,228
declarations.

## What the textbook error bar omits: slope times reciprocity

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.slope_times_reciprocity` | [Headline.lean:127](../lean/Headline.lean#L127) | `Reciprocity/` | 0 |
| `Headline.slope_times_reciprocity_own_seeds` | [Headline.lean:183](../lean/Headline.lean#L183) | `Reciprocity/` | 0 |
| `Headline.shared_rows_curve` | [Headline.lean:233](../lean/Headline.lean#L233) | `Reciprocity/` | 0 |
| `Headline.omitted_covariance_le_envelope` | [Headline.lean:267](../lean/Headline.lean#L267) | `Reciprocity/` | 0 |
| `Headline.omitted_covariance_le_envelope_row_randomness` | [Headline.lean:319](../lean/Headline.lean#L319) | `Reciprocity/` | 0 |
| `Headline.envelope_attained` | [Headline.lean:370](../lean/Headline.lean#L370) | `Reciprocity/` | 0 |
| `Headline.omitted_covariance_large_folds` | [Headline.lean:408](../lean/Headline.lean#L408) | `Reciprocity/` | 0 |
| `Headline.any_resampling_scheme` | [Headline.lean:448](../lean/Headline.lean#L448) | `Reciprocity/` | 0 |

## Two models that share test rows show the covariance of their errors

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.double_difference` | [Headline.lean:501](../lean/Headline.lean#L501) | `DoubleDifference/` | 0 |
| `Headline.variance_of_shared_tests` | [Headline.lean:542](../lean/Headline.lean#L542) | `DoubleDifference/` | 0 |

## Repeated cross-validation reads its own variance

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.any_folds_read_their_variance` | [Headline.lean:590](../lean/Headline.lean#L590) | `DoubleDifference/` | 0 |
| `Headline.two_way_tables_own_seeds` | [Headline.lean:662](../lean/Headline.lean#L662) | `DoubleDifference/` | 0 |
| `Headline.two_way_tables_read_variance` | [Headline.lean:723](../lean/Headline.lean#L723) | `DoubleDifference/` | 0 |
| `Headline.repeated_folds_read_their_variance` | [Headline.lean:784](../lean/Headline.lean#L784) | `DoubleDifference/` | 0 |
| `Headline.weights_exist_unique` | [Headline.lean:836](../lean/Headline.lean#L836) | `DoubleDifference/` | 0 |
| `Headline.quadratic_forms_unbiased` | [Headline.lean:869](../lean/Headline.lean#L869) | `DoubleDifference/` | 0 |
| `Headline.least_noise` | [Headline.lean:904](../lean/Headline.lean#L904) | `DoubleDifference/` | 0 |
| `Headline.repeated_folds_ledger` | [Headline.lean:948](../lean/Headline.lean#L948) | `DoubleDifference/` | 0 |
| `Headline.two_rounds_read_their_variance` | [Headline.lean:998](../lean/Headline.lean#L998) | `DoubleDifference/` | 0 |
| `Headline.two_rounds_double_difference` | [Headline.lean:1056](../lean/Headline.lean#L1056) | `DoubleDifference/` | 0 |
| `Headline.two_way_table_double_difference` | [Headline.lean:1097](../lean/Headline.lean#L1097) | `DoubleDifference/` | 0 |

## What the corrected t interval of repeated cross-validation reads

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.corrected_t_any_plan` | [Headline.lean:1138](../lean/Headline.lean#L1138) | `DoubleDifference/` | 0 |

## What the loss table alone says about the variance

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.nonneg_estimate_must_widen` | [Headline.lean:1190](../lean/Headline.lean#L1190) | `PriceLean/` | 0 |
| `Headline.table_estimate_must_widen_unbounded` | [Headline.lean:1236](../lean/Headline.lean#L1236) | `PriceLean/` | 0 |
| `Headline.widened_estimate_never_short` | [Headline.lean:1272](../lean/Headline.lean#L1272) | `PriceLean/` | 0 |
| `Headline.same_table_any_covariance` | [Headline.lean:1311](../lean/Headline.lean#L1311) | `PriceLean/` | 0 |
| `Headline.same_table_no_seed` | [Headline.lean:1356](../lean/Headline.lean#L1356) | `PriceLean/` | 0 |
| `Headline.leave_one_out_same_table` | [Headline.lean:1395](../lean/Headline.lean#L1395) | `PriceLean/` | 0 |
| `Headline.zero_one_same_table` | [Headline.lean:1429](../lean/Headline.lean#L1429) | `PriceLean/` | 0 |
| `Headline.same_table_different_variance` | [Headline.lean:1465](../lean/Headline.lean#L1465) | `PriceLean/` | 0 |
| `Headline.omitted_covariance_not_estimable` | [Headline.lean:1499](../lean/Headline.lean#L1499) | `PriceLean/` | 0 |

## How much longer an interval from the loss table alone must be

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.price_constant` | [Headline.lean:1549](../lean/Headline.lean#L1549) | `PriceLean/` | 22 |
| `Headline.five_fold_price` | [Headline.lean:1574](../lean/Headline.lean#L1574) | `PriceLean/` | 20 |

## Keeping the training run or only the loss table: exact prices

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.widths` | [Headline.lean:1606](../lean/Headline.lean#L1606) | `PolyPrice/` | 58 |
| `Headline.main` | [Headline.lean:1653](../lean/Headline.lean#L1653) | `PolyPrice/` | 62 |
| `Headline.textbook_interval` | [Headline.lean:1697](../lean/Headline.lean#L1697) | `PolyPrice/` | 50 |
| `Headline.exact_price` | [Headline.lean:1721](../lean/Headline.lean#L1721) | `PolyPrice/` | 41 |
| `Headline.price_in_true_width` | [Headline.lean:1737](../lean/Headline.lean#L1737) | `PolyPrice/` | 39 |

## What is kept determines what is paid

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.four_rungs` | [Headline.lean:1776](../lean/Headline.lean#L1776) | `Ladder/` | 105 |

## One training objective withheld

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.hidden_objective` | [Headline.lean:1818](../lean/Headline.lean#L1818) | `Secret/` | 0 |
| `Headline.hidden_objective_returned` | [Headline.lean:1900](../lean/Headline.lean#L1900) | `Secret/` | 0 |

## Two steps of gradient descent attain the ceiling

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.two_steps` | [Headline.lean:1993](../lean/Headline.lean#L1993) | `PriceLean/` | 0 |
| `Headline.two_steps_any_width` | [Headline.lean:2037](../lean/Headline.lean#L2037) | `PriceLean/` | 24 |

## A public deterministic rule, all labels and all held-out predictions

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.open_rule` | [Headline.lean:2068](../lean/Headline.lean#L2068) | `OpenPrice/` | 0 |
| `Headline.open_rule_fixed_n` | [Headline.lean:2154](../lean/Headline.lean#L2154) | `OpenPrice/` | 0 |

## Training to zero error, all labels and all predictions

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.trained_to_zero` | [Headline.lean:2226](../lean/Headline.lean#L2226) | `OpenInterp/` | 0 |

## The order of training determines the price

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.price_by_order` | [Headline.lean:2340](../lean/Headline.lean#L2340) | `PolyPrice/` | 42 |
| `Headline.main_index_order` | [Headline.lean:2378](../lean/Headline.lean#L2378) | `PolyPrice/` | 61 |

## The model trained on all data

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.deployed` | [Headline.lean:2438](../lean/Headline.lean#L2438) | `PolyPrice/` | 77 |

## What the data of one run cannot give

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.no_unbiased_estimate` | [Headline.lean:2490](../lean/Headline.lean#L2490) | `CVNet/` | 15 |

## Labels without signal

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.no_signal` | [Headline.lean:2520](../lean/Headline.lean#L2520) | `NoSignal/` | 0 |
| `Headline.no_signal_class_means` | [Headline.lean:2575](../lean/Headline.lean#L2575) | `NoSignal/` | 0 |
| `Headline.no_signal_selection` | [Headline.lean:2628](../lean/Headline.lean#L2628) | `NoSignal/` | 0 |
| `Headline.no_signal_selection_attained` | [Headline.lean:2680](../lean/Headline.lean#L2680) | `NoSignal/` | 0 |

## An arbitrary learner

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.any_learner` | [Headline.lean:2727](../lean/Headline.lean#L2727) | `CVNet/` | 0 |

## Stable training for any number of steps

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.stable_training` | [Headline.lean:2796](../lean/Headline.lean#L2796) | `CVNet/` | 32 |
| `Headline.stable_training_one_round` | [Headline.lean:2820](../lean/Headline.lean#L2820) | `CVNet/` | 45 |
| `Headline.constant_step` | [Headline.lean:2867](../lean/Headline.lean#L2867) | `Freeze/` | 0 |
| `Headline.constant_step_coverage` | [Headline.lean:2930](../lean/Headline.lean#L2930) | `Freeze/` | 0 |

## Choices made during training: stopping times and tuned quantities

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.frozen_coverage` | [Headline.lean:3000](../lean/Headline.lean#L3000) | `Freeze/` | 0 |
| `Headline.any_stopping_rule` | [Headline.lean:3095](../lean/Headline.lean#L3095) | `Freeze/` | 0 |
| `Headline.any_stopping_time` | [Headline.lean:3180](../lean/Headline.lean#L3180) | `Freeze/` | 0 |

## One more fit planned in advance is never too short on average

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.swap_never_short` | [Headline.lean:3257](../lean/Headline.lean#L3257) | `Reciprocity/` | 0 |
| `Headline.any_second_split_never_short_own_seeds` | [Headline.lean:3310](../lean/Headline.lean#L3310) | `Reciprocity/` | 0 |
| `Headline.any_second_split_never_short_same_draws` | [Headline.lean:3362](../lean/Headline.lean#L3362) | `Reciprocity/` | 0 |
| `Headline.planned_refit_never_short` | [Headline.lean:3412](../lean/Headline.lean#L3412) | `Reciprocity/` | 0 |
| `Headline.swap_never_short_difference` | [Headline.lean:3469](../lean/Headline.lean#L3469) | `Reciprocity/` | 0 |
| `Headline.coupled_fits_never_short` | [Headline.lean:3530](../lean/Headline.lean#L3530) | `Reciprocity/` | 0 |
| `Headline.coupled_fits_never_short_equal_weights` | [Headline.lean:3579](../lean/Headline.lean#L3579) | `Reciprocity/` | 0 |
| `Headline.same_law_of_seed` | [Headline.lean:3631](../lean/Headline.lean#L3631) | `Reciprocity/` | 0 |

## How often the interval with one more fit misses, and how much it reads in excess

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.reading_covers` | [Headline.lean:3655](../lean/Headline.lean#L3655) | `Reciprocity/` | 0 |
| `Headline.reading_covers_of_spread` | [Headline.lean:3675](../lean/Headline.lean#L3675) | `Reciprocity/` | 0 |
| `Headline.swap_interval_covers` | [Headline.lean:3707](../lean/Headline.lean#L3707) | `Reciprocity/` | 0 |
| `Headline.row_components` | [Headline.lean:3753](../lean/Headline.lean#L3753) | `Reciprocity/` | 0 |
| `Headline.swap_surplus` | [Headline.lean:3801](../lean/Headline.lean#L3801) | `Reciprocity/` | 0 |

## Another variance estimate from one more fit: the envelope reading

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.envelope_reading_mean` | [Headline.lean:3879](../lean/Headline.lean#L3879) | `Reciprocity/` | 0 |
| `Headline.envelope_reading_short_example` | [Headline.lean:3943](../lean/Headline.lean#L3943) | `Reciprocity/` | 0 |

## How large the missing covariance can be for one or two readings, in the limit of many rows

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.one_reading` | [Headline.lean:3998](../lean/Headline.lean#L3998) | `WorstCase/` | 0 |
| `Headline.two_readings_log` | [Headline.lean:4025](../lean/Headline.lean#L4025) | `WorstCase/` | 0 |
| `Headline.two_limits_solved` | [Headline.lean:4057](../lean/Headline.lean#L4057) | `WorstCase/` | 0 |

## A lower bound on the mean length, from conditions on two covariance matrices

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.half_width_ge` | [Headline.lean:4092](../lean/Headline.lean#L4092) | `LengthBound/` | 0 |
| `Headline.half_width_ge_any_placement` | [Headline.lean:4125](../lean/Headline.lean#L4125) | `LengthBound/` | 0 |
| `Headline.quartic_le_least` | [Headline.lean:4157](../lean/Headline.lean#L4157) | `LengthBound/` | 0 |
| `Headline.half_width_ge_number` | [Headline.lean:4176](../lean/Headline.lean#L4176) | `LengthBound/` | 0 |
| `Headline.half_width_ge_of_covariances` | [Headline.lean:4224](../lean/Headline.lean#L4224) | `LengthBound/` | 0 |

## A lower bound on the mean length for two explicit covariance matrices

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.half_width_ge_even_folds` | [Headline.lean:4284](../lean/Headline.lean#L4284) | `LengthBound/` | 0 |

## Two more fits of a black box

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.two_more_fits` | [Headline.lean:4333](../lean/Headline.lean#L4333) | `EchoFit/` | 0 |
| `Headline.two_more_fits_clipped` | [Headline.lean:4418](../lean/Headline.lean#L4418) | `EchoFit/` | 0 |
| `Headline.few_fits_adamw` | [Headline.lean:4515](../lean/Headline.lean#L4515) | `EchoFit/` | 100 |
| `Headline.adaptive_beats_every_schedule` | [Headline.lean:4542](../lean/Headline.lean#L4542) | `BlindFit/` | 0 |
| `Headline.one_more_fit` | [Headline.lean:4644](../lean/Headline.lean#L4644) | `OneFit/` | 0 |
| `Headline.one_more_fit_clipped` | [Headline.lean:4722](../lean/Headline.lean#L4722) | `OneFit/` | 0 |
| `Headline.last_fit` | [Headline.lean:4809](../lean/Headline.lean#L4809) | `OneFit/` | 0 |
| `Headline.one_fit_line` | [Headline.lean:4894](../lean/Headline.lean#L4894) | `OneFit/` | 0 |

## Random forests: the deletions are already there

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.forest_deletions` | [Headline.lean:4996](../lean/Headline.lean#L4996) | `CVNet/` | 30 |
| `Headline.forest_bias` | [Headline.lean:5021](../lean/Headline.lean#L5021) | `CVNet/` | 26 |

## Reading the correction from a single training pass

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.single_pass` | [Headline.lean:5052](../lean/Headline.lean#L5052) | `CVNet/` | 39 |
| `Headline.single_pass_unbounded` | [Headline.lean:5090](../lean/Headline.lean#L5090) | `CVNet/` | 48 |
| `Headline.two_folds` | [Headline.lean:5117](../lean/Headline.lean#L5117) | `CVNet/` | 47 |
| `Headline.main_two_folds` | [Headline.lean:5165](../lean/Headline.lean#L5165) | `PolyPrice/` | 82 |
| `Headline.transformer` | [Headline.lean:5216](../lean/Headline.lean#L5216) | `CVNet/` | 84 |
| `Headline.adamw` | [Headline.lean:5253](../lean/Headline.lean#L5253) | `CVNet/` | 90 |

## Comparing two training runs from public records

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.public_records` | [Headline.lean:5301](../lean/Headline.lean#L5301) | `PubRecord/` | 85 |
| `Headline.price_curve` | [Headline.lean:5348](../lean/Headline.lean#L5348) | `PubRecord/` | 43 |

## The loss table of a second-moment learner carries only its fold means

| Theorem | Declaration | Sub-library | Definitions |
|---|---|---|--:|
| `Headline.table_from_fold_means` | [Headline.lean:5373](../lean/Headline.lean#L5373) | `CVNet/` | 12 |
| `Headline.length_from_fold_means` | [Headline.lean:5399](../lean/Headline.lean#L5399) | `CVNet/` | 11 |

## Scope of the repeated cross-validation theorems

`DoubleDifference/` proves that the double difference of two models with two or more common test rows has the
covariance of their errors as its mean (`Headline.double_difference`), and the resulting unbiased variance estimate
for weighted sums of many models (`Headline.variance_of_shared_tests`). For repeated cross-validation it proves the
reading from the two-way tables when every cell of two rounds has the same number of rows, with separate seeds
(`Headline.two_way_tables_own_seeds`) and with one seed (`Headline.two_way_tables_read_variance`), and, for `K ≥ 3`
folds of one size whose cells differ in size but have two rows or more, the bar for uneven cells
(`Headline.any_folds_read_their_variance`). The mean of each of these three readings is at least the true variance.
For the corrected `t` interval it proves the exact mean of the variance estimate, and the exact condition for this mean
to be at least the true variance, for every plan that is fixed or drawn without a look at the data, if all models have
the same risk and share one seed (`Headline.corrected_t_any_plan`).
The leverage-weighted reading that `swap_bar` uses when the cells differ in size is proved on paper only; its mean can
be short by a term of order 1/n. Coverage of the intervals is not formalized.
