# Theorems and functions

One row for each of the 106 main theorems, in the order and under the headings of [`Headline.lean`](Headline.lean).

* **Theorem.** The full name is `Headline.` and this name. The link leads to the statement.
* **Proof.** The module that proves it.
* **Content.** What the theorem says, in one sentence. The comment above the statement says it in full, with all conditions.
* **In the package.** The function of the Python package that computes the quantity of the theorem, or that follows the
  method the theorem is about. A dash means that there is no such function; a constant, a script or a test that
  belongs to the theorem is then given in brackets.

`K` folds have `b` rows each, `n = K b`. `D` is the variance within the folds, which the textbook interval uses, and `C`
the covariance between the folds, which it omits. `μ = μ_{K,b}` is the greatest possible value of `C / D` for training
that treats all rows alike, and `μ_K = (K-1) ((K-2)/(K-1))^{K-2}` its limit for large folds. The number `c` is `1` for one
training step and `μ_K` for two or more.

[CLAIM_TO_CODE_MAP.md](../docs/CLAIM_TO_CODE_MAP.md) goes the other way, from the results of the paper to code and theorems.


## What the textbook error bar omits: slope times reciprocity

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`slope_times_reciprocity`](Headline.lean#L127) | [`Reciprocity.HeadlineSlope`](Reciprocity/HeadlineSlope.lean) | every learner that is symmetric in its training rows, every sample size, no stability: the covariance missing from the textbook interval is `L = (K-1)b` times the mean product of the two effects that a pair of rows have on each other's losses; it is at most `L` times the mean squared effect, and this is the slope of the shared-rows curve at the overlap `(K-2)b` of two folds | — |
| [`slope_times_reciprocity_own_seeds`](Headline.lean#L183) | [`Reciprocity.HeadlineOwnSlope`](Reciprocity/HeadlineOwnSlope.lean) | the same if every fit draws its own randomness and the model depends on the order of its rows, as with minibatches or the bootstrap; only the loss averaged over this randomness has to be symmetric | — |
| [`shared_rows_curve`](Headline.lean#L233) | [`Reciprocity.HeadlineCurve`](Reciprocity/HeadlineCurve.lean) | the covariance of the losses of two models at a new row, as a function of the number of training rows they share, is nonnegative, nondecreasing and convex | — |
| [`omitted_covariance_le_envelope`](Headline.lean#L267) | [`Reciprocity.HeadlineEnvelope`](Reciprocity/HeadlineEnvelope.lean) | one correlation bounds the missing covariance: if the losses of two models that share `c` training rows have correlation `ρ`, it is at most `A(ρ) D` for every concave function `A` that lies above explicit points | `cvtrace.swap_bar` with `method="curve"`; `cvtrace.size.size_envelope` is the curve for a fit without some of its rows |
| [`omitted_covariance_le_envelope_row_randomness`](Headline.lean#L319) | [`Reciprocity.HeadlineRowEnvelope`](Reciprocity/HeadlineRowEnvelope.lean) | the same bound when all fits share one source of randomness that refers to the rows, such as one random state, one order of presentation or one table of bootstrap draws; the only symmetry assumed is that a renaming of the rows can be undone by a change of the randomness that preserves its law | the same, for learners with a fixed random state |
| [`envelope_attained`](Headline.lean#L370) | [`Reciprocity.HeadlineAttained`](Reciprocity/HeadlineAttained.lean) | the least function of this kind is attained at every `ρ` in `[0,1]`, by symmetric learners with losses in `[0,1]` | — |
| [`omitted_covariance_large_folds`](Headline.lean#L408) | [`Reciprocity.HeadlineLimit`](Reciprocity/HeadlineLimit.lean) | for `K ≥ 3` large folds the missing covariance is at most `(ρ log ρ / (q log q) + ε) D` in absolute value, with `q = (K-2)/(K-1)` and `ρ` the correlation of the losses of two fold models at a new row; for any `ε > 0`, and for all learners and all data laws at once | — (the package uses the curve for the actual number of rows) |
| [`any_resampling_scheme`](Headline.lean#L448) | [`Reciprocity.HeadlineScheme`](Reciprocity/HeadlineScheme.lean) | any finite number of models, trained on preset sets of rows of the same size and scored on preset rows, for example repeated cross-validation: the variance of a weighted sum of their centred held-out losses has three parts, from the squared weights, from the rows that two models both score, and from the pairs of rows that lie in each other's training sets; all other pairs contribute nothing | `cvtrace.swap_bar`, called with a table of training sets, reads these parts |

## Two models that share test rows show the covariance of their errors

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`double_difference`](Headline.lean#L501) | [`DoubleDifference.HeadlineTwoModels`](DoubleDifference/HeadlineTwoModels.lean) | two models, each with a loss that is any square integrable function of its training rows, a seed and the scored row, tested on at least two common rows: an explicit function of the test losses has exactly the covariance of the two errors as its mean, for every sample size, without symmetry and without stability | — (`cvtrace.swap_bar` with `method="read"` applies it to repeated cross-validation) |
| [`variance_of_shared_tests`](Headline.lean#L542) | [`DoubleDifference.HeadlineManyModels`](DoubleDifference/HeadlineManyModels.lean) | any finite number of models, with weights fixed in advance: if any two test sets share at least two rows, the variance of the weighted error has an exactly unbiased estimate | — |

## Repeated cross-validation reads its own variance

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`any_folds_read_their_variance`](Headline.lean#L590) | [`DoubleDifference.HeadlineAnyFolds`](DoubleDifference/HeadlineAnyFolds.lean) | repeated `K`-fold cross-validation, `K ≥ 3`, with any folds of one size, for example drawn at random, such that two folds of different rounds share at least two rows: an explicit estimate from the losses alone has a mean of at least the true variance, with an excess of at most `2 E B̂ / R` after `R` rounds, where `B̂` is computed from the same losses; every fit may draw its own randomness and depend on the order of its rows | — (for cells of different sizes `cvtrace.swap_bar` uses another reading, weighted by leverage; this is a paper proof) |
| [`two_way_tables_own_seeds`](Headline.lean#L662) | [`DoubleDifference.HeadlineTableOwnSeeds`](DoubleDifference/HeadlineTableOwnSeeds.lean) | the balanced case for every `K ≥ 2`, in which all cells of two rounds have the same size: the estimate needs only the mean squares within the cells and of the interaction in the two-way tables of the loss differences | `cvtrace.swap_bar` with `method="read"`, cells of equal size |
| [`two_way_tables_read_variance`](Headline.lean#L723) | [`DoubleDifference.HeadlineTable`](DoubleDifference/HeadlineTable.lean) | the same for symmetric learners with one common seed | `cvtrace.swap_bar` with `method="read"`, cells of equal size |
| [`repeated_folds_read_their_variance`](Headline.lean#L784) | [`DoubleDifference.HeadlineRepeatedFolds`](DoubleDifference/HeadlineRepeatedFolds.lean) | the same setting, read by one quadratic form of the losses with two weights that depend on the plan alone | — (for two rounds the same number as the two-way table) |
| [`weights_exist_unique`](Headline.lean#L836) | [`DoubleDifference.HeadlineWeights`](DoubleDifference/HeadlineWeights.lean) | these two weights exist and are unique for every balanced plan, and the normalising constant is positive | — |
| [`quadratic_forms_unbiased`](Headline.lean#L869) | [`DoubleDifference.HeadlineUnbiasedForms`](DoubleDifference/HeadlineUnbiasedForms.lean) | the whole class of quadratic forms to which this one belongs is unbiased for the covariance between two rounds, for every learner | — |
| [`least_noise`](Headline.lean#L904) | [`DoubleDifference.HeadlineLeastNoise`](DoubleDifference/HeadlineLeastNoise.lean) | if the loss is a row effect plus independent noise of variance `v`, the form with the two weights has the variance `2 v² / N`, and no form of the class has a smaller one | — |
| [`repeated_folds_ledger`](Headline.lean#L948) | [`DoubleDifference.HeadlineLedger`](DoubleDifference/HeadlineLedger.lean) | the variance of repeated cross-validation as a sum of four parts, and what the two readings from the losses estimate | — |
| [`two_rounds_read_their_variance`](Headline.lean#L998) | [`DoubleDifference.HeadlineTwoRounds`](DoubleDifference/HeadlineTwoRounds.lean) | two rounds: the covariance between the rounds is read as minus one half of a double difference of four averages | `cvtrace.swap_bar` with `method="read"`, two rounds; the term with the double difference is cut off at zero |
| [`two_rounds_double_difference`](Headline.lean#L1056) | [`DoubleDifference.HeadlineSameReading`](DoubleDifference/HeadlineSameReading.lean) | for two rounds the quadratic form and the double difference are the same number for every table of losses, and `1/N` is the sum of the reciprocals of the four numbers of pairs | — |
| [`two_way_table_double_difference`](Headline.lean#L1097) | [`DoubleDifference.HeadlineTableForm`](DoubleDifference/HeadlineTableForm.lean) | the double difference is computed from a two-way table, without forming pairs of rows | `cvtrace.swap_bar` with `method="read"` computes it in this way |

## What the corrected t interval of repeated cross-validation reads

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`corrected_t_any_plan`](Headline.lean#L1138) | [`DoubleDifference.HeadlineCorrectedT`](DoubleDifference/HeadlineCorrectedT.lean) | the corrected `t` interval for `R ≥ 1` rounds of `K` folds, for plans that are fixed or random and independent of the data, if all fits share one seed and all models have one risk: the true variance, the mean of the variance estimate, and the exact condition under which this mean is at least the true variance | `cvtrace.baselines.corrected_resampled_t`; for one round `cvtrace.baselines.nadeau_bengio_t` |

## What the loss table alone says about the variance

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`nonneg_estimate_must_widen`](Headline.lean#L1190) | [`PriceLean.HeadlineAnyEstimate`](PriceLean/HeadlineAnyEstimate.lean) | without another fit: one symmetric learner without randomness and two populations with the same `D` whose loss tables have nearly the same law; every nonnegative variance estimate from the table that is large enough on average for one of them has a mean of at least `(1 + μ - η) D` for the other, where the true variance is `D` | — (the constant `μ` is `cvtrace.mu_bound`) |
| [`table_estimate_must_widen_unbounded`](Headline.lean#L1236) | [`PriceLean.HeadlineSameTable`](PriceLean/HeadlineSameTable.lean) | the same for every real-valued estimate, bounded or not; here the fits share one seed, which the estimate does not read | — (the constant `μ` is `cvtrace.mu_bound`) |
| [`widened_estimate_never_short`](Headline.lean#L1272) | [`PriceLean.HeadlineTable`](PriceLean/HeadlineTable.lean) | the within-fold estimate times `1 + μ` has a mean of at least the true variance, for every symmetric learner, every data law and folds of at least two rows | `cvtrace.baselines.table_only_worst_case_mu` |
| [`same_table_any_covariance`](Headline.lean#L1311) | [`PriceLean.HeadlineSameTable`](PriceLean/HeadlineSameTable.lean) | one learner with a common seed and two populations: the loss tables have exactly the same law, and the missing covariances are any two given numbers strictly between `-D` and `μ D`; for every fold size | — |
| [`same_table_no_seed`](Headline.lean#L1356) | [`PriceLean.HeadlineNoSeed`](PriceLean/HeadlineNoSeed.lean) | one learner without randomness, for every number of folds and every fold size: populations with one and the same law of the loss table and the same `D`, one for every value of the missing covariance from `-c₁ D` to `c₁ D`, for any `c₁ < 1` | — |
| [`leave_one_out_same_table`](Headline.lean#L1395) | [`PriceLean.HeadlineLeaveOneOut`](PriceLean/HeadlineLeaveOneOut.lean) | leave-one-out and one learner without randomness: populations with one and the same law of the loss table and the same `D`, one for every value of the missing covariance from `c₀ D` up to its greatest value `(K-1) D`, for any `c₀ > -1` | — |
| [`zero_one_same_table`](Headline.lean#L1429) | [`PriceLean.HeadlineZeroOne`](PriceLean/HeadlineZeroOne.lean) | zero-one losses and one learner without randomness, for every number of folds and every fold size: two populations with exactly the same law of the loss table and the same `D ≤ 1/4`, whose missing covariances and true variances differ by at least `(K-1)/(22 K²)` | — |
| [`same_table_different_variance`](Headline.lean#L1465) | [`PriceLean.HeadlineTable`](PriceLean/HeadlineTable.lean) | the simplest example, leave-one-out with fair signs: two learners with the same law of the loss table, whose true variances are `(K+1)/K` and `1/K` | — |
| [`omitted_covariance_not_estimable`](Headline.lean#L1499) | [`PriceLean.HeadlineTable`](PriceLean/HeadlineTable.lean) | no function of the loss table and of independent random numbers estimates the missing covariance: for one of two populations with the same `D` it is off by at least `(1 + μ - δ) D / 2` with probability at least `(1 - ε)/2` | — |

## How much longer an interval from the loss table alone must be

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`price_constant`](Headline.lean#L1549) | [`PriceLean.Final`](PriceLean/Final.lean) | without another fit, for every number of folds, every fold size, every level `α` and every `η > 0`: one symmetric learner without randomness and two populations with the same `D`; a confidence set from the loss table and independent random numbers that covers `R̄` with probability at least `1 - α` on one of them has on the other one a mean length of at least `√(1 + μ) - η` times that of the textbook interval, which is valid there up to `η` | — (the constant `μ` is `cvtrace.mu_bound`) |
| [`five_fold_price`](Headline.lean#L1574) | [`PriceLean.Final`](PriceLean/Final.lean) | the case of five folds: at least `1.639` times, for every fold size | — (the constant is `cvtrace.mu_limit` at five folds) |

## Keeping the training run or only the loss table: exact prices

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`widths`](Headline.lean#L1606) | [`PolyPrice.Widen`](PolyPrice/Widen.lean) | in units of the true width: at least `√(1+c) - ε` from loss tables, `1 ± ε` from the recorded runs | for the training run: `cvtrace.cvprobe.CVProbe`, `cvtrace.torch.StreamingProbe` |
| [`main`](Headline.lean#L1653) | [`PolyPrice.Headline`](PolyPrice/Headline.lean) | the same in one statement with uniform validity on the class and with an interval that attains the factor | for the training run: `cvtrace.cvprobe.CVProbe`, `cvtrace.torch.StreamingProbe` |
| [`textbook_interval`](Headline.lean#L1697) | [`PolyPrice.Usual`](PolyPrice/Usual.lean) | loss tables cannot tell two populations apart; the textbook interval is right on one and too short on the other | — (the textbook interval is `cvtrace.baselines.bayle_within`) |
| [`exact_price`](Headline.lean#L1721) | [`PolyPrice.Price`](PolyPrice/Price.lean) | the price of keeping only the loss table is exactly `√(1+c)` | — |
| [`price_in_true_width`](Headline.lean#L1737) | [`PolyPrice.Price`](PolyPrice/Price.lean) | the lower bound in units of the true width, for all loss tables along the training path | — |

## What is kept determines what is paid

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`four_rungs`](Headline.lean#L1776) | [`Ladder.RungsApart`](Ladder/RungsApart.lean) | what is kept determines what is paid: from the loss table alone the factor is `√(1+c)`; with the final models as well it is at most a number computed from their disagreement; with retraining without single points, or with the recorded training runs, it is 1 | — (retraining: `cvtrace.echo_bar`; training record: `cvtrace.cvprobe.CVProbe`) |

## One training objective withheld

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`hidden_objective`](Headline.lean#L1818) | [`Secret.Spell`](Secret/Spell.lean) | training by full-batch gradient descent with a linear evaluation loss: the data, all parameters of all `K` models after every step, all losses and all per-example gradients and Hessians are released, except those of the training objective at one step; the factor is still at least `√(1+μ_K) - ε`, although the training problems differ only in this objective, which is smooth, and in the unknown mean of the data. The textbook interval has the nominal coverage on the easy family, and only `P(abs N(0,1) ≤ z/√(1+μ_K))` on the hard one | — |
| [`hidden_objective_returned`](Headline.lean#L1900) | [`Secret.Spell`](Secret/Spell.lean) | the same families of training problems: once the derivatives of that step are returned, one function of the record gives intervals with the nominal coverage and the right length | — |

## Two steps of gradient descent attain the ceiling

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`two_steps`](Headline.lean#L1993) | [`PriceLean.TwoSteps.Restate`](PriceLean/TwoSteps/Restate.lean) | two steps of gradient descent on a small linear network, one neuron per layer, with fair coins as inputs and labels, attain the ceiling: the ratio of the missing covariance to the within-fold variance is given exactly for every fold size | — (`tests/test_overlap_ceiling.py` finds this value by enumeration) |
| [`two_steps_any_width`](Headline.lean#L2037) | [`PriceLean.TwoSteps.Proposition`](PriceLean/TwoSteps/Proposition.lean) | the same for every width; the ratio is `μ_{K,b}` for even `K` and tends to `μ_K` for all `K` as the folds grow | — (the same test) |

## A public deterministic rule, all labels and all held-out predictions

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`open_rule`](Headline.lean#L2068) | [`OpenPrice.Restate`](OpenPrice/Restate.lean) | two gradient steps of a public deterministic rule: from all labels and all held-out predictions the factor is still `√(1+μ_K)`, for every `K ≥ 4` | — |
| [`open_rule_fixed_n`](Headline.lean#L2154) | [`OpenPrice.Restate`](OpenPrice/Restate.lean) | the same for every fixed number of points per fold, with the exact finite-sample factor | — |

## Training to zero error, all labels and all predictions

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`trained_to_zero`](Headline.lean#L2226) | [`OpenInterp.RestateI`](OpenInterp/RestateI.lean) | a two-layer network trained by gradient flow to zero training error on every fold, for two families of populations: from all labels and the predictions of all fold models on all points the smallest worst-case factor is `√(1+r)` with `r = κ cosh((K-2)κ/(K-1)) / sinh κ`, matched by an explicit interval; `κ > 0` is a parameter of the families, and the greatest value of the factor is about 1.57 for five folds and 2.08 for ten | — (script `reproduce/figA_two_worlds.py`) |

## The order of training determines the price

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`price_by_order`](Headline.lean#L2340) | [`PolyPrice.AsymOrder`](PolyPrice/AsymOrder.lean) | the price of keeping only the loss table for the three orders of training: one step `√2`, symmetric training `√(1+μ_K)`, order fixed by index `√K` | — |
| [`main_index_order`](Headline.lean#L2378) | [`PolyPrice.AsymHeadline`](PolyPrice/AsymHeadline.lean) | the main theorem for training in an order fixed by index, with the factor `√K` | — |

## The model trained on all data

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`deployed`](Headline.lean#L2438) | [`PolyPrice.DeployedHeadline`](PolyPrice/DeployedHeadline.lean) | the statements of `main` for another target, the risk of the model trained on all data: the factor is `√(1+c)` from the loss tables and `1` from the recorded runs | — (simulation: `reproduce/suite_96cells_and_probes.py`, part `deployed`) |

## What the data of one run cannot give

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`no_unbiased_estimate`](Headline.lean#L2490) | [`CVNet.Estimable.KFold`](CVNet/Estimable/KFold.lean) | the covariance missing from the textbook interval has an unbiased estimator from `N` observations exactly if `N ≥ n + 2` | — |

## Labels without signal

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`no_signal`](Headline.lean#L2520) | [`NoSignal.Final`](NoSignal/Final.lean) | labels that are fair coins, independent of the features: `4n` times the variance of the cross-validated error rate is `1 + (2/π) A` up to an explicit error for every linear rule with given weights (the constants are large: the bound serves to take limits and says nothing about small samples), and tends to `1 + 2/π` for the nearest-mean rule in its linear form, so that the textbook standard error is too small by the factor `1.28` | the factor of `cvtrace.test_against_chance` for two classes of similar size |
| [`no_signal_class_means`](Headline.lean#L2575) | [`NoSignal.NcmSpell`](NoSignal/NcmSpell.lean) | the nearest-class-mean rule itself, with random class sizes and independent standard normal features: if `p → ∞` and `p/n → 0`, the standard deviation of the cross-validated error rate is in the limit `√(1 + 2/π) ≈ 1.28` times the textbook value | the same factor |
| [`no_signal_selection`](Headline.lean#L2628) | [`NoSignal.SelFinal`](NoSignal/SelFinal.lean) | the same for rules that weight each of many independent, symmetrically distributed features by a symmetric function of its label-signed training values, if the squared weights are uniformly integrable: in the limit the textbook standard error is too small by a factor of at most `√(1 + (2/π) μ_K)` | — |
| [`no_signal_selection_attained`](Headline.lean#L2680) | [`NoSignal.Sharp`](NoSignal/Sharp.lean) | this bound is attained, by the rule that weights a feature by the elementary symmetric polynomial of degree `K - 1` of its label-signed training values | — |

## An arbitrary learner

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`any_learner`](Headline.lean#L2727) | [`CVNet.AnyLearner.Restate`](CVNet/AnyLearner/Restate.lean) | an arbitrary learner: if deleting a point moves each held-out loss by at most `ℓ/√n` and the tables of first- and second-order deletion differences have operator norm at most `ℓ`, the interval that adds the reading of the deletion table to the within-fold variance has the nominal coverage up to `C ℓ⁴/√n` | `cvtrace.cv_trace` |

## Stable training for any number of steps

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`stable_training`](Headline.lean#L2796) | [`CVNet.StableTraining.TangentInterval`](CVNet/StableTraining/TangentInterval.lean) | stable gradient training without momentum for any number of steps `T`: the interval read from the `K` stored runs, without retraining, has the nominal coverage up to `C Λ⁴⁴ (log(en(T+1)))¹²/√n`, where `Λ` bounds the sum of the effects that a small change at one step has on the later ones | `cvtrace.cvprobe.CVProbe` follows a sample of the rows; the theorem is about all rows |
| [`stable_training_one_round`](Headline.lean#L2820) | [`CVNet.StableTraining.TwoPassRates`](CVNet/StableTraining/TwoPassRates.lean) | the same with one forward and one backward pass along each stored run; the error is of order `n^{-1/3}`, up to powers of `Λ` and of the logarithm | `cvtrace.cvprobe.CVProbe`, method `cross_term(rounds=1)`; the default is two rounds |
| [`constant_step`](Headline.lean#L2867) | [`Freeze.ConstantStep`](Freeze/ConstantStep.lean) | training steps that contract distances, for example a fixed step size with a ridge penalty: the covariance missing from the textbook interval is at most `4K (ΛηG₀/(1-ϱ))²/n` in absolute value, for any number of steps and any batch size; `ϱ < 1` is the factor of the contraction, `ηG₀` divided by the batch size the most by which one example moves a step, and `Λ` the Lipschitz constant of the loss | — |
| [`constant_step_coverage`](Headline.lean#L2930) | [`Freeze.ConstantStepCoverage`](Freeze/ConstantStepCoverage.lean) | the textbook interval then has the nominal coverage, with error at most `C (1 + K B log(en)/(1-ϱ))/√n` for batches of at most `B` points | — (the textbook interval is `cvtrace.baselines.bayle_within`) |

## Choices made during training: stopping times and tuned quantities

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`frozen_coverage`](Headline.lean#L3000) | [`Freeze.FrozenCoverage`](Freeze/FrozenCoverage.lean) | a quantity chosen from the training data and then used in training, such as a penalty or a step size, may be kept at its full-data value when points are deleted: the interval has the nominal coverage | — |
| [`any_stopping_rule`](Headline.lean#L3095) | [`Freeze.StoppingRule`](Freeze/StoppingRule.lean) | the same for any rule and any set of values, if the chosen value stays, with high probability, in a window fixed in advance in which the models are close to each other | — |
| [`any_stopping_time`](Headline.lean#L3180) | [`Freeze.StoppingTime`](Freeze/StoppingTime.lean) | the same for early stopping by any rule, with a condition on each training step in place of the condition on the window | — |

## One more fit planned in advance is never too short on average

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`swap_never_short`](Headline.lean#L3257) | [`Reciprocity.HeadlineSwap`](Reciprocity/HeadlineSwap.lean) | one more model, trained on a second split of the rows: the textbook variance estimate plus the reading of this model has a mean of at least the true variance, for every symmetric learner and every sample size | `cvtrace.swap_bar` with `method="bound"`, the second folds from `cvtrace.planned_fold` |
| [`any_second_split_never_short_own_seeds`](Headline.lean#L3310) | [`Reciprocity.HeadlineOwnAnySplit`](Reciprocity/HeadlineOwnAnySplit.lean) | the same for any second split, balanced or not, such as one fold of a second round of cross-validation, and for learners that draw their own randomness | `cvtrace.swap_bar` with `method="bound"` |
| [`any_second_split_never_short_same_draws`](Headline.lean#L3362) | [`Reciprocity.HeadlineSameDraws`](Reciprocity/HeadlineSameDraws.lean) | the same when every fit draws the same places of its training list, as bagged ensembles, forests and networks trained by minibatches do under one fixed random state; the mean is then also over the random state | the same, for learners with a fixed random state |
| [`planned_refit_never_short`](Headline.lean#L3412) | [`Reciprocity.HeadlineRefit`](Reciprocity/HeadlineRefit.lean) | the same if the model of one fold is trained once more without `h` of its rows | `cvtrace.size.size_bar` with `envelope=False`, the fit from `cvtrace.size.planned_fit`; the default `envelope=True` gives a smaller number, which this theorem does not cover |
| [`swap_never_short_difference`](Headline.lean#L3469) | [`Reciprocity.HeadlineDifference`](Reciprocity/HeadlineDifference.lean) | the statement of `swap_never_short` for the difference of two learners on the same folds: the mean of the estimate, computed from the differences of their losses, is at least the true variance; the seeds of the two learners may be equal, independent or dependent | `cvtrace.onefit_bar`, if the new fold takes equally many rows from every fold |
| [`coupled_fits_never_short`](Headline.lean#L3530) | [`Reciprocity.HeadlineCoupled`](Reciprocity/HeadlineCoupled.lean) | the mean of the estimate from one more fit is at least the true variance also with rows that are only trained on, for any second split, for cells with a single common row, for weights under a stated condition, and for `K + 1` fits whose randomness is dependent in any way, if all of them have one law that does not depend on the order of the rows | `cvtrace.onefit_bar`; `cvtrace.swap_bar` with `method="bound"` |
| [`coupled_fits_never_short_equal_weights`](Headline.lean#L3579) | [`Reciprocity.HeadlineCoupled`](Reciprocity/HeadlineCoupled.lean) | the case of equal weights, for a second split that meets every fold | the same, if the new fold takes equally many rows from every fold |
| [`same_law_of_seed`](Headline.lean#L3631) | [`Reciprocity.HeadlineCoupled`](Reciprocity/HeadlineCoupled.lean) | the assumption on the randomness in the last two theorems holds if every fit runs one learner with a seed of one law and a change of the order of the rows can be undone by a change of the seed | `cvtrace.onefit_bar` shuffles the training rows anew for every fit; this theorem shows that such fits meet the assumption |

## How often the interval with one more fit misses, and how much it reads in excess

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`reading_covers`](Headline.lean#L3655) | [`Reciprocity.HeadlineReadingCovers`](Reciprocity/HeadlineReadingCovers.lean) | an interval `± z √(V/N)`: if the error is within `ε` of a normal law and `V` falls below `1 - δ` times its true value with probability at most `η`, the interval misses with probability at most `2 (1 - Φ(z √(1-δ))) + 2ε + η`, however the error and `V` depend on each other | the form of the interval of `cvtrace.onefit_bar`; `ε` and `η` are hypotheses and are not computed |
| [`reading_covers_of_spread`](Headline.lean#L3675) | [`Reciprocity.HeadlineReadingCovers`](Reciprocity/HeadlineReadingCovers.lean) | the same from the mean and the standard deviation of `V`: if the mean is large enough and the standard deviation at most `c` times the mean, `η = c²/(c² + β²)` | — |
| [`swap_interval_covers`](Headline.lean#L3707) | [`Reciprocity.HeadlineReadingCovers`](Reciprocity/HeadlineReadingCovers.lean) | the same for the interval from one more fit of `swap_never_short`; the distance `ε` to the normal law and the relative spread `c` of the estimate are assumed, and that its mean is large enough is proved | the interval of `cvtrace.onefit_bar`; `ε` and `c` are hypotheses and are not computed, and the critical value 2.05 of the package is not part of the theorem |
| [`row_components`](Headline.lean#L3753) | [`Reciprocity.HeadlineSurplus`](Reciprocity/HeadlineSurplus.lean) | the loss minus the risk splits into parts that involve exactly `j` training rows each and have mean zero over each of them; its mean square is the sum of theirs | — |
| [`swap_surplus`](Headline.lean#L3801) | [`Reciprocity.HeadlineSurplus`](Reciprocity/HeadlineSurplus.lean) | by how much the mean of the estimate of `swap_never_short` exceeds the true variance: three terms, none of them negative, and the exact condition under which all are zero | — |

## Another variance estimate from one more fit: the envelope reading

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`envelope_reading_mean`](Headline.lean#L3879) | [`Reciprocity.HeadlineEnvelopeReading`](Reciprocity/HeadlineEnvelopeReading.lean) | a smaller estimate from one more fit on a second split that takes equally many rows from every fold: a concave bound takes the place of the line `D̂ + K Ĝ`. For every sample its ratio to the true variance is at least the smaller one of `D̂/E D̂` and `Ĝ/E Ĝ`, and its mean is at least the true variance times `1 - λ E(D̂/E D̂ - Ĝ/E Ĝ)₊`; for every symmetric learner with one common seed and every sample size | `cvtrace.swap_bar`, `cvtrace.onefit_bar` with `method="envelope"` |
| [`envelope_reading_short_example`](Headline.lean#L3943) | [`Reciprocity.HeadlineEnvelopeShort`](Reciprocity/HeadlineEnvelopeShort.lean) | this mean can be too small: two folds of four fair signs, where it is `23/16` and the true variance is `2` | — |

## How large the missing covariance can be for one or two readings, in the limit of many rows

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`one_reading`](Headline.lean#L3998) | [`WorstCase.HeadlineWorstCase`](WorstCase/HeadlineWorstCase.lean) | nonnegative shares `p s` with sum at most one and one known reading `∑ p s x^s`: the largest possible value of `∑ p s · s q^(s-1)`, and that it is attained. For `q = (K-2)/(K-1)` this sum stands for the missing covariance divided by `D`, in the limit of many rows; that connection is explained and is not part of the statement | — |
| [`two_readings_log`](Headline.lean#L4025) | [`WorstCase.HeadlineWorstCase`](WorstCase/HeadlineWorstCase.lean) | the same for two known readings, in closed form, under a condition on their slope | — |
| [`two_limits_solved`](Headline.lean#L4057) | [`WorstCase.HeadlineWorstCase`](WorstCase/HeadlineWorstCase.lean) | the same if only a lower limit for one reading and an upper limit for another one are known: two neighbouring orders always attain the largest value, and the five possible cases are listed | — |

## A lower bound on the mean length, from conditions on two covariance matrices

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`half_width_ge`](Headline.lean#L4092) | [`LengthBound.HeadlineReduction`](LengthBound/HeadlineReduction.lean) | a lower bound for the mean length of an interval under one law of the observation from its miss probability under another law, if the error is normal given the observation, with a variance of at least `s²` | — (step of `reproduce/lower_bound_certificate.py`) |
| [`half_width_ge_any_placement`](Headline.lean#L4125) | [`LengthBound.HeadlineReduction`](LengthBound/HeadlineReduction.lean) | the same for a further fit whose rows are placed at random, from a polynomial of degree four below an explicit function and bounds on four moments of the log density | — (step of `reproduce/lower_bound_certificate.py`) |
| [`quartic_le_least`](Headline.lean#L4157) | [`LengthBound.HeadlineReduction`](LengthBound/HeadlineReduction.lean) | such a polynomial for `z = 1.96`, `s = 1.5991` and the multiplier `7.26`; it holds for every real number | — (step of `reproduce/lower_bound_certificate.py`) |
| [`half_width_ge_number`](Headline.lean#L4176) | [`LengthBound.HeadlineReduction`](LengthBound/HeadlineReduction.lean) | miss probability at most 5% gives a mean length of at least `1.54` if, for every placement, four cumulants of the log density meet one of two rows of numerical bounds; these rows are hypotheses | — (step of `reproduce/lower_bound_certificate.py`) |
| [`half_width_ge_of_covariances`](Headline.lean#L4224) | [`LengthBound.HeadlineCovariance`](LengthBound/HeadlineCovariance.lean) | the same for jointly normal observations, from two families of covariance matrices: a mean length of at least `1.9038 - 7.26 α` at miss probability `α`; the rows of bounds are hypotheses and are not derived from a learner | — (step of `reproduce/lower_bound_certificate.py`) |

## A lower bound on the mean length for two explicit covariance matrices

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`half_width_ge_even_folds`](Headline.lean#L4284) | [`LengthBound.HeadlineEven`](LengthBound/HeadlineEven.lean) | two explicit covariance matrices of 2,200 jointly normal scores, for ten folds of 200 rows and a new held-out set with twenty rows from every fold: a bar `± 1.96 X` that misses with probability at most 5% under the second law has a mean `X` of at least `2.06` under the first; if this mean is at most `1.75`, the bar misses with probability above 8.3% under the second. That the two laws come from learners is not part of the statement | — (`reproduce/lower_bound_certificate.py` is about another question: any placement of the new fold) |

## Two more fits of a black box

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`two_more_fits`](Headline.lean#L4333) | [`EchoFit.Spell`](EchoFit/Spell.lean) | an arbitrary symmetric learner that can only be run as a black box: two more fits, the second planned after the first has been read, give an interval with the nominal coverage and the right width | `cvtrace.echo_bar` |
| [`two_more_fits_clipped`](Headline.lean#L4418) | [`EchoFit.Spell`](EchoFit/Spell.lean) | the same with the correction restricted to the range from zero to the largest value it can take: the coverage is then at least nominal, up to the error, even if the missing covariance is negative | `cvtrace.echo_bar` with `limit=1 + mu_bound(K, b)`; the default limit is `K` and gives a longer interval |
| [`few_fits_adamw`](Headline.lean#L4515) | [`EchoFit.DFineTune`](EchoFit/DFineTune.lean) | the conditions of `two_more_fits` are met by a transformer fine-tuned with AdamW for a fixed number of steps; BERT-Mini with all parameters trained, Qwen3-0.6B with LoRA and exactly solved ridge logistic regression are worked out | `cvtrace.echo_bar`, called with a function that trains the network |
| [`adaptive_beats_every_schedule`](Headline.lean#L4542) | [`BlindFit.Statements`](BlindFit/Statements.lean) | for every number `M` there is a class of learners, all meeting the conditions of `two_more_fits`, for which any `M` more fits planned before a model has been read miss the correction by at least `1/(5(K+M))` with probability at least 0.39, while two fits, the second planned after the first has been read, find it | — (recorded comparison: `reproduce/adaptive_vs_preset.py`) |
| [`one_more_fit`](Headline.lean#L4644) | [`OneFit.ESpell`](OneFit/ESpell.lean) | after the held-out losses have been read, one more fit is enough: the group of points it leaves out is drawn with probabilities that grow with their losses, and the interval has the nominal coverage and the right width | — (not `cvtrace.onefit_bar`: its additional fit is planned before the losses are read, see `coupled_fits_never_short`) |
| [`one_more_fit_clipped`](Headline.lean#L4722) | [`OneFit.ESpell`](OneFit/ESpell.lean) | the same with the correction restricted to the range from zero to the largest value it can take: the coverage is then at least nominal, up to the error, even if the missing covariance is negative | — |
| [`last_fit`](Headline.lean#L4809) | [`OneFit.ELastSpell`](OneFit/ELastSpell.lean) | `K` training runs in total: `K - 1` ordinary fits and the one informative fit give an interval for the average risk of the `K - 1` ordinary models, with the nominal coverage and the right width | — |
| [`one_fit_line`](Headline.lean#L4894) | [`OneFit.FLineSpell`](OneFit/FLineSpell.lean) | for every number `M` a class of learners for which one fit planned after a look at the held-out losses reads the missing covariance, while every method that has up to `M` further fits planned in advance misses it for some learner of the class by at least `1/(5(K+M)) D` with probability at least 0.39 | — |

## Random forests: the deletions are already there

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`forest_deletions`](Headline.lean#L4996) | [`CVNet.Bagging.SquareIntegrable`](CVNet/Bagging/SquareIntegrable.lean) | random forests: the trees that did not draw a point form the model without it, so all deletions are available without growing a tree, and their table gives the missing covariance up to an explicit bias | `cvtrace.BaggedEnsemble` |
| [`forest_bias`](Headline.lean#L5021) | [`CVNet.Bagging.ForestExamples`](CVNet/Bagging/ForestExamples.lean) | this bias is at most a constant over `√n` if every fold grows at least `√n` trees and all trees are independent; folds that reuse one random state are not covered | `cvtrace.BaggedEnsemble` |

## Reading the correction from a single training pass

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`single_pass`](Headline.lean#L5052) | [`CVNet.Reading.Rademacher`](CVNet/Reading/Rademacher.lean) | training by a fixed number of steps of a gradient method that is linear in the history: the missing covariance is read from the recorded runs without retraining, with `h` rows per fold and a mean error of at most `C n^ε (h/n + h^{-1/2} + n^{-1/2})`, and the interval has the nominal coverage in the limit | `cvtrace.cvprobe.CVProbe` |
| [`single_pass_unbounded`](Headline.lean#L5090) | [`CVNet.Unbounded.Response`](CVNet/Unbounded/Response.lean) | the same without bounds on losses and responses, for example for the squared loss with normal noise | `cvtrace.cvprobe.CVProbe` |
| [`two_folds`](Headline.lean#L5117) | [`CVNet.TwoFolds.Main`](CVNet/TwoFolds/Main.lean) | if training treats all rows alike, the recorded runs of two folds that are fixed in advance are enough for this reading | `cvtrace.torch.StreamingProbe` follows two folds |
| [`main_two_folds`](Headline.lean#L5165) | [`PolyPrice.TwoFold`](PolyPrice/TwoFold.lean) | the main theorem with a reading of two folds | `cvtrace.torch.StreamingProbe` |
| [`transformer`](Headline.lean#L5216) | [`CVNet.Transformer.VocabularyMinibatch`](CVNet/Transformer/VocabularyMinibatch.lean) | a transformer fine-tuned for a fixed number of steps by mini-batch momentum gradient descent with weight decay, with batches fixed in advance: the intervals read from a single training pass have the nominal coverage and the right width in the limit | `cvtrace.cvprobe.CVProbe` with `cvtrace.cvprobe.sgd` |
| [`adamw`](Headline.lean#L5253) | [`CVNet.SeedAdamW`](CVNet/SeedAdamW.lean) | the same for AdamW, with initial values and batches drawn at random | `cvtrace.cvprobe.CVProbe` with `cvtrace.cvprobe.theorem_adamw`; the usual AdamW adds the damping outside the root and is not covered |

## Comparing two training runs from public records

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`public_records`](Headline.lean#L5301) | [`PubRecord.MainAll`](PubRecord/MainAll.lean) | two training runs whose losses have correlation `ϖ`: from the loss columns and the exact standard error of each run, an interval for the difference that is valid on the whole class is on some problem at least `√(1 + c') - ε` times as long as the textbook interval, for every `c' ≤ c` with `1 + c' ≤ 2/(1-ϖ)`, although the error bar of each run is correct; with `2 K h` additional numbers per run the factor is 1 | — |
| [`price_curve`](Headline.lean#L5348) | [`PubRecord.Curve`](PubRecord/Curve.lean) | the exact factor for such a comparison, if the error bars of the two runs are correct and equally large: `√(min(1 + c, 2/(1-ϖ)))` | — |

## The loss table of a second-moment learner carries only its fold means

| Theorem | Proof | Content | In the package |
|---|---|---|---|
| [`table_from_fold_means`](Headline.lean#L5373) | [`CVNet.FoldMeans.Statements`](CVNet/FoldMeans/Statements.lean) | learners that see the data only through the second-moment matrices of the folds, with normal rows and squared loss: the loss table carries no information about `R̄` beyond its `K` fold means | — |
| [`length_from_fold_means`](Headline.lean#L5399) | [`CVNet.FoldMeans.Statements`](CVNet/FoldMeans/Statements.lean) | for such learners and every sample size: a lower bound for the mean length of a confidence set from the whole loss table, by a comparison of the laws of the `K` fold means on two populations; the comparison is a hypothesis | — |
