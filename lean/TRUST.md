# What a reader has to trust

The 106 theorems of `Headline.lean` are checked by Lean's kernel. A reader who wants to rely on them
has to read their statements and the definitions that occur in the statements, directly or through
other definitions: **446 definitions, 1622 lines of code** without comments. They are listed below,
one sentence each. No proof has to be read, and nothing else in the library matters for the meaning
of the statements. All other notions (measures, integrals, normal distribution, matrices, ...) are
those of Mathlib.

The list was produced by `scripts/Definitions.lean`, which follows the definitions used in the
statements and does not follow proofs:

    lake env lean scripts/Definitions.lean

The theorems depend on the three standard axioms of Lean only (`propext`, `Classical.choice`,
`Quot.sound`). `Audit.lean` checks this for every constant of the library, and `scripts/check.sh`
repeats the check of all proofs with Lean's kernel and with an independent one.

Four core objects of the trajectory readout library and their names here: the training rule that is linear in the history is
`CVNet.LSpec.theta`; the tangent recursion along the recorded run is `CVNet.LSpec.tan`; the covariance
estimate `Ĉ_h` from `h` sources per fold is `CVNet.LInst.Chat`; its version `Ĉ_h^ξ` with random signs
is `CVNet.LInst.ChatRad`.

How much each theorem needs:

| theorem | definitions | lines |
|---|---|---|
| `Headline.slope_times_reciprocity` | 0 | 0 |
| `Headline.slope_times_reciprocity_own_seeds` | 0 | 0 |
| `Headline.shared_rows_curve` | 0 | 0 |
| `Headline.omitted_covariance_le_envelope` | 0 | 0 |
| `Headline.omitted_covariance_le_envelope_row_randomness` | 0 | 0 |
| `Headline.envelope_attained` | 0 | 0 |
| `Headline.omitted_covariance_large_folds` | 0 | 0 |
| `Headline.any_resampling_scheme` | 0 | 0 |
| `Headline.double_difference` | 0 | 0 |
| `Headline.variance_of_shared_tests` | 0 | 0 |
| `Headline.any_folds_read_their_variance` | 0 | 0 |
| `Headline.two_way_tables_own_seeds` | 0 | 0 |
| `Headline.two_way_tables_read_variance` | 0 | 0 |
| `Headline.repeated_folds_read_their_variance` | 0 | 0 |
| `Headline.weights_exist_unique` | 0 | 0 |
| `Headline.quadratic_forms_unbiased` | 0 | 0 |
| `Headline.least_noise` | 0 | 0 |
| `Headline.repeated_folds_ledger` | 0 | 0 |
| `Headline.two_rounds_read_their_variance` | 0 | 0 |
| `Headline.two_rounds_double_difference` | 0 | 0 |
| `Headline.two_way_table_double_difference` | 0 | 0 |
| `Headline.corrected_t_any_plan` | 0 | 0 |
| `Headline.nonneg_estimate_must_widen` | 0 | 0 |
| `Headline.table_estimate_must_widen_unbounded` | 0 | 0 |
| `Headline.widened_estimate_never_short` | 0 | 0 |
| `Headline.same_table_any_covariance` | 0 | 0 |
| `Headline.same_table_no_seed` | 0 | 0 |
| `Headline.leave_one_out_same_table` | 0 | 0 |
| `Headline.zero_one_same_table` | 0 | 0 |
| `Headline.same_table_different_variance` | 0 | 0 |
| `Headline.omitted_covariance_not_estimable` | 0 | 0 |
| `Headline.price_constant` | 22 | 40 |
| `Headline.five_fold_price` | 20 | 37 |
| `Headline.widths` | 58 | 232 |
| `Headline.main` | 62 | 242 |
| `Headline.textbook_interval` | 50 | 199 |
| `Headline.exact_price` | 41 | 154 |
| `Headline.price_in_true_width` | 39 | 151 |
| `Headline.four_rungs` | 105 | 374 |
| `Headline.hidden_objective` | 0 | 0 |
| `Headline.hidden_objective_returned` | 0 | 0 |
| `Headline.two_steps` | 0 | 0 |
| `Headline.two_steps_any_width` | 24 | 42 |
| `Headline.open_rule` | 0 | 0 |
| `Headline.open_rule_fixed_n` | 0 | 0 |
| `Headline.trained_to_zero` | 0 | 0 |
| `Headline.price_by_order` | 42 | 161 |
| `Headline.main_index_order` | 61 | 244 |
| `Headline.deployed` | 77 | 276 |
| `Headline.no_unbiased_estimate` | 15 | 47 |
| `Headline.no_signal` | 0 | 0 |
| `Headline.no_signal_class_means` | 0 | 0 |
| `Headline.no_signal_selection` | 0 | 0 |
| `Headline.no_signal_selection_attained` | 0 | 0 |
| `Headline.any_learner` | 0 | 0 |
| `Headline.stable_training` | 32 | 123 |
| `Headline.stable_training_one_round` | 45 | 149 |
| `Headline.constant_step` | 0 | 0 |
| `Headline.constant_step_coverage` | 0 | 0 |
| `Headline.frozen_coverage` | 0 | 0 |
| `Headline.any_stopping_rule` | 0 | 0 |
| `Headline.any_stopping_time` | 0 | 0 |
| `Headline.swap_never_short` | 0 | 0 |
| `Headline.any_second_split_never_short_own_seeds` | 0 | 0 |
| `Headline.any_second_split_never_short_same_draws` | 0 | 0 |
| `Headline.planned_refit_never_short` | 0 | 0 |
| `Headline.swap_never_short_difference` | 0 | 0 |
| `Headline.coupled_fits_never_short` | 0 | 0 |
| `Headline.coupled_fits_never_short_equal_weights` | 0 | 0 |
| `Headline.same_law_of_seed` | 0 | 0 |
| `Headline.reading_covers` | 0 | 0 |
| `Headline.reading_covers_of_spread` | 0 | 0 |
| `Headline.swap_interval_covers` | 0 | 0 |
| `Headline.row_components` | 0 | 0 |
| `Headline.swap_surplus` | 0 | 0 |
| `Headline.envelope_reading_mean` | 0 | 0 |
| `Headline.envelope_reading_short_example` | 0 | 0 |
| `Headline.one_reading` | 0 | 0 |
| `Headline.two_readings_log` | 0 | 0 |
| `Headline.two_limits_solved` | 0 | 0 |
| `Headline.half_width_ge` | 0 | 0 |
| `Headline.half_width_ge_any_placement` | 0 | 0 |
| `Headline.quartic_le_least` | 0 | 0 |
| `Headline.half_width_ge_number` | 0 | 0 |
| `Headline.half_width_ge_of_covariances` | 0 | 0 |
| `Headline.half_width_ge_even_folds` | 0 | 0 |
| `Headline.two_more_fits` | 0 | 0 |
| `Headline.two_more_fits_clipped` | 0 | 0 |
| `Headline.few_fits_adamw` | 100 | 349 |
| `Headline.adaptive_beats_every_schedule` | 0 | 0 |
| `Headline.one_more_fit` | 0 | 0 |
| `Headline.one_more_fit_clipped` | 0 | 0 |
| `Headline.last_fit` | 0 | 0 |
| `Headline.one_fit_line` | 0 | 0 |
| `Headline.forest_deletions` | 30 | 95 |
| `Headline.forest_bias` | 26 | 88 |
| `Headline.single_pass` | 39 | 155 |
| `Headline.single_pass_unbounded` | 48 | 188 |
| `Headline.two_folds` | 47 | 179 |
| `Headline.main_two_folds` | 82 | 299 |
| `Headline.transformer` | 84 | 304 |
| `Headline.adamw` | 90 | 336 |
| `Headline.public_records` | 85 | 312 |
| `Headline.price_curve` | 43 | 174 |
| `Headline.table_from_fold_means` | 12 | 25 |
| `Headline.length_from_fold_means` | 11 | 23 |

## Training rules and classes

251 definitions, 1033 lines.

### Data, folds, and the quantities of cross-validation

| definition | where | what it is |
|---|---|---|
| `CVNet.Pt` | `CVNet/Base.lean:9` | Index of a data point: its fold and its position inside the fold. |
| `CVNet.sampleLaw` | `CVNet/Base.lean:12` | Law of an i.i.d. sample. |
| `CVNet.CVArray` | `CVNet/Base.lean:19` | A `K`-fold procedure: `φ x k B ζ` is the loss at the test point `ζ` of the model trained on the sample `x` without fold `k` and without the points of `B`; it may not depend on any other point. |
| `CVNet.CVArray.loss` | `CVNet/Base.lean:34` | Held-out loss of the point `p`: loss at `p` of the fold-`p.1` model trained without `B`; `B = ∅` is the loss table. |
| `CVNet.CVArray.risk` | `CVNet/Base.lean:38` | Risk of the fold-`k` model at an independent new point. |
| `CVNet.CVArray.J` | `CVNet/Base.lean:41` | Centred loss `J_p`. |
| `CVNet.CVArray.dJ` | `CVNet/Base.lean:45` | First-order deletion difference `δ_j J_p` with base set `B`; for `B = ∅` this is `Δ_{pj}`. |
| `CVNet.CVArray.condVar` | `CVNet/Base.lean:53` | Loss variance `D_{*,k}` of the fold-`k` model at a new point. |
| `CVNet.CVArray.Rhat` | `CVNet/Base.lean:57` | The cross-validation estimate `R̂`. |
| `CVNet.CVArray.Rbar` | `CVNet/Base.lean:60` | The target `R̄`: average of the true risks of the `K` fold models (random). |
| `CVNet.CVArray.s2` | `CVNet/Base.lean:63` | The true variance `s² = E[(√n (R̂ - R̄))²]`. |
| `CVNet.CVArray.delTable` | `CVNet/Base.lean:66` | Deletion-retraining table `d_{pq} = e_p - e_p^{(-q)}`, zero inside a fold. |
| `CVNet.CVArray.Dhat` | `CVNet/Base.lean:71` | `D̂`: average of the within-fold sample variances. |
| `CVNet.center` | `CVNet/Base.lean:78` | Within-fold leave-one-out centring `P_b`: from every entry subtract the average of the other `b-1` rows of the same fold, column by column. |
| `CVNet.Qform` | `CVNet/Base.lean:83` | Two-way cross-fold product sum `Q(T) = n⁻¹ ∑_{different folds} T_{pq} T_{qp}`. |
| `CVNet.CVArray.Vhat` | `CVNet/Base.lean:90` | Variance estimate `V̂ = D̂ + Q(P_b d)`. |
| `CVNet.BM` | `CVNet/Variance/EfronStein.lean:10` | Bounded and measurable. |
| `CVNet.CVArray.Dn` | `CVNet/StatBase.lean:22` | The average within-fold variance `D`: the expectation of the average of the `K` loss variances `condVar`. |
| `CVNet.CVArray.Cn` | `CVNet/StatBase.lean:25` | The cross-fold covariance `C`: the expectation of the cross-fold product sum `Qform` of the first-order deletion differences `dJ`. |
| `CVNet.CVArray.Delta` | `CVNet/StatBase.lean:29` | The cross-fold table `Δ` of deletion differences. |
| `CVNet.CVArray.sub` | `CVNet/Compare/Corollaries.lean:16` | Difference of two `K`-fold procedures: the losses are subtracted pointwise. |

### Gradient training with sample weights fixed by index

| definition | where | what it is |
|---|---|---|
| `CVNet.GDSpec` | `CVNet/Base.lean:135` | A training rule: how the parameters meet a sample (`read`), the gradient of the training loss and the evaluation score in terms of that readout, initial values, step sizes, momentum, weight decay, and sample weights fixed in advance by index. |
| `CVNet.GDSpec.trainPts` | `CVNet/Base.lean:163` | Training points of fold `k` after removing `B`. |
| `CVNet.GDSpec.gsum` | `CVNet/Base.lean:167` | The (mini-batch) gradient at step `t`; the denominator is always `L = (K-1) b`. |
| `CVNet.GDSpec.run` | `CVNet/Base.lean:172` | Training trajectory (parameters, momentum). |
| `CVNet.GDSpec.par` | `CVNet/Base.lean:181` | Parameters after step `t`. |
| `CVNet.GDSpec.phi` | `CVNet/Base.lean:185` | Loss `φ x k B ζ` of the model trained for `T` steps. |
| `CVNet.stackNorm` | `CVNet/Base.lean:191` | The readouts of all samples stacked into one operator `Θ → ℓ²(Pt; E)`; its operator norm is that of the data matrix. |
| `CVNet.GDHyp` | `CVNet/Base.lean:196` | The hypotheses on a training rule and a data law: bounded settings, training gradient and evaluation score three times continuously differentiable with polynomially growing derivatives, bounded score, moment bounds for the readouts; no stability assumption on the learner. |
| `CVNet.Const` | `CVNet/Dom.lean:13` | Structural constants: `K` folds, `T` steps, a growth exponent `c`, bounds `A`, `C₀`, `C`, `M`, and moment bounds `Cp`. |
| `CVNet.Inst` | `CVNet/Dom.lean:30` | One problem instance: sample size, spaces, training rule and law; all instances share the constants `κ`. |
| `CVNet.Inst.Ω` | `CVNet/Dom.lean:65` | Sample space. |
| `CVNet.Inst.law` | `CVNet/Dom.lean:67` | Law of the sample. |
| `CVNet.Inst.n` | `CVNet/Dom.lean:69` | `n = K b`. |
| `CVNet.GDSpec.toCV` | `CVNet/Dom.lean:509` | The `K`-fold procedure of `T` training steps. |
| `CVNet.Inst.cv` | `CVNet/Dom.lean:526` | The `K`-fold procedure of an instance. |
| `CVNet.AlignedWt` | `CVNet/TwoFolds/Defs.lean:44` | Aligned sample weights: the weight at step `t` depends only on the position `s.2` of the point inside its fold, not on that fold nor on the fold held out. |
| `CVNet.Inst.FoldSym` | `CVNet/TwoFolds/Defs.lean:57` | Fold-symmetric training: one initial value for all folds and aligned sample weights; momentum, weight decay and step sizes are arbitrary. |
| `NetPrice.Sym` | `NetPrice/Sym.lean:130` | Instances symmetric under permutations of the training points: one initial value for all folds, all weights equal to one. |
| `PolyPrice.ByIndex` | `PolyPrice/AsymDuo.lean:10` | Batches fixed by sample index, one training algorithm shared by the `K` folds. |
| `PolyPrice.Steady` | `PolyPrice/Price.lean:11` | Plain gradient descent with step size constantly 1: one initial value for all folds and full batch (together this is `NetPrice.Sym`), step size 1, no momentum, no decay, and every step uses the gradient of some pointwise training loss. |
| `PolyPrice.SteadyByIndex` | `PolyPrice/AsymPrice.lean:12` | Mini-batch gradient descent with batches fixed by sample index and step size constantly 1, one algorithm shared by the `K` folds: one initial value, no momentum, no decay, batches and sample weights as in `ByIndex γ` (the samples of fold `j` always carry the same weight `ω j ∈ [1, 1+γ]`), and every step uses the gradient of some pointwise training loss. |
| `CVNet.TrainBatches` | `CVNet/SgdBatches.lean:37` | A mini-batch schedule for `K`-fold cross-validation, fixed before the data are seen: for every step `t < T` the batch `B k t` of fold `k` is nonempty, consists of training points of fold `k`, and has at least `(K-1) b / ρ` elements (`(K-1) b` is the number of training points of a fold). |

### Updates that are linear in the history; unbounded losses and responses

| definition | where | what it is |
|---|---|---|
| `CVNet.LSpec` | `CVNet/Reading/History.lean:12` | A gradient update that is linear in the history: three tables of history weights `α β γ`, sample weights, initial values, training gradient and score. |
| `CVNet.LSpec.pgrad` | `CVNet/Reading/History.lean:128` | `∇_θ Ψ(θ; z)`: gradient of the training objective at one sample with respect to all parameters. |
| `CVNet.LSpec.hess` | `CVNet/Reading/History.lean:132` | `H(θ; z)[ϑ]`: derivative of `∇_θ Ψ(·; z)` at `θ` in the direction `ϑ`, i.e. the Hessian applied to `ϑ`. |
| `CVNet.LSpec.loss` | `CVNet/Reading/History.lean:136` | `e(θ; z)`: evaluation loss at one sample. |
| `CVNet.LSpec.theta` | `CVNet/Reading/History.lean:139` | The parameters of fold `k` after `t` steps of such an update, trained with the points `D` deleted. |
| `CVNet.LSpec.query` | `CVNet/Reading/History.lean:150` | The evaluation point `θ̃_t^D = ∑_{τ≤t} γ_{t,τ} θ_τ^D`. |
| `CVNet.LSpec.phi` | `CVNet/Reading/History.lean:199` | Loss at the point `ζ` of the model trained for `T` steps, i.e. the `K`-fold procedure. |
| `CVNet.LHyp` | `CVNet/Reading/HistoryMain.lean:128` | The hypotheses for these updates: bounded settings, gradient map and score three times continuously differentiable with polynomially growing derivatives, bounded score, moment bounds for the readouts. |
| `CVNet.LSpec.toCV` | `CVNet/Reading/HistoryMain.lean:152` | The `K`-fold procedure of a history update: loss at the test point of the model trained for `T` steps with the points `D` deleted. |
| `CVNet.LInst` | `CVNet/Reading/HistoryMain.lean:205` | A problem instance for history updates: fold size `b ≥ 2`, sample space, parameter space, readout space, sample law and training rule are arbitrary; all instances share the constants `κ`. |
| `CVNet.LInst.law` | `CVNet/Reading/HistoryMain.lean:235` | Law of the sample: `n = K b` independent identically distributed points. |
| `CVNet.LInst.n` | `CVNet/Reading/HistoryMain.lean:237` | `n = K b`. |
| `CVNet.LInst.cv` | `CVNet/Reading/HistoryMain.lean:239` | The `K`-fold procedure. |
| `CVNet.ConstP` | `CVNet/Unbounded/Defs.lean:11` | Structural constants without the bound `M` on the evaluation score. |
| `CVNet.LHypR` | `CVNet/Unbounded/Response.lean:19` | The same hypotheses without a bound on the score: the growth bounds may contain a response `y z`, which only needs moments of all orders. |
| `CVNet.LInstR` | `CVNet/Unbounded/Response.lean:154` | A problem instance for the linear-history training rule with a response `y` that may be unbounded. |
| `CVNet.LInstR.law` | `CVNet/Unbounded/Response.lean:185` | Law of the sample: `n = K b` independent identically distributed points. |
| `CVNet.LInstR.n` | `CVNet/Unbounded/Response.lean:187` | `n = K b`. |
| `CVNet.LInstR.cv` | `CVNet/Unbounded/Response.lean:189` | The `K`-fold procedure. |

### Transformers

| definition | where | what it is |
|---|---|---|
| `CVNet.lse` | `CVNet/Transformer/Smoothness.lean:14` | Log-sum-exp `log ∑_{j ∈ s} exp (g j)`. |
| `CVNet.smax` | `CVNet/Transformer/Smoothness.lean:17` | Softmax weights `exp (g i) / ∑_{j ∈ s} exp (g j)` over the index set `s` (the positions that are not masked); zero for `i ∉ s`. |
| `CVNet.cmean` | `CVNet/Transformer/Smoothness.lean:126` | Average over the coordinates. |
| `CVNet.layerNorm` | `CVNet/Transformer/Smoothness.lean:129` | LayerNorm without gain and bias, `(gᵢ - ḡ) / √(δ + m⁻¹ ∑ (gⱼ - ḡ)²)`, with the stabiliser `δ` under the square root. |
| `CVNet.rmsNorm` | `CVNet/Transformer/Smoothness.lean:134` | RMSNorm without gain, `gᵢ / √(δ + m⁻¹ ∑ gⱼ²)`. |
| `CVNet.Tok` | `CVNet/Transformer/TokenReadout.lean:9` | `N` tokens of dimension `d`. |
| `CVNet.TPar` | `CVNet/Transformer/TokenReadout.lean:12` | Parameters: the matrix `W ∈ ℝ^{μ × d}` that meets the tokens and the remaining parameters `v ∈ ℝ^ι`. |
| `CVNet.TRd` | `CVNet/Transformer/TokenReadout.lean:15` | Readout: `W x_p` for every token together with the remaining parameters `v`. |
| `CVNet.tokL` | `CVNet/Transformer/TokenReadout.lean:21` | `W ↦ (W x_p)_p`. |
| `CVNet.trdL` | `CVNet/Transformer/TokenReadout.lean:31` | The readout map `(W, v) ↦ ((W x_p)_p, v)`. |
| `CVNet.UTemp` | `CVNet/Transformer/TokenNetworks.lean:14` | A uniformly temperate family of functions: each is smooth, and every derivative has a polynomial bound that holds for the whole family. |
| `CVNet.TokNet` | `CVNet/Transformer/TokenNetworks.lean:103` | A network on several tokens: `N` tokens, `μ` indexes the rows of `W`, `ι` the remaining parameters; `S` is the finite part of a sample and `Λ` an exogenous quantity that does not depend on the data. |
| `CVNet.THP` | `CVNet/Transformer/TokenNetworks.lean:112` | Settings of the training rule: initial values, three tables of history weights, sample weights. |
| `CVNet.TokNet.spec` | `CVNet/Transformer/TokenNetworks.lean:140` | Training rule and score on the sample space `Z`: the tokens are `feat z`, the finite side information is `side z`, and the training gradient at one sample is the gradient of `loss` with respect to the readings. |
| `CVNet.ceLoss` | `CVNet/Transformer/Multiclass.lean:12` | Softmax cross-entropy. |
| `CVNet.brierC` | `CVNet/Transformer/Multiclass.lean:14` | Multiclass Brier score. |
| `CVNet.classNet` | `CVNet/Transformer/Multiclass.lean:64` | A network with `C` classes trained on the cross-entropy and evaluated by the Brier score, with part of the weights `w ∈ V` frozen inside a ball of radius `R`. |
| `CVNet.ClassProb` | `CVNet/Transformer/MulticlassNoise.lean:9` | `π ξ a` is a version of the conditional probability of class `a` given `ξ`. |
| `CVNet.NoisyClass` | `CVNet/Transformer/MulticlassNoise.lean:16` | Label noise: given the input, the conditional probability of every class is almost everywhere at least `γ`. |
| `CVNet.BlkCfg` | `CVNet/Transformer/Block.lean:8` | Structure of one block: width `m`, number `H` of heads, dimension `k` per head, feed-forward width `w`, stabiliser `δ` of the normalisation, pre- or post-normalisation, LayerNorm or RMSNorm, whether queries and keys pass through another RMSNorm (`qk`, as in Qwen3), activation function. |
| `CVNet.BlkIx` | `CVNet/Transformer/Block.lean:24` | Weight indices of one block: Q, K, V with their biases, the output projection of the attention with its bias, the three feed-forward matrices with their biases (the first passes through the activation, the second is the gate, the third is the output), gain and bias of the two normalisations, and the gains of the RMSNorm of queries and keys (shared by the heads). |
| `CVNet.blkNorm` | `CVNet/Transformer/Block.lean:45` | Normalisation with gain and bias; `a = 0, 1` are the two places inside a block. |
| `CVNet.blkQKV` | `CVNet/Transformer/Block.lean:49` | Q, K, V of head `h` (`a = 0, 1, 2`). |
| `CVNet.blkQK` | `CVNet/Transformer/Block.lean:53` | The query (`a = 0`) and the key (`a = 1`) that enter the attention score; with `qk` they pass through an RMSNorm with gain inside every head. |
| `CVNet.blkS` | `CVNet/Transformer/Block.lean:58` | Attention scores of head `h`: query and key are multiplied by the fixed matrix `rot p` (rotary position encoding, or the identity), and their inner product is divided by `√k`. |
| `CVNet.blkAtt` | `CVNet/Transformer/Block.lean:64` | Output of multi-head attention; `mask p` is the set of tokens visible to token `p`. |
| `CVNet.blkFF` | `CVNet/Transformer/Block.lean:69` | Feed-forward layer `W₃ (φ(W₁ x + b₁) ⊙ (W₂ x + b₂)) + b₃`; with `W₂ = 0` and `b₂ = 1` it has no gate. |
| `CVNet.blk` | `CVNet/Transformer/Block.lean:75` | One block: attention and a feed-forward layer, each with a residual connection, normalised before (`pre`) or after. |
| `CVNet.TfCfg` | `CVNet/Transformer/Classifier.lean:8` | Structure of the classifier: a block structure with `L` layers, `N` positions, vocabulary size `V`, `C` classes, fixed rotary matrices, and an optional tanh pooling layer. |
| `CVNet.TfIx` | `CVNet/Transformer/Classifier.lean:18` | Indices of all weights: word embeddings, position embeddings, gain and bias of the normalisation after the embedding (post-normalisation) or at the end (pre-normalisation), the weights of all blocks, the pooling layer, the classification head. |
| `CVNet.TfSide` | `CVNet/Transformer/Classifier.lean:33` | The finite part of an input: vocabulary index at every position, mask (whether `p` sees `q`), and readout position. |
| `CVNet.tfNorm` | `CVNet/Transformer/Classifier.lean:40` | The normalisation after the embedding or at the end. |
| `CVNet.tfState` | `CVNet/Transformer/Classifier.lean:44` | State after the first `l` blocks. |
| `CVNet.tfIn` | `CVNet/Transformer/Classifier.lean:51` | State before the first block: continuous input plus word embedding plus position embedding, normalised once in the post-normalisation case. |
| `CVNet.tfTop` | `CVNet/Transformer/Classifier.lean:57` | State at the readout position after the final normalisation (pre-normalisation) or the pooling layer (`pool`). |
| `CVNet.tfOut` | `CVNet/Transformer/Classifier.lean:64` | Output for class `a`. |
| `CVNet.FtPlan` | `CVNet/Transformer/Classifier.lean:132` | A fine-tuning plan: which weights get a low-rank adapter and which are trained directly; `I` indexes all weights. |
| `CVNet.FtPlan.Ix` | `CVNet/Transformer/Classifier.lean:153` | Indices of the trainable parameters: `B`, `A` and the directly trained part. |
| `CVNet.FtPlan.wt` | `CVNet/Transformer/Classifier.lean:156` | The weights composed of the frozen base `w` and the trainable parameters `u = (B, A, …)`: `w + s B A +` the directly trained part. |
| `CVNet.tfFun` | `CVNet/Transformer/Main.lean:13` | The output for class `a` as a function of (frozen base, readings). |
| `CVNet.tfNet` | `CVNet/Transformer/Main.lean:34` | The transformer classifier: pre-trained weights frozen inside a ball of radius `R`, fine-tuned according to the plan `f`, trained on the cross-entropy and evaluated by the Brier score. |
| `CVNet.TfTrain` | `CVNet/Transformer/Main.lean:60` | The trainable parameters: `B` and `A` of LoRA and the directly trained part (without continuous tokens the first-layer matrix is the empty `m × 0` matrix). |
| `CVNet.tfNetE` | `CVNet/Transformer/ClassifierBars.lean:9` | As `tfNet`, with a choice of evaluation score: softmax cross-entropy for `ce = true`, multiclass Brier score for `ce = false`. |
| `CVNet.chance` | `CVNet/Transformer/Vocabulary.lean:28` | Chance level: `log C` for the cross-entropy, `1 - 1/C` for the multiclass Brier score. |
| `CVNet.tfVocab` | `CVNet/Transformer/Vocabulary.lean:38` | The transformer with vocabulary input, trained on the cross-entropy; the evaluation score is the cross-entropy (`ce = true`) or the multiclass Brier score. |
| `CVNet.THP.sgd` | `CVNet/Transformer/Minibatch.lean:20` | Mini-batch momentum with weight decay. |

### Learners that see only second moments

| definition | where | what it is |
|---|---|---|
| `CVTable.Data` | `CVNet/FoldMeans/LossTable.lean:23` | Data: fold `k`, column `j` (features and response are columns), one coordinate per row. |
| `CVTable.Moments` | `CVNet/FoldMeans/LossTable.lean:26` | Second moments of the folds: the matrices `Z_kᵀ Z_k`, and the `W`-components of the columns (`W = ⊥`: nothing; `W` = constant vectors: the column averages within each fold). |
| `CVTable.moments` | `CVNet/FoldMeans/LossTable.lean:30` | The second moments of a data set. |
| `CVTable.Learner` | `CVNet/FoldMeans/LossTable.lean:36` | A learner that sees the data only through the second moments of the folds and a seed `ω`. |
| `CVTable.Learner.residual` | `CVNet/FoldMeans/LossTable.lean:48` | The vector of validation residuals of fold `k`. |
| `CVTable.Rows` | `CVNet/FoldMeans/LossTable.lean:189` | A fold's column: one real number per row. |
| `CVTable.sqTable` | `CVNet/FoldMeans/LossTable.lean:192` | Table of squared validation losses. |
| `CVTable.foldMean` | `CVNet/FoldMeans/LossTable.lean:195` | The `K` fold means of a table. |
| `CVTable.rebuild` | `CVNet/FoldMeans/LossTable.lean:198` | A table rebuilt from `K` numbers and `K` fresh Gaussian vectors. |
| `CVTable.toCols` | `CVNet/FoldMeans/GaussianRows.lean:52` | Store the rows of each fold by columns. |
| `CVTable.gaussData` | `CVNet/FoldMeans/GaussianMain.lean:22` | `K` folds of `b` i.i.d. rows `N(μ,Γ)`, stored by columns. |
| `CVTable.Learner.meanRisk` | `CVNet/FoldMeans/Statements.lean:21` | `R̄`: average over the `K` models of the expected squared loss at a fresh row `z ~ N(0,Γ)`. |

### Pairs of populations and pairs of training runs

| definition | where | what it is |
|---|---|---|
| `CVNet.Duel` | `CVNet/Compare/Corollaries.lean:47` | Two training rules compared on the same data. |
| `CVNet.Duel.cvA` | `CVNet/Compare/Corollaries.lean:72` | The `K`-fold procedure of the first rule (`κ₁.T` steps). |
| `CVNet.Duel.cvB` | `CVNet/Compare/Corollaries.lean:74` | The `K`-fold procedure of the second rule (`κ₂.T` steps). |
| `CVNet.Duel.diff` | `CVNet/Compare/Corollaries.lean:76` | The difference of the two sides: loss tables and deletion-retraining tables are subtracted entry by entry. |
| `PolyPrice.Duo` | `PolyPrice/Duo.lean:13` | Two populations, `PH` (hard) and `PE` (easy), under one training rule `S`, one sample size `b` and one set of constants `κ`. |
| `PolyPrice.Duo.hard` | `PolyPrice/Duo.lean:54` | The hard population as an instance of the class with constants `κ`. |
| `PolyPrice.Duo.easy` | `PolyPrice/Duo.lean:58` | The easy population as an instance of the class with constants `κ`; training rule and sample size as for `hard`. |
| `PolyPrice.Duo.s2H` | `PolyPrice/Duo.lean:63` | True variance `s² = E[(√n (R̂ - R̄))²]` on the hard side. |
| `PolyPrice.Duo.s2E` | `PolyPrice/Duo.lean:66` | True variance on the easy side. |
| `PolyPrice.Duo.dH` | `PolyPrice/Duo.lean:69` | Within-fold variance `D_n` on the hard side (what the textbook estimate targets). |
| `PolyPrice.Duo.dE` | `PolyPrice/Duo.lean:72` | Within-fold variance `D_n` on the easy side. |
| `PolyPrice.BatchDuo` | `PolyPrice/AsymDuo.lean:20` | Two populations, `PH` (hard) and `PE` (easy), under one training rule `S`, one sample size `b` and one set of constants `κ`. |
| `PolyPrice.BatchDuo.hard` | `PolyPrice/AsymDuo.lean:61` | The hard population as an instance of the class with constants `κ`. |
| `PolyPrice.BatchDuo.easy` | `PolyPrice/AsymDuo.lean:65` | The easy population as an instance of the class with constants `κ`; training rule and sample size as for `hard`. |
| `PolyPrice.BatchDuo.s2H` | `PolyPrice/AsymDuo.lean:70` | True variance `s² = E[(√n (R̂ - R̄))²]` on the hard side. |
| `PolyPrice.BatchDuo.s2E` | `PolyPrice/AsymDuo.lean:72` | True variance on the easy side. |
| `PolyPrice.BatchDuo.dH` | `PolyPrice/AsymDuo.lean:74` | Within-fold variance `D_n` on the hard side (what the textbook estimate targets). |
| `PolyPrice.BatchDuo.dE` | `PolyPrice/AsymDuo.lean:76` | Within-fold variance `D_n` on the easy side. |
| `PubRecord.Pair` | `PubRecord/Pub.lean:65` | Two learners with the same training rule `S₁`, `S₂` (they differ only in the score, see `same`), one sample size, and two populations `PH` (hard) and `PE` (easy); all four pairs (learner, population) satisfy `GDHyp` with the same constants `κ`. |
| `PubRecord.Pair.hard` | `PubRecord/Pub.lean:110` | The two runs on the hard population. |
| `PubRecord.Pair.easy` | `PubRecord/Pub.lean:115` | The two runs on the easy population; training rule, scores and sample size as for `hard`. |
| `PubRecord.Dxy` | `PubRecord/Corr.lean:12` | Within-fold covariance `𝖣₁₂` of the losses of the two learners. |
| `PubRecord.lossCorr` | `PubRecord/Corr.lean:16` | Correlation `𝖣₁₂/√(D₁D₂)` of the losses of the two learners, centred at the true fold risks. |
| `PubRecord.Pair.i₁H` | `PubRecord/MainOwn.lean:15` | The first learner on the hard population, as an instance of the class of networks. |
| `PubRecord.Pair.i₂H` | `PubRecord/MainOwn.lean:18` | The second learner on the hard population. |
| `PubRecord.Pair.i₁E` | `PubRecord/MainOwn.lean:21` | The first learner on the easy population. |
| `PubRecord.Pair.i₂E` | `PubRecord/MainOwn.lean:24` | The second learner on the easy population. |
| `PubRecord.Symm` | `PubRecord/SymUp.lean:60` | Each run is symmetric in the training points: one initial value for all folds and all batch weights equal to one. |

### Arbitrary learners, and retraining without a group of points

| definition | where | what it is |
|---|---|---|
| `Ladder.Pt` | `Ladder/AnyDefs.lean:18` | An observation: its fold and its position inside the fold. |
| `Ladder.KFold` | `Ladder/AnyDefs.lean:28` | A `K`-fold procedure with an arbitrary learner: for each fold a loss function that depends on the data outside the fold and on a random seed. |
| `Ladder.Retrain` | `Ladder/AnyGroups.lean:17` | The same together with models that were trained again without a group `h` of the points of fold `l`. |
| `Ladder.Retrain.size` | `Ladder/AnyGroups.lean:199` | Number of observations of fold `k` in group `g`. |
| `Ladder.Retrain.wgt` | `Ladder/AnyGroups.lean:202` | Weight of observation `i` of fold `k` in the comparison of group `g` with the rest of the fold. |
| `Ladder.ofArray` | `Ladder/NetBridge.lean:26` | The cross-validation of a trained network, seen only through its losses, as a `KFold`. |
| `Ladder.block` | `Ladder/NetGroups.lean:24` | The observations of group `h` of fold `l`. |
| `Ladder.netRetrain` | `Ladder/NetGroups.lean:29` | A network with its grouped retrainings: the model of fold `k` trained again, by the same procedure, without group `h` of fold `l`. |
| `CVNet.Learner` | `CVNet/Estimable/Learner.lean:15` | A symmetric learner with bounded loss. |
| `CVNet.Learner.fit` | `CVNet/Estimable/Learner.lean:27` | Loss at `z` of the model trained on the observations of the sample `x` with index in `S`. |
| `CVNet.UnbiasedAt` | `CVNet/Estimable/Boundary.lean:19` | `T` is an unbiased estimator of the number `θ` from the i.i.d. observations `(Z_v)`, `v : ι`, with law `P`, and an independent random seed with law `ν`. |
| `CVNet.Estimable` | `CVNet/Estimable/Boundary.lean:302` | The number `θ A P` has an unbiased estimator from `n` observations: for every learner `A` there is a statistic, which may be chosen with full knowledge of `A` and may be randomised, that is unbiased for every population `P`. |
| `CVNet.Learner.kfold` | `CVNet/Estimable/KFold.lean:19` | The `K`-fold procedure of a symmetric learner: the model of fold `k`, after deletion of the points in `B`, is the learner applied to the observations outside fold `k` and outside `B`. |

### Smooth optimizers and AdamW

| definition | where | what it is |
|---|---|---|
| `CVNet.Optimizer` | `CVNet/SmoothOptimizer.lean:25` | A first-order optimizer on the parameter space `Θ` with internal state in `V`. * `start θ₀`: the state before the first step, built from the initial parameters; * `step t s g`: the state after step `t`, when the state is `s` and the average gradient of the batch of step `t` is `g`; * `param s`: the parameters contained in the state `s`. |
| `CVNet.Optimizer.unroll` | `CVNet/SmoothOptimizer.lean:34` | The state after `t` steps, as a function of the initial parameters `θ₀` and of the gradients `g 0, g 1, …` fed to the optimizer. |
| `CVNet.Reg` | `CVNet/SmoothOptimizer.lean:47` | The register `(θ₀, g₀, …, g_{T-1})`: initial parameters and the average gradients of the `T` steps, with the Euclidean norm. |
| `CVNet.Reg.slot` | `CVNet/SmoothOptimizer.lean:50` | Entry `t` of the register: `slot 0` are the initial parameters, `slot (t + 1)` is the gradient of step `t`. |
| `CVNet.Optimizer.regState` | `CVNet/SmoothOptimizer.lean:79` | The state after `t` steps as a function of the register. |
| `CVNet.TrainSetup` | `CVNet/SmoothOptimizer.lean:92` | `K`-fold training of a model with parameters in `Θ` by an optimizer: training loss and evaluation score of a single sample as functions of the parameters, the optimizer, the initial parameters `init k` of fold `k`, and the batches `batch k t` (sets of sample positions fixed before the data are seen). |
| `CVNet.TrainSetup.batchGrad` | `CVNet/SmoothOptimizer.lean:107` | The gradient fed to the optimizer at step `t` in fold `k` with the points `D` deleted: the sum of the gradients of the remaining training points of the batch, divided by the batch size. |
| `CVNet.TrainSetup.state` | `CVNet/SmoothOptimizer.lean:112` | Training. The state of the optimizer after `t` steps, fold `k`, points `D` deleted from the training set. |
| `CVNet.TrainSetup.theta` | `CVNet/SmoothOptimizer.lean:117` | The parameters after `t` steps. |
| `CVNet.TrainSetup.phi` | `CVNet/SmoothOptimizer.lean:120` | The score, at the point `ζ`, of the model trained for `T` steps on the training set of fold `k` without `D`. |
| `CVNet.TrainSetup.Regular` | `CVNet/SmoothOptimizer.lean:177` | What the register form needs: losses and scores are smooth in the parameters and measurable, the state is a smooth function of the register, and each update is differentiable at the states and gradients that can occur. |
| `CVNet.AdamWHP` | `CVNet/AdamW.lean:16` | Hyperparameters of AdamW: learning-rate schedule, weight-decay schedule, decay mask (`1` on decayed coordinates, `0` on the others, usually biases and normalization gains), and the two decay rates of the moment estimates. |
| `CVNet.AdamState` | `CVNet/AdamW.lean:25` | State of Adam: parameters `θ`, first-moment buffer `m`, second-moment buffer `v`. |
| `CVNet.adamW` | `CVNet/AdamW.lean:31` | AdamW as an optimizer in the sense above: the state is `(θ, m, v)`, started at `(θ₀, 0, 0)`; one step updates both moment buffers and the parameters, with bias correction, with `ε²` added under the square root and with decoupled weight decay. |
| `CVNet.AdamWHP.Bdd` | `CVNet/AdamW.lean:43` | The hyperparameters lie in a bounded family: schedules bounded by `A` over the `T` steps, mask in `[-1, 1]`, `0 ≤ β₁, β₂ < 1`. |
| `CVNet.TrainSetup.cv` | `CVNet/OptimizerBars.lean:42` | The `K`-fold procedure of the training set-up `U` with `T` steps: `φ x k D ζ` is the score at `ζ` of the model of fold `k` trained without the points `D`. |
| `CVNet.ParamModel` | `CVNet/OptimizerBars.lean:170` | A model with parameters in a fixed finite-dimensional space `Θ`. `loss l z θ` is the training loss and `score l z θ` the evaluation score of the sample `z` at the parameters `θ`; `l : Λ` are exogenous quantities that do not depend on the data, for example frozen weights. |
| `CVNet.ParamModel.ofCountable` | `CVNet/OptimizerBars.lean:181` | Samples with finitely or countably many values (token sequences, masks, labels): measurability is automatic. |
| `CVNet.ParamModel.setup` | `CVNet/OptimizerBars.lean:196` | `K`-fold training of the model `M`, exogenous quantities `l`, optimizer `O`, initial parameters `init k`, batches `B k t`. |
| `CVNet.IsAdamWRun` | `CVNet/AdamWBars.lean:18` | The recursion of AdamW written out for `θ t`, `m t`, `v t`; `grad t` is the gradient of the loss of batch `t` as a function of the parameters. |
| `CVNet.ParamModel.adamW` | `CVNet/AdamWBars.lean:123` | `K`-fold training of the model `M` with AdamW: exogenous quantities `l`, damping `ε`, hyperparameters `q`, initial parameters `init k`, batches `B k t`. |
| `CVNet.tfScores` | `CVNet/TransformerOptimizer.lean:21` | Score of class `a` on the input `s`: the network with the weights `f.wt w₀ θ`. |
| `CVNet.tfModel` | `CVNet/TransformerOptimizer.lean:36` | The Transformer classifier: training loss cross-entropy; evaluation score cross-entropy (`ce = true`) or Brier score; the frozen weights lie in the ball of radius `R`. |
| `CVNet.tfAdamW` | `CVNet/TransformerAdamW.lean:19` | `K`-fold fine-tuning of the Transformer with AdamW: base `w₀`, damping `ε`, hyperparameters `q`, initial trainable parameters `init k`, batches `B k t`. |
| `CVNet.TfAdamWSteps` | `CVNet/TransformerAdamW.lean:30` | The training of a fold is AdamW, line by line: the recursion `IsAdamWRun` with the gradients, with respect to the trainable parameters, of the average cross-entropy over the batch `B k t`. |
| `CVNet.SeedInit` | `CVNet/SeedTransformer.lean:18` | Random initial values: `init w k` is the initial value of fold `k` for the seed `w`; it is a measurable function of the seed and has norm at most `C₀`. |
| `CVNet.SeedBatches` | `CVNet/SeedTransformer.lean:23` | Random batches: for every seed `w` the batches `B w k t` are nonempty sets of training points of fold `k` with at least the fraction `1/ρ` of the training set (`TrainBatches`), and they are measurable functions of the seed. |

### The model trained on all data

| definition | where | what it is |
|---|---|---|
| `CVNet.GDSpec.psi` | `CVNet/DeployedModel.lean:30` | The gradient term of one sample at the parameter `θ`: `(read z)† (grad z (read z θ))`. |
| `CVNet.GDSpec.stp` | `CVNet/DeployedModel.lean:34` | One update of the state `u = (parameter, momentum)` with gradient `g`: `m ← mom·m + g`, `θ ← keep·θ - lr·m - ext·g`. |
| `CVNet.GDSpec.wrun` | `CVNet/DeployedModel.lean:38` | The training run from `θ₀` in which sample `s` enters the gradient of step `t` with weight `w t s`. |
| `CVNet.GDSpec.foldWt` | `CVNet/DeployedModel.lean:43` | The weight of sample `s` in the step-`t` gradient of fold `k`: `wt k t s / ((K-1) b)` outside fold `k`, zero inside. |
| `CVNet.GDSpec.allWt` | `CVNet/DeployedModel.lean:47` | The weight of sample `s` in the step-`t` gradient of the deployed model: the average of its `K` fold weights. |
| `CVNet.RowHyp` | `CVNet/DeployedModel.lean:86` | Single-sample readout moments: `E ‖read z‖^q ≤ Rp q` for every `q`, with the operator norm of the readout of one sample. |
| `CVNet.Inst.k0` | `CVNet/DeployedModel.lean:98` | The first fold. |
| `CVNet.Inst.parAll` | `CVNet/DeployedModel.lean:101` | The deployed parameter: the same rule (initial value, step sizes, momentum, decay), `κ.T` steps, on all `K b` points. |
| `CVNet.Inst.lossAll` | `CVNet/DeployedModel.lean:104` | The loss of the deployed model at the point `ζ`. |
| `CVNet.Inst.riskAll` | `CVNet/DeployedModel.lean:107` | The deployed risk `R(f_n)`: the expected loss, on a fresh point, of the model trained on the whole sample. |
| `CVNet.Inst.Balanced` | `CVNet/DeployedModel.lean:110` | The folds share the initial value, and at every step the batch of each fold has the same total weight. |
| `PolyPrice.gapOf` | `PolyPrice/DeployedPrice.lean:25` | The size of the difference between the deployed risk and the average fold risk, in units of `1/√n`. |

### Stable training for any number of steps

| definition | where | what it is |
|---|---|---|
| `CVNet.GDSpec.PlainGD` | `CVNet/StableTraining/StableRun.lean:22` | Gradient descent without momentum, with nonnegative step sizes. |
| `CVNet.GDSpec.stepLin` | `CVNet/StableTraining/StableRun.lean:39` | Derivative `M^B_t` of training step `t` along the run that leaves out the points of `B`: `keep_t I - lr_t L⁻¹ ∑_{s ∉ B} wt_s X_s† (grad z_s)'(X_s θ^B_t) X_s`, where `X_s = read z_s`. |
| `CVNet.GDSpec.transition` | `CVNet/StableTraining/StableRun.lean:46` | Transition operator `Φ^B(t, e) = M^B_{t-1} ∘ ⋯ ∘ M^B_e` of the linearised run from time `e` to time `t`; the identity when `t ≤ e`. |
| `CVNet.SubGaussianReading` | `CVNet/StableTraining/ReadingTails.lean:23` | Readings of a fixed direction have sub-Gaussian tails: `P(‖X_z a‖ > u ‖a‖) ≤ Cₓ exp(-u² / Cₓ)` for every fixed direction `a` and every `u ≥ 0`. |
| `CVNet.GDSpec.BoundedAmplification` | `CVNet/StableTraining/TameReadings.lean:24` | Bounded amplification of training on the data set `x`, fold `k`: one envelope `w t e` bounds the effect at time `t` of a unit perturbation of the gradient at step `e`, along every run that leaves out at most two points, and `∑_{e < t} w t e ≤ Λ` for every `t ≤ T`. |
| `CVNet.GDSpec.BoundedStack` | `CVNet/StableTraining/StableTrainingInterval.lean:28` | The stacked data matrix has operator norm at most `ϱ √n`. |
| `CVNet.GDSpec.StableTraining` | `CVNet/StableTraining/StableTrainingInterval.lean:32` | Stable training. Hypotheses on the training rule `S`, run for `T` steps, and on the data law `P`; `n = K b`. * `plain`: gradient descent (full batch or any batch schedule) with nonnegative step sizes and any decay factors, on losses whose gradient, like the evaluation loss, is bounded by `A` together with its derivatives up to order three; * `dim_le`: the readout has dimension at most `m` (the parameter space is unrestricted); * `reading`: readings of a fixed direction have sub-Gaussian tails with constant `Cx`; * `event`: outside an event of probability `Cω / n⁸` the data matrix has operator norm at most `ϱ √n`, and training amplifies perturbations by at most `Λ` in total. |
| `CVNet.GDSpec.linAt` | `CVNet/StableTraining/GroupedTangent.lean:55` | Derivative of training step `t` at the parameters `ϑ`, with the points of `G` left out of the batch gradient. |
| `CVNet.GDSpec.StableSteps` | `CVNet/StableTraining/GroupedTangent.lean:61` | Linearised steps are under control for every group of removed points: `D t` bounds the amplification accumulated up to time `t` along the stored run, and `D` stays below `Λ` for all `T` steps. |

### Random forests, and training with a random seed

| definition | where | what it is |
|---|---|---|
| `CVNet.withSeeds` | `CVNet/Estimable/RandomTraining.lean:20` | The run in which every model of fold `k` is trained with the seed `w k`. |
| `CVNet.looFactor` | `CVNet/Bagging/CenteringBias.lean:13` | The factor `h_b = 2/√(b-1) + 1/(b-1)` of the centring error. |
| `CVNet.CVArray.tableEnergy` | `CVNet/Bagging/CenteringBias.lean:19` | The energy of the deletion table: `n⁻¹ ∑_{p,q} E d_{pq}²`. |
| `CVNet.BaggedLearner` | `CVNet/Bagging/Forest.lean:14` | A bagged learner with its score. |
| `CVNet.BaggedLearner.kept` | `CVNet/Bagging/Forest.lean:33` | The trees whose bag contains no point of `D`. |
| `CVNet.BaggedLearner.vote` | `CVNet/Bagging/Forest.lean:36` | The prediction of the forest without `D`: the average of the trees whose bag contains no point of `D`; the fixed value `noTree` when there is no such tree. |
| `CVNet.BaggedLearner.forest` | `CVNet/Bagging/Forest.lean:108` | The forest as a `K`-fold procedure. `s` is the list of the seeds of the `B` trees; the model without `D` is the average of the trees that avoid `D`. |
| `CVNet.BaggedLearner.run` | `CVNet/Bagging/Forest.lean:116` | The run: fold `k` grows its `B` trees with the seeds `S k 0, …, S k (B-1)`. |
| `CVNet.drawLaw` | `CVNet/Bagging/Bootstrap.lean:13` | The uniform law on the lists of `m` draws with replacement from `L` positions. |
| `CVNet.TreeSpec` | `CVNet/Bagging/Bootstrap.lean:32` | A rule for growing a tree from `m` drawn points out of `L`. |
| `CVNet.TrainOrder` | `CVNet/Bagging/Bootstrap.lean:42` | An enumeration of the training points of every fold: the order in which they are stored. |
| `CVNet.bootstrapForest` | `CVNet/Bagging/Bootstrap.lean:45` | The random forest with bootstrap draws. The seed of a tree is the pair of its draws `D` and its own randomness `u`; the tree of fold `k` is grown from the training points at the positions `D 0, …, D (m-1)`, and its bag is the set of these points. |
| `CVNet.treeLaw` | `CVNet/Bagging/Bootstrap.lean:72` | The law of the seed of a tree: uniform draws and independent own randomness. |
| `CVNet.BaggedLearner.runLaw` | `CVNet/Bagging/ForestBias.lean:16` | The law of one run: `B` independent trees in every fold, those of fold `k` with law `ν k`, and an i.i.d. sample independent of all trees. |
| `CVNet.BaggedLearner.forestS2` | `CVNet/Bagging/ForestBias.lean:20` | `s² = E[(√n (R̂ - R̄))²]` over trees and data; `R̄` is the average true risk of the `K` forests that were trained. |
| `CVNet.BaggedLearner.meanVhat` | `CVNet/Bagging/ForestBias.lean:24` | The mean of the variance estimate over trees and data. |
| `CVNet.CVArray.SqInt` | `CVNet/Bagging/SquareIntegrable.lean:25` | The loss at a new point is square integrable, for the `K` fold models and for the models with one training point deleted. |

### Two gradient steps on small networks; learning rules on a sample

| definition | where | what it is |
|---|---|---|
| `PriceOfTable.Pt` | `PriceLean/CV.lean:9` | Index of a data point: its fold and its position inside the fold; `n = K·b`. |
| `PriceOfTable.Rule` | `PriceLean/CV.lean:12` | A learning rule: the loss as a function of the training sample (a multiset) and the test point. |
| `PriceOfTable.outFold` | `PriceLean/CV.lean:16` | Points outside fold `k`. |
| `PriceOfTable.trainSet` | `PriceLean/CV.lean:22` | Training sample of fold `k`. |
| `PriceOfTable.lossTable` | `PriceLean/CV.lean:25` | The loss table: every point is scored by the model trained without its fold. |
| `PriceOfTable.Rhat` | `PriceLean/CV.lean:28` | The cross-validation estimate: average of the whole table. |
| `PriceOfTable.foldRisk` | `PriceLean/CV.lean:33` | Risk of the fold-`k` model at an independent new point. |
| `PriceOfTable.Rbar` | `PriceLean/CV.lean:37` | The target: average of the `K` fold risks (random). |
| `PriceOfTable.resid` | `PriceLean/CV.lean:41` | Centred loss `J_p = e_p - R_{k(p)}`. |
| `PriceOfTable.sampleLaw` | `PriceLean/CV.lean:45` | Law of an i.i.d. sample. |
| `PriceOfTable.Dn` | `PriceLean/CV.lean:51` | `D = n⁻¹ ∑ E J_p²`: average conditional within-fold variance. |
| `PriceOfTable.Cn` | `PriceLean/CV.lean:55` | `C = n⁻¹ ∑_{different folds} E J_p J_q`: the cross-fold covariance term. |
| `PriceOfTable.Regular` | `PriceLean/Final.lean:13` | Regularity of the member populations: no integral takes the conventional value `0` of a non-integrable function. |
| `TwoStepNetwork.signCoin` | `PriceLean/TwoSteps/Corollaries.lean:15` | A fair coin with the values `1` and `-1`. |
| `TwoStepNetwork.WideIdx` | `PriceLean/TwoSteps/Wide.lean:14` | Index set of the parameters of a network with `h` hidden layers and the widths `m 0` (input), `m 1, …, m h`: the output weights, and the entries of the hidden matrices. |
| `TwoStepNetwork.WideParams` | `PriceLean/TwoSteps/Wide.lean:18` | Parameters of the wide network. |
| `TwoStepNetwork.layer` | `PriceLean/TwoSteps/Wide.lean:24` | The weight matrix that maps layer `l` to layer `l + 1` (zero if there is no such layer). |
| `TwoStepNetwork.hidden` | `PriceLean/TwoSteps/Wide.lean:28` | The values in layer `l` for the input `v`: `z_0 = v`, `z_{l+1} = W_{l+1} z_l`. |
| `TwoStepNetwork.wideNet` | `PriceLean/TwoSteps/Wide.lean:33` | The wide network `f(v) = aᵀ W_h ⋯ W_1 v`. |
| `TwoStepNetwork.wideTrainLoss` | `PriceLean/TwoSteps/Wide.lean:36` | Average squared loss of the wide network on pairs `(x, y)`; the input is the vector `x v₀`. |
| `TwoStepNetwork.wideStep` | `PriceLean/TwoSteps/Wide.lean:40` | One full-batch gradient step on all entries of all layers, with one step size. |
| `TwoStepNetwork.wideRule` | `PriceLean/TwoSteps/Wide.lean:44` | The learning rule: two gradient steps from `Θ₀`, scored with the same squared loss. |
| `TwoStepNetwork.wideStart` | `PriceLean/TwoSteps/Wide.lean:48` | Initial value: output weights zero, hidden matrices `ω_l Q_l`. |
| `TwoStepNetwork.widths` | `PriceLean/TwoSteps/Wide.lean:362` | Widths of a network with one number as input and hidden layers of width `w`. |
| `TwoStepNetwork.layersOf` | `PriceLean/TwoSteps/Wide.lean:367` | The first matrix is the column `u`, the others are the square matrices `O 0, O 1, …`. |

## Intervals and widths

164 definitions, 429 lines.

### Normal distribution

| definition | where | what it is |
|---|---|---|
| `PriceOfTable.Phi` | `PriceLean/Normal.lean:9` | Standard normal distribution function `Φ`. |
| `PriceOfTable.zq` | `PriceLean/Normal.lean:12` | Upper `q` quantile `z_q` of the standard normal: the smallest `z` with `Φ(z) ≥ 1 - q`. |
| `CVNet.IsTwoSided` | `CVNet/StatBase.lean:12` | Characterises the upper `α` quantile of the standard normal: `P(\|N\| ≤ z) = 1 - α`. |
| `PolyPrice.gIn` | `PolyPrice/Usual.lean:13` | Probability that a standard normal falls into `[-u, u]`. |
| `PubRecord.nrm` | `PubRecord/OwnCover.lean:163` | Probability that a standard normal falls into `[-w, w]`. |

### Reading the covariance from recorded training runs

| definition | where | what it is |
|---|---|---|
| `CVNet.srcs` | `CVNet/TraceDef.lean:9` | All source designs: `h` points drawn from every fold. |
| `CVNet.srcPts` | `CVNet/TraceDef.lean:13` | The points drawn. |
| `CVNet.remSet` | `CVNet/TraceDef.lean:16` | Points removed from the curvature when the sources of fold `l` are linearised: all sources if `all = true`, only those of fold `l` if `all = false`. |
| `CVNet.srcMean` | `CVNet/TraceDef.lean:21` | Average over the source design (independent across folds, uniform, without replacement). |
| `CVNet.sg` | `CVNet/TraceDef.lean:25` | The number `1` or `-1` that belongs to a random bit. |
| `CVNet.signMean` | `CVNet/TraceDef.lean:28` | Average over independent uniform signs. |
| `CVNet.GDSpec.curv` | `CVNet/TraceDef.lean:42` | Curvature at step `t` of fold `k` after removing `G`, applied to the direction `ϑ`; evaluated along the full training trajectory, the denominator is still `L`. |
| `CVNet.GDSpec.force` | `CVNet/TraceDef.lean:48` | Forcing of the source `j` at step `t` in fold `k`: its own gradient term. |
| `CVNet.GDSpec.tanF` | `CVNet/TraceDef.lean:53` | Tangent trajectory (parameter direction, momentum direction) with forcing `f`; it shares the step sizes, momentum and weight decay of the training run, and `w` is the compensation factor of the curvature. |
| `CVNet.GDSpec.tan` | `CVNet/TraceDef.lean:64` | Tangent trajectory of the source `j`. |
| `CVNet.GDSpec.dtil` | `CVNet/TraceDef.lean:68` | Difference table without retraining: first-order reading, for the source `j`, of the loss of the fold-`i.1` model at the point `i`; zero inside a fold. |
| `CVNet.GDSpec.ChatSign` | `CVNet/TraceDef.lean:82` | The covariance estimate `Ĉ` with one set of random signs, computed from the tangents along the recorded training runs. |
| `CVNet.Inst.Vtr` | `CVNet/TraceDef.lean:93` | Variance estimate without retraining: within-fold sample variance plus `Ĉ` (one set of random signs). |
| `CVNet.PairSigns` | `CVNet/Reading/Defs.lean:9` | Signs for every fold pair: `e k (l, j)` is `ξ_j^{(k,l)}` (`k` the fold of the test points, `(l, j)` the source). |
| `CVNet.GDSpec.dfold` | `CVNet/Reading/Defs.lean:29` | `Δ̃_ij = ⟨∇_θ e(θ_T^{(k)}; z_i), D̃_{j,T}^{(k,l)}⟩` for arbitrary `i ∈ I_k` and `j ∈ A_l`: compensation factor 1, and only the sources of fold `l` are removed from the curvature. |
| `CVNet.GDSpec.dcen` | `CVNet/Reading/Defs.lean:34` | `Δ̇_ij = Δ̃_ij - (b-1)⁻¹ ∑_{u ∈ I_k ∖ i} Δ̃_uj`: leave-one-out centring over the whole test fold. |
| `CVNet.chatOf` | `CVNet/Reading/MultistepTangent.lean:15` | The estimate `Ĉ_h` as a function of a table of readings `D = (Δ̃_ij)`. |
| `CVNet.chatSignOf` | `CVNet/Reading/MultistepTangent.lean:21` | The estimate with random signs as a function of a table of readings; `e k (l, j)` is the sign of the source `(l, j)` for the test points of fold `k`. |
| `CVNet.ReadTab` | `CVNet/Reading/AsTable.lean:12` | A table of readings: an `n × n` table `(Δ̃_ij)` for every sample and every source design. |
| `CVNet.LSpec.tan` | `CVNet/Reading/History.lean:166` | The first-order effect of the source `j` on the parameters after `t` steps, carried along the recorded training run of fold `k`, with the points `R` removed from the curvature; this is the tangent table `D̃`. |
| `CVNet.LSpec.dfold` | `CVNet/Reading/History.lean:192` | `Δ̃_ij = ⟨∇_θ e(θ_T^{(k)}; Z_i), D̃_{j,T}^{(k,l)}⟩` with `k = i.1`, `l = j.1` and `R_{k,l} = A_l` (the `h` sources drawn in fold `l`); zero inside a fold. |
| `CVNet.LInst.Chat` | `CVNet/Reading/HistoryMain.lean:242` | The covariance estimate read from `h` sources per fold, `Ĉ_h = b²/(h² n) ∑_{k≠l} ∑_{i∈A_k, j∈A_l} Δ̇_ij Δ̇_ji`. |
| `CVNet.looCenter` | `CVNet/Reading/Passes.lean:20` | Leave-one-out centring of a column: `(P_b v)_i = v_i - (b-1)⁻¹ ∑_{u ≠ i} v_u`. |
| `CVNet.LInst.ChatRad` | `CVNet/Reading/Rademacher.lean:13` | The same estimate with one random sign per source, shared by all pairs of folds: the single-sign estimator `Ĉ_h^ξ`. |
| `CVNet.GDSpec.ChatPair` | `CVNet/TwoFolds/Defs.lean:27` | `Ĉ^{pair}_{kl} = K(K-1)/2 · 2b²/(h² n) ∑_{i∈A_k} ∑_{j∈A_l} Δ̇_ij Δ̇_ji`: the contribution of one fold pair times the number of pairs. |
| `CVNet.GDSpec.ChatPairRad` | `CVNet/TwoFolds/Defs.lean:33` | `Ĉ^{pair,ξ}_{kl} = K(K-1)/2 · 2b²/(h² n) ∑_{i∈A_k} (∑_{j∈A_l} ξ_j Δ̇_ij)(∑_{j∈A_l} ξ_j Δ̇_ji)` with `ξ_j = sg (ξ (l, j))`: one sign for each of the `h` sources of fold `l`, the same signs in both directions. |
| `CVNet.GDSpec.curvOn` | `CVNet/TwoFolds/TwoPasses.lean:18` | Curvature of step `t` applied to the direction `ϑ`, training points without `G`, evaluated at the trajectory point `p t`. |
| `CVNet.GDSpec.curvTOn` | `CVNet/TwoFolds/TwoPasses.lean:24` | The transpose of the map `curvOn`. |
| `CVNet.GDSpec.forceOn` | `CVNet/TwoFolds/TwoPasses.lean:29` | Gradient term of the source `j` at step `t`. |
| `CVNet.GDSpec.readOn` | `CVNet/TwoFolds/TwoPasses.lean:33` | Gradient in the parameters of the evaluation loss at the point `i`, taken at the parameter `θ`. |
| `CVNet.GDSpec.fwdOn` | `CVNet/TwoFolds/TwoPasses.lean:39` | A forward pass: training linearised along the trajectory `p`, with a forcing `f t` at every step; step sizes, momentum and weight decay as in training. |
| `CVNet.GDSpec.bwdOn` | `CVNet/TwoFolds/TwoPasses.lean:49` | A backward pass from the end point and the direction `ν` along the trajectory `q`; term `r` is the adjoint (parameters, momentum) after `r` steps. |
| `CVNet.GDSpec.signPadOn` | `CVNet/TwoFolds/TwoPasses.lean:58` | The signs at the sources of fold `l`, set to zero at points that were not drawn. |
| `CVNet.GDSpec.foldPts` | `CVNet/TwoFolds/TwoPasses.lean:61` | The points of fold `m` with position in `A`. |
| `CVNet.GDSpec.pairFwd` | `CVNet/TwoFolds/TwoPasses.lean:64` | End point of the forward pass along the trajectory `p` of fold `k`; the forcing is the sum of the gradients of the `h` sources of fold `l` times their signs. |
| `CVNet.GDSpec.pairSeed` | `CVNet/TwoFolds/TwoPasses.lean:69` | Seed of the backward pass: the readout directions of all of fold `l` with coefficients "signs extended by zero, then leave-one-out centred". |
| `CVNet.GDSpec.pairBwd` | `CVNet/TwoFolds/TwoPasses.lean:74` | Multiplier of step `t` given by the backward pass along the trajectory `q` of fold `l`; the sources of fold `k` are removed from the curvature. |
| `CVNet.GDSpec.twoPass` | `CVNet/TwoFolds/TwoPasses.lean:81` | The program that computes the two-fold estimate with one forward pass along the trajectory of fold `k` and one backward pass along the trajectory of fold `l`. |
| `PolyPrice.VtwoFold` | `PolyPrice/TwoFold.lean:16` | Variance estimate that reads two folds only: the within-fold sample variance `D̂` (from the loss table) plus `Ĉ^{pair,ξ}_{kl}`, computed by one forward pass (trajectory of fold `k`) and one backward pass (trajectory of fold `l`). |
| `CVNet.TrainSetup.batchTan` | `CVNet/SmoothOptimizer.lean:123` | The derivative of the gradient fed at step `t` with respect to the weight of the training point `j`, when the parameters move in the direction `ϑ`: the gradient of `j` itself if `j` is in the batch, plus the Hessians of the training points of the batch outside `R`, applied to `ϑ`. |
| `CVNet.TrainSetup.tangent` | `CVNet/SmoothOptimizer.lean:129` | The derivative of training with respect to the weight of the training point `j`, propagated along the saved run through the optimizer's own update: `ṡ₀ = 0`, `ṡ_{t+1} = D(step t)(s_t, ĝ_t)[ṡ_t, ġ_t]`. |
| `CVNet.TrainSetup.table` | `CVNet/SmoothOptimizer.lean:136` | The table read from one training run. Entry `(i, j)`, `j` in another fold than `i`: the gradient of the score of sample `i` at the trained parameters of the fold of `i`, paired with the parameter part of the tangent of `j`. |

### Coverage, width and error of these readings

| definition | where | what it is |
|---|---|---|
| `CVNet.CVArray.cover` | `CVNet/StatBase.lean:18` | Coverage: `P(\|√n (R̂ - R̄)\| ≤ z √V̂)`; the half-width is zero when `V̂ ≤ 0`. |
| `CVNet.CVArray.ci` | `CVNet/Interval.lean:12` | The studentized interval, `R̂ ± z √(max V̂ 0 / n)` with `n = K b`. |
| `CVNet.ReadRad` | `CVNet/Unbounded/Reading.lean:15` | For a procedure `A`, a sample law `P`, a table of readings `D` and `h` sources per fold: three mean absolute errors are at most `r`, and all integrands are integrable. |
| `CVNet.CovRad` | `CVNet/Unbounded/Reading.lean:31` | The coverage of `\|√n (R̂ - R̄)\| ≤ z √(V̂ᵗʳ)`, in both forms, differs from `1 - α` by at most `η`. |
| `CVNet.WidRad` | `CVNet/Unbounded/Reading.lean:39` | The width of the interval divided by the ideal width `2 z √(s²/n)` differs from 1 by at most `η` in mean absolute value. |
| `CVNet.BarsOK` | `CVNet/Unbounded/Bars.lean:13` | Four conclusions about error bars with tolerance `η`: coverage and relative width, for the readings from a single training pass and for deletion with retraining. |
| `PolyPrice.readCover` | `PolyPrice/Duo.lean:98` | Probability that the readout interval `R̂ ± z√(V̂/n)` covers `R̄`, averaged over the data, the draw of `h` sources per fold and the signs. |
| `PolyPrice.readErr` | `PolyPrice/Duo.lean:105` | Mean distance between the readout variance estimate `V̂` and a number `s`, averaged over the data, the draw of sources and the signs; values in `[0, ∞]`, equal to `∞` when not integrable. |
| `PolyPrice.readWidth` | `PolyPrice/Duo.lean:112` | Expected width of the same interval; values in `[0, ∞]`, equal to `∞` when not integrable. |
| `PolyPrice.pairCover` | `PolyPrice/TwoFold.lean:22` | Probability that the two-fold interval `R̂ ± z√(V/n)` covers `R̄`, averaged over the data, the draw of sources and the signs. |
| `PolyPrice.pairErr` | `PolyPrice/TwoFold.lean:29` | Mean distance between the two-fold variance estimate and a number `s`; values in `[0, ∞]`, equal to `∞` when not integrable. |
| `PolyPrice.pairWidth` | `PolyPrice/TwoFold.lean:35` | Expected width of the two-fold interval; values in `[0, ∞]`, equal to `∞` when not integrable. |
| `PolyPrice.usualCover` | `PolyPrice/Usual.lean:48` | Coverage of the textbook interval `R̂ ± z_{α/2}√(D̂/n)`. |
| `PolyPrice.readCoverOf` | `PolyPrice/DeployedRead.lean:24` | Coverage of a target `g`, a function of the sample, by the reading interval `R̂ ± z√(V̂/n)`; same average over the data, the sampled sources and the signs as in `readCover`, which is the case `g = R̄`. |
| `PolyPrice.readCoverTwo` | `PolyPrice/DeployedRead.lean:30` | Probability that one and the same reading interval covers both `R̄` and the target `g`. |

### Confidence sets that read only loss tables

| definition | where | what it is |
|---|---|---|
| `PriceOfTable.tableLaw` | `PriceLean/CV.lean:60` | Law of the loss table. |
| `PriceOfTable.coverage` | `PriceLean/CV.lean:70` | Probability that a confidence set `C`, computed from the loss table and an independent seed `u ~ ν`, covers the target `R̄`. |
| `PriceOfTable.meanWidth` | `PriceLean/CV.lean:76` | Expected width of a confidence set (expected Lebesgue measure, with values in `[0,∞]`). |
| `PriceOfTable.plainWidth` | `PriceLean/Limit.lean:11` | Textbook width `2 z_{α/2} √(D/n)` when the cross-fold covariance is zero and `D` is known. |
| `NetPrice.tbl` | `NetPrice/Lower.lean:26` | The loss table: the loss of every sample point under the model of its fold. |
| `NetPrice.tableCover` | `NetPrice/Lower.lean:29` | Probability that an interval `[A, B]`, computed from the loss table and an independent seed `ν`, covers `R̄`. |
| `NetPrice.tableWidth` | `NetPrice/Lower.lean:34` | Expected width of the same interval (a reversed interval counts as width zero). |
| `NetPrice.tMean` | `NetPrice/Upper.lean:15` | Mean of the table (this is `R̂`). |
| `NetPrice.tVar` | `NetPrice/Upper.lean:18` | Average within-fold sample variance of the table (this is `D̂`). |
| `NetPrice.loT` | `NetPrice/Upper.lean:22` | Left endpoint `R̂ - z √(m D̂ / n)`, computed from the table alone (no seed). |
| `NetPrice.hiT` | `NetPrice/Upper.lean:24` | Right endpoint `R̂ + z √(m D̂ / n)`. |
| `PolyPrice.tbl` | `PolyPrice/Duo.lean:80` | The loss table: the loss of every sample point under the model of its fold. |
| `PolyPrice.tableCover` | `PolyPrice/Duo.lean:83` | Probability that the interval `[A, B]` covers `R̄`; the endpoints read only the loss table and an independent seed `ν`. |
| `PolyPrice.tableWidth` | `PolyPrice/Duo.lean:88` | Expected width of the same interval (a reversed interval counts as width zero), with values in `[0, ∞]`; it is `∞` when not integrable. |
| `PolyPrice.pathTbl` | `PolyPrice/Path.lean:13` | All loss tables along the training path: the loss at every sample point of the held-out model after step `t`, for `t = 0, …, T`. |
| `PolyPrice.setCover` | `PolyPrice/Path.lean:19` | Probability that a confidence set `C`, computed from all `T+1` tables, covers `R̄`: given the tables `t` and the seed `u`, the reported set is `{r \| ((t, u), r) ∈ C}`. |
| `PolyPrice.setSize` | `PolyPrice/Path.lean:24` | Expected length (Lebesgue measure) of the same set; values in `[0, ∞]`, equal to `∞` when not integrable. |
| `PolyPrice.setCoverOf` | `PolyPrice/DeployedPrice.lean:28` | Probability that the set `C`, read from the `T+1` loss tables of the path and an independent seed, contains the target `g`: on seeing the tables `t` and the seed `u` one reports `{r \| ((t, u), r) ∈ C}`. |
| `PolyPrice.tableCoverOf` | `PolyPrice/DeployedHeadline.lean:29` | Probability that the interval `[A, B]`, read from the final loss table and an independent seed, covers the target `g`. |

### Public records of two runs

| definition | where | what it is |
|---|---|---|
| `PubRecord.lossA` | `PubRecord/Pub.lean:14` | Loss column of the first learner after step `t`, `t = 0, …, T₁`; the last one is the column usually published. |
| `PubRecord.lossB` | `PubRecord/Pub.lean:18` | Loss column of the second learner after step `t`, `t = 0, …, T₂`. |
| `PubRecord.PubIn` | `PubRecord/Pub.lean:21` | Format of the public record: the loss columns of both learners at every step and two exact values of `s²`. |
| `PubRecord.pub` | `PubRecord/Pub.lean:26` | The public record: the loss columns of both learners at every step together with the exact `s² = E[(√n(R̂ - R̄))²]` of each learner (so both true standard errors `√(s²/n)` are known exactly). |
| `PubRecord.gap` | `PubRecord/Pub.lean:32` | The quantity to be covered: the difference of the true risks, `R̄¹ - R̄²`. |
| `PubRecord.pubSetCover` | `PubRecord/Pub.lean:35` | Probability that a confidence set `C`, computed from the public record and an independent seed `ν`, covers `R̄¹ - R̄²`: given the record `r` and the seed `u`, the reported set is `{t \| ((r, u), t) ∈ C}`. |
| `PubRecord.pubSetSize` | `PubRecord/Pub.lean:41` | Expected length (Lebesgue measure) of the same set; values in `[0, ∞]`, equal to `∞` when not integrable. |
| `PubRecord.pubCover` | `PubRecord/Pub.lean:46` | Probability that an interval `[A, B]`, computed from the public record and an independent seed `ν`, covers `R̄¹ - R̄²`. |
| `PubRecord.pubWidth` | `PubRecord/Pub.lean:51` | Expected width of the same interval (a reversed interval counts as width zero); values in `[0, ∞]`, equal to `∞` when not integrable. |
| `PubRecord.Rec` | `PubRecord/Rec.lean:12` | The public record of one run: the source design, the loss column, and two additional columns indexed by the sources. |
| `PubRecord.recOf` | `PubRecord/Rec.lean:31` | The record published after one cross-validation with `T` steps of the rule `S` on the sample `x`. |
| `PubRecord.Rec.mean` | `PubRecord/Rec.lean:44` | Difference of the two cross-validation losses, `R̂¹ - R̂²`. |
| `PubRecord.Rec.var` | `PubRecord/Rec.lean:47` | Variance estimate for the difference: the within-fold sample variance of the difference of the two loss columns plus `(b/h)²/n · ∑_{i ∈ A} (β¹_i - β²_i)(α¹_i - α²_i)`. |
| `PubRecord.Rec.half` | `PubRecord/Rec.lean:54` | Half-width `z √(V̂/n)` of the interval. |
| `PubRecord.recA` | `PubRecord/Rec.lean:63` | The public record of the first run. |
| `PubRecord.recB` | `PubRecord/Rec.lean:65` | The public record of the second run. |
| `PubRecord.recCover` | `PubRecord/Read.lean:16` | Probability that the interval `(R̂¹ - R̂²) ± z√(V̂/n)`, computed from two public records, covers `R̄¹ - R̄²`, averaged over the data, the draw of `h` sources per fold and the signs. |
| `PubRecord.recWidth` | `PubRecord/Read.lean:23` | Expected width of the same interval, with values in `[0, ∞]`. |
| `PubRecord.recErr` | `PubRecord/Read.lean:29` | Mean distance between the variance estimate read from the two records and a number `s`, with values in `[0, ∞]`. |
| `PubRecord.Pair.ref` | `PubRecord/Main.lean:12` | Textbook width `2 z_{α/2} √(D_diff/n)` of the difference of the two runs on the easy population. |
| `PubRecord.ownCover` | `PubRecord/OwnCover.lean:158` | Probability that the textbook interval `R̂ ± z√(D̂/n)` covers `R̄`; `D̂` is the average within-fold sample variance, computed from one loss column. |
| `PubRecord.diffCover` | `PubRecord/MainOwn.lean:32` | Probability that the textbook interval `(R̂¹ - R̂²) ± z√(D̂_diff/n)` covers `R̄¹ - R̄²`; `D̂_diff` is the average within-fold sample variance of the difference of the two loss columns. |

### Reading the final models, and retraining without a group of points

| definition | where | what it is |
|---|---|---|
| `Ladder.Retrain.Uhat` | `Ladder/AnyGroups.lean:206` | Effect of leaving out group `h` of fold `l` on the held-out losses of group `g` of fold `k`, compared with its effect on the rest of fold `k`. |
| `Ladder.Retrain.Chat` | `Ladder/AnyGroups.lean:211` | The missing covariance computed from held-out losses alone: average of the products `Uhat · Uhat` over ordered pairs of groups in different folds. |
| `Ladder.pairMean` | `Ladder/AnyNoLabels.lean:19` | Mean over ordered pairs of different folds. |
| `Ladder.freshGap` | `Ladder/NetBridge.lean:114` | Squared difference of the losses of two fold models at `m` labelled fresh points, averaged over the points and over pairs of folds. |
| `Ladder.gapVar` | `Ladder/NetBridge.lean:118` | The variance used by the interval that keeps the final models: `D̂ + min(c D̂, (K-1)/2 · a)`, for a reading `a` of the disagreement of the final models. |
| `Ladder.onePt` | `Ladder/NetReading.lean:91` | Squared difference of the losses at one labelled fresh point, averaged over pairs of folds. |
| `Ladder.labelFreeGap` | `Ladder/NetInterval.lean:43` | The label-free reading. At each fresh input the largest squared difference of the losses of two fold models over all observations with that input; averaged over fresh inputs and pairs of folds. |
| `Ladder.gapHalf` | `Ladder/NetInterval.lean:61` | Half-width `z √(V/n)`, `V = Dhat + min (c · Dhat) ((K-1)/2 · a)`, where `a` is a reading of the disagreement at the fresh points. |
| `Ladder.gapCover` | `Ladder/NetInterval.lean:64` | Probability, over the data and the fresh points, that `Rhat ± z √(V/n)` covers the average risk of the fold models. |
| `Ladder.gapWidth` | `Ladder/NetInterval.lean:69` | Mean width of the same interval. |
| `Ladder.GapInterval` | `Ladder/NetInterval.lean:162` | What the interval delivers with worst-case factor `c` and reading `a`: coverage up to `η`; for every data set at least the textbook width, at most `√(1+c)` times it, at most `√(1 + (K-1)/2 · a / Dhat)` times it; and the same on average. |
| `Ladder.groupTotal` | `Ladder/NetGroups.lean:39` | Centred held-out total of group `g` of fold `k`, for the model trained without the observations of `B`. |
| `Ladder.groupCov` | `Ladder/NetGroups.lean:45` | `n⁻¹ ∑ E (T - T⁻)(T' - T'⁻)` over ordered pairs of groups in different folds: `T` is the centred held-out total of group `g` of fold `k`, `T⁻` the same after retraining without group `h` of fold `l`; `T'`, `T'⁻` with the roles exchanged. |
| `Ladder.groupChat` | `Ladder/NetGroups.lean:52` | The version computed from held-out losses alone: `e_i - e_i⁻` summed over a group, minus the same average over the rest of the fold. |
| `Ladder.lackAvg` | `Ladder/NetGroups.lean:157` | Average, over the observations outside the two groups, of the covariance of two held-out losses when the model of fold `k` was trained without group `h` of fold `l` and the model of fold `l` without group `g` of fold `k`. |
| `Ladder.retrainWidth` | `Ladder/FourRungs.lean:84` | Mean width of `Rhat ± z √(Vhat/n)`, `Vhat = Dhat +` the computable cross-fold term with groups of one observation. |
| `Ladder.meanDis` | `Ladder/FourRungs.lean:135` | Mean squared difference of the losses of two final models at a fresh point, averaged over pairs of folds. |

### Averages over a random seed

| definition | where | what it is |
|---|---|---|
| `CVNet.seedCover` | `CVNet/SeedAverage.lean:29` | The event that the interval `R̂ ± z √(max(V, 0) / n)` contains the target `R̄`, for the seed `q.1` and the sample `q.2`; `V` is an estimate of the variance `s²`. |
| `CVNet.seedWidth` | `CVNet/SeedAverage.lean:33` | `\|width / ideal width - 1\|`, where the ideal width is `2 z √(s²/n)` with the true variance `s²` of the procedure with seed `q.1`. |
| `CVNet.SeedInterval` | `CVNet/SeedAverage.lean:42` | What is claimed for one interval, averaged over the seed and the sample: the coverage is within `η + P(seed ∉ G)` of `1 - α`, and over the good seeds `G` the mean of `\|width / ideal width - 1\|` is at most `η`. |
| `CVNet.seedVar` | `CVNet/SeedAverage.lean:51` | Variance estimate of one training run without signs, `D̂ + Ĉ_h`, with sources `a`. |
| `CVNet.seedVarSign` | `CVNet/SeedAverage.lean:55` | Variance estimate of one training run with random signs, `D̂ + Ĉ_h^ξ`, with sources `aξ.1` and one sign `aξ.2 j` per source `j`. |
| `CVNet.SeedBars` | `CVNet/SeedAverage.lean:59` | These claims for three intervals: the two readings from a single training pass, with and without random signs, for all `b^τ ≤ h ≤ b^{1-τ}`, and deletion with retraining. |

### Sampled source points, for an arbitrary learner

| definition | where | what it is |
|---|---|---|
| `CVNet.sampledForm` | `CVNet/AnyLearner/SampledSources.lean:143` | One reading of the quadratic form `Qform M`: sources `a`, signs `e`. |
| `CVNet.Round` | `CVNet/AnyLearner/SampledMain.lean:23` | One round of sampling: the sources of every fold, and a sign for every point. |
| `CVNet.Round.instMeasurableSpace` | `CVNet/AnyLearner/SampledMain.lean:30` | The measurable structure on rounds: every set of rounds is measurable. |
| `CVNet.Round.src` | `CVNet/AnyLearner/SampledMain.lean:33` | The sources. |
| `CVNet.Round.sign` | `CVNet/AnyLearner/SampledMain.lean:35` | The signs. |
| `CVNet.Round.admissible` | `CVNet/AnyLearner/SampledMain.lean:38` | The admissible rounds: `h` sources in every fold, arbitrary signs. |
| `CVNet.Round.law` | `CVNet/AnyLearner/SampledMain.lean:41` | Law of one round: uniform sources without replacement, independent across folds, and independent uniform signs. |
| `CVNet.Round.lawR` | `CVNet/AnyLearner/SampledMain.lean:72` | Law of `R` independent rounds. |

### Variance estimates without retraining, for stable training

| definition | where | what it is |
|---|---|---|
| `CVNet.GDSpec.tangentTable` | `CVNet/StableTraining/TangentTable.lean:107` | The deletion table without retraining. Entry `(i, j)`, for points of different folds: the derivative of the loss at `i` in the direction in which the parameters of the fold model of `i` move, to first order, when `j` is deleted. |
| `CVNet.GDSpec.tangentVhat` | `CVNet/StableTraining/TangentTable.lean:114` | Variance estimate without retraining, all points as sources. |
| `CVNet.GDSpec.twoPassVhat` | `CVNet/StableTraining/TwoPassReading.lean:28` | Variance estimate from two linear passes per fold and round. The within-fold sample variance plus the average over `R` rounds of the signed reading of the centred table `GDSpec.dtil`, in which all sources of the round are left out of the linearisation. |

### A few more fits of a black box

| definition | where | what it is |
|---|---|---|
| `EchoFit.Tuning` | `EchoFit/Defs.lean:16` | The two tuning constants of the algorithm. |
| `EchoFit.resp` | `EchoFit/Defs.lean:83` | Changes of the held-out losses of the first fold after the points `G` of the second fold have been removed, minus their average. |
| `EchoFit.psi` | `EchoFit/Defs.lean:88` | Smoothed absolute value `√(u² + τ²)`. |
| `EchoFit.wgt` | `EchoFit/Defs.lean:91` | Selection weights `(√(u² + τ²) + ω u) / 2` of the second sampling step. |
| `EchoFit.cap` | `EchoFit/Defs.lean:94` | Scale factor `min (h / Σ w) (theta / max w)` turning weights into probabilities. |
| `EchoFit.prob` | `EchoFit/Defs.lean:97` | Selection probabilities of the second sampling step. |
| `EchoFit.reading` | `EchoFit/Defs.lean:100` | The reading: the sign times the scaled difference between the average change of the losses of the second fold over `G` and over the other points of that fold, after the points `H` of the first fold have been removed. |
| `EchoFit.unif` | `EchoFit/Defs.lean:131` | Uniform law on `[0, 1]`. |
| `EchoFit.coin` | `EchoFit/Defs.lean:136` | A fair coin. |
| `EchoFit.Dice` | `EchoFit/Defs.lean:141` | All random numbers of the algorithm: uniform numbers for the points of the second fold, one sign, uniform numbers for the points of the first fold. |
| `EchoFit.diceLaw` | `EchoFit/Defs.lean:145` | They are independent. |
| `EchoFit.sgn` | `EchoFit/Defs.lean:151` | The sign of the coin. |
| `EchoFit.pick` | `EchoFit/Defs.lean:154` | The points whose uniform number is at most their probability. |
| `EchoFit.cross` | `EchoFit/Defs.lean:160` | Held-out losses of fold `k` after the points `B` of fold `q` have been removed. |
| `EchoFit.tau` | `EchoFit/Defs.lean:164` | The smoothing scale `lam √(h D̂ / b)`. |
| `EchoFit.Chat` | `EchoFit/Defs.lean:167` | The estimate `Ĉ` of the missing term from two extra fits, for the pair of folds `(k, q)`. |
| `EchoFit.EqualPairs` | `EchoFit/Defs.lean:195` | Every pair of folds contributes the same amount to the variance: the covariance of the centred loss sums of two different folds does not depend on the pair. |
| `EchoFit.foldPairs` | `EchoFit/Final.lean:52` | The pairs of different folds, each counted once. |
| `EchoFit.defaultTuning` | `EchoFit/Final.lean:145` | The default tuning constants. |
| `EchoFit.FewFits` | `EchoFit/DUse.lean:21` | What a few extra fits deliver for the learner `A`, group size `h` and tables bounded by `ℓ`. |
| `EchoFit.ranged` | `EchoFit/Rounds.lean:16` | The sum `D + C`, restricted to the range from `0` to `κ D`. |
| `EchoFit.capped` | `EchoFit/Rounds.lean:19` | The variance estimate with a floor at zero and a cap `κ D` for the missing term. |
| `EchoFit.Exact` | `EchoFit/Rounds.lean:74` | The variance estimate `w` is within `C ρ` of the true variance in mean, and the interval built from it has the nominal coverage up to `C √ρ + C η`. |
| `EchoFit.Safe` | `EchoFit/Rounds.lean:83` | The interval with variance estimate `w` has at least the nominal coverage, up to the same error. |
| `EchoFit.Reads` | `EchoFit/Rounds.lean:88` | What an estimate `Ĉ` of the missing term gives. |
| `EchoFit.ChatAvg` | `EchoFit/Rounds.lean:228` | The average of the numbers `Ĉ` over rounds. |
| `EchoFit.diceLawRounds` | `EchoFit/Rounds.lean:233` | The random numbers of different rounds are independent. |

## Order of limits

31 definitions, 160 lines.

### The numbers in the price

| definition | where | what it is |
|---|---|---|
| `PriceOfTable.wt` | `PriceLean/Mu.lean:7` | The weights `w_k` of the overlap bound. |
| `PriceOfTable.mu` | `PriceLean/Mu.lean:11` | The sharp constant `μ_{K,b} = max_{1≤k≤L} w_k` (maximum of finitely many numbers, see `mu_isGreatest`). |
| `PriceOfTable.muLim` | `PriceLean/MuLimit.lean:7` | The limit `μ_K = (K-1)((K-2)/(K-1))^{K-2}` of the sharp constant as `b → ∞`. |
| `PolyPrice.cKT` | `PolyPrice/Combine.lean:11` | The surcharge constant: `c = 1` for one training step, and `c = μ_K = (K-1)((K-2)/(K-1))^{K-2}` for two or more steps. |

### Admissible numbers of sources

| definition | where | what it is |
|---|---|---|
| `PolyPrice.ReadOK` | `PolyPrice/Duo.lean:93` | The two settings of the readout: `b^ρ ≤ h ≤ b^{1-ρ}` sources per fold, and a compensation factor of the curvature with `\|w-1\| ≤ 2h/b` (both `w = 1` and `w = 1/(1-h/b)`, `h ≤ b/2`, qualify). |
| `PolyPrice.SrcOK` | `PolyPrice/TwoFold.lean:102` | Range of the number of sources per fold: `b^ρ ≤ h ≤ b^{1-ρ}`. |

### The price: supremum over constants, infimum over methods, limit in the sample size, supremum over the class

| definition | where | what it is |
|---|---|---|
| `PolyPrice.Cls` | `PolyPrice/Price.lean:18` | The class `ℳ_b`: instances with constants `κ`, `b` samples per fold, property `𝒞` and true variance at least `σ²`. |
| `PolyPrice.Method` | `PolyPrice/Price.lean:23` | A sequence of methods that read loss tables: for every sample size `b` a seed space, a seed law and a measurable confidence set `C b`. |
| `PolyPrice.Method.LastOnly` | `PolyPrice/Price.lean:39` | Methods that read only the last loss table (and the seed). |
| `PolyPrice.Method.Valid` | `PolyPrice/Price.lean:48` | Uniform asymptotic validity on the class, `liminf_b inf_{ℳ_b} P(R̄ covered) ≥ 1-α`, written as: for every `η` the coverage is at least `1-α-η` everywhere once `b` is large. |
| `PolyPrice.Method.worst` | `PolyPrice/Price.lean:54` | At sample size `b`, the supremum over the class of expected length divided by the unit width `unit`. |
| `PolyPrice.usualW` | `PolyPrice/Price.lean:61` | Textbook width `2z_{α/2}√(D/n)`. |
| `PolyPrice.trueW` | `PolyPrice/Price.lean:64` | True width `2z_{α/2}√(s²/n)`. |
| `PolyPrice.priceLo` | `PolyPrice/Price.lean:72` | The price, smaller definition: among valid methods that read all loss tables along the training path and report any measurable set, the infimum of the lower limit of the worst ratio. |
| `PolyPrice.price` | `PolyPrice/Price.lean:77` | The minimax table-only price: among valid methods that read only the last loss table and report any measurable set, the infimum of the upper limit of the worst ratio. |
| `PolyPrice.Tab` | `PolyPrice/Price.lean:246` | Tables of constants with `K` folds and `T` steps. |

### Statements about one pair of problems at a fixed sample size

| definition | where | what it is |
|---|---|---|
| `PriceOfTable.TVLe` | `PriceLean/TV.lean:8` | The total variation distance between `P` and `Q` is at most `ε`: the probabilities of every measurable event differ by at most `ε`. |
| `PolyPrice.PathPays` | `PolyPrice/Path.lean:63` | The price on one pair of populations: every measurable confidence set that reads all `T+1` loss tables along the training path and an independent seed, and covers `R̄` with probability at least `1-α-δ` on the hard population, has expected length at least `q` times the textbook width on the easy population. |
| `PolyPrice.PathAlike` | `PolyPrice/Path.lean:71` | The loss tables along the whole training path cannot be told apart: every measurable event about the `T+1` tables and an independent seed has probabilities on the two populations that differ by at most `ε`. |
| `PolyPrice.Duo.Near` | `PolyPrice/Path.lean:108` | The numbers of the two populations: the within-fold variances are one and the same number, close to 1; the true variance is close to `1+c` on the hard side and to 1 on the easy side; the three lower bounds serve the coverage theorem. |
| `PolyPrice.BatchDuo.Near` | `PolyPrice/AsymDuo.lean:79` | The numbers of the two populations: the within-fold variances are one and the same number, close to 1; the true variance is close to `1+c` on the hard side and to 1 on the easy side; the three lower bounds serve the coverage theorem. |
| `PolyPrice.BatchDuo.PathPays` | `PolyPrice/AsymDuo.lean:93` | The same statement for pairs trained in an order that is fixed by index. |
| `PolyPrice.PathPaysTrue` | `PolyPrice/Widen.lean:13` | The statement of `PathPays` with the true width `2z_{α/2}√(s²/n)` of the easy side as unit. |
| `PubRecord.PubPays` | `PubRecord/Pub.lean:122` | The price of reading only the public record: every measurable confidence set `C`, possibly with an independent seed, that reads the public record (the loss columns of both learners at every step and both exact standard errors) and covers `R̄¹ - R̄²` with probability at least `1-α-δ` on the hard population has expected length at least `q` times the textbook width `2z_{α/2}√(D_diff/n)` of the difference on the easy one. |
| `PubRecord.Pair.Own` | `PubRecord/BiNear.lean:10` | The numbers of the pair, up to `ε`: four equal true variances and four within-fold variances close to 1, a correlation of the losses close to `ϖ`, and for the difference a ratio `C/D` close to `c` on the hard and to 0 on the easy side. |
| `PubRecord.OwnNear` | `PubRecord/Curve.lean:12` | Both textbook error bars are right, equally long, and the losses have correlation `ϖ`, with tolerance `t` and the common variance `d` as unit: the true variances `s₁² s₂²` and the within-fold variances `D₁ D₂` lie in `(1 ± t)d`, and the within-fold variance of the difference lies in `(2(1-ϖ) ± t)d` (`D_diff = D₁ + D₂ - 2𝖣₁₂`, so this says that the correlation is close to `ϖ`). |
| `PubRecord.CurveOK` | `PubRecord/Curve.lean:24` | At sample size `b` the factor `ρ` is enough: some measurable confidence set that reads the public record (an independent seed is allowed) covers `R̄¹ - R̄²` with probability at least `1-α` and has expected length at most `ρ` times the textbook width of the difference, for any two symmetric runs of the class whose own error bars are right, equally long and have correlation `ϖ` (tolerance `t`), and whose difference has true variance at least `σ²`. |
| `Ladder.RungsOnClass` | `Ladder/FourRungs.lean:138` | What each of the four readings guarantees, uniformly on the class of a table of constants `κ`. |
| `Ladder.RungsOnPair` | `Ladder/FourRungs.lean:207` | What is stated for the four readings on one pair of populations, hard and easy, at every sample size. |
| `Ladder.Calm.Numbers` | `Ladder/RungsApart.lean:22` | The numbers of a pair of populations: within-fold variances near `1` on both sides; true variance near `1 + c` on the hard side and near `1` on the other. |
| `PolyPrice.DeployPays` | `PolyPrice/DeployedPrice.lean:42` | The price for the deployed target: every measurable confidence set (not only intervals), read from all the loss tables of the path and an independent seed, that covers `R(f_n)` on the hard population with probability at least `1-α-δ` has on the easy population an average length of at least `q` times the usual width `2 z √(D/n)`. |
