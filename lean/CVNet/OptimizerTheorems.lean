import CVNet.HistoryOptimizer
import CVNet.AdamVariants
import CVNet.Muon
import CVNet.AdamWRecipe
import CVNet.SeedAdamW
import CVNet.BertMiniAdamWData
import CVNet.ReleasedModelRecipes
import CVNet.FineTuningRecipeExample
import CVNet.MeasurableBars
import CVNet.PooledDampingExample
/-! # Error bars for cross-validation of models trained with AdamW and other smooth optimizers: list of the theorems

**General theorem.** `smooth_optimizer_bars`, `smooth_optimizer_error` (`OptimizerBars`): any model whose loss and score are smooth in finitely many parameters with derivatives of polynomial growth, any smooth family of
optimizers. `history_run`, `history_tangent`, `history_bars` (`HistoryOptimizer`): the same for an update rule `θ_{t+1} = Φ_t(θ_0, …, θ_t; ĝ_0, …, ĝ_t)`, with trajectory and tangents written out.
`smooth_optimizer_measurable`, `noisy_training_measurable` (`MeasurableBars`): all events in the conclusions are measurable and all integrands are integrable.

**Optimizers.** `adamW_smooth` (`AdamW`), `ParamModel.adamW_run`, `ParamModel.adamW_tangent`, `ParamModel.adamW_table`, `adamw_bars`, `adamw_error` (`AdamWBars`); `adamFamily_smooth`, `adam_family_bars` (`AdamVariants`: Adam with
L2 penalty, RMSProp, no bias correction); `momentumSGD_smooth`, `SmoothFamily.clip` (`GradientClipping`); `SmoothFamily.groups` (`ParameterGroups`); `muon_smooth`, `muon_bars` (`Muon`); `damping_ratio`, `warmupLinear_mem`
(`AdamWRecipe`); `pooledAdamW_smooth`, `tensorAdamW_step`, `tensorAdamW_smooth`, `pooled_adamw_bars` (`PooledDamping`: AdamW with the damping `a² · mean v̂ + ε²` under the root, the mean over a tensor).

**Transformers.** `transformer_vocab_smooth_optimizer` (`TransformerOptimizer`), `transformer_vocab_adamw` (`TransformerAdamW`), `transformer_vocab_clipped_adamw` (`AdamWRecipe`), `bert_mini_adamw` (`BertMiniAdamW`),
`qwen3_lora_adamw` (`Qwen3AdamW`).

**Random initial parameters, random batches, dropout.** `smooth_optimizer_random_seed` (`SeedOptimizer`), `transformer_random_seed_adamw`, `bert_mini_random_seed_adamw`, `qwen3_lora_random_seed_adamw` (`SeedAdamW`),
`noisy_training_bars` (`NoisyTrainingBars`), `transformer_vocab_noisy_adamw` (`TransformerNoise`), `transformer_fine_tuning_recipe` (`FineTuningRecipe`), `bert_mini_fine_tuning_recipe`, `qwen3_lora_fine_tuning_recipe`
(`ReleasedModelRecipes`), `transformer_tensor_adamw_recipe`, `bert_mini_tensor_adamw_recipe`, `qwen3_lora_tensor_adamw_recipe` (`PooledDamping`).

**The hypotheses are satisfiable.** `bert_mini_adamw_nonvacuous`, `bert_mini_adamw_instance` (`BertMiniAdamWExample`), `bert_mini_example_learns` (`BertMiniAdamWData`), `qwen3_lora_adamw_nonvacuous` (`Qwen3AdamW`),
`bert_mini_recipe_example`, `bert_mini_recipe_uniform_batches`, `bert_mini_dropout_example` (`FineTuningRecipeExample`), `bert_mini_tensor_adamw_example` (`PooledDampingExample`).

In all theorems the damping `ε > 0` stands under the square root, `√(v̂ + ε²)`; `ε`, the number of steps `T`, the number of folds `K` and the number of parameters are fixed while the number of samples grows; every batch holds
at least a fixed fraction `1/ρ` of the training set; the hyperparameters do not depend on the data. -/
