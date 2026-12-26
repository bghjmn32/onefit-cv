import CVNet.TransformerNoise
import CVNet.SeedOptimizer
import CVNet.GradientClipping
/-! # Fine-tuning as it is run: AdamW, clipping, random initial parameters, random batches, random noise in the training passes

* `noisy_training_random_seed`: any model with noise in the training loss, any smooth optimizer, initial parameters and batches drawn at random;
* `transformer_random_seed_noisy_training`: the Transformer classifier, any smooth optimizer;
* `transformer_fine_tuning_recipe`: AdamW with any bounded schedule of learning rate and decay, clipping of the global gradient norm, random noise in the training passes, random initial parameters, random batches. -/

open MeasureTheory Finset Function

namespace CVNet
universe v

section general
variable {Z ι Λ : Type} [MeasurableSpace Z] [Fintype ι] {K T : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} {Ω : Type v} [MeasurableSpace Ω]

theorem SeedInit.withClock {C₀ : ℝ} {init : Ω → Fin K → EuclideanSpace ℝ ι} (hi : SeedInit C₀ init) (T : ℕ) :
    SeedInit (‖(joinGroups : EuclideanSpace ℝ ι × Clock K T →L[ℝ] EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)))‖ * max C₀ 1) fun w k => joinGroups (init w k, tick K T k 0) where
  meas k := (joinGroups : EuclideanSpace ℝ ι × Clock K T →L[ℝ] EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))).continuous.measurable.comp ((hi.meas k).prodMk measurable_const)
  bound w k := norm_joinGroups_tick_le (hi.bound w k) k 0

/-- Training with noise in the loss is jointly measurable in the seed and the data. -/
theorem NoisyModel.seedMeas (M : NoisyModel Z ι Λ K T) (l : Λ) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (h : H) {b : ℕ} (hL : ((K : ℝ) - 1) * b ≠ 0)
    {init : Ω → Fin K → EuclideanSpace ℝ ι} {B : Ω → Fin K → ℕ → Finset (Pt K b)} {C₀ ρ : ℝ} (hi : SeedInit C₀ init) (hB : SeedBatches K b T ρ B) :
    SeedMeas (fun w => M.cv l hO h (init w) (B w)) fun w => (M.setup l (O h) (init w) (B w)).table T := by
  have h1 := M.ext.seedMeas l (hO.withClock K) (h, ()) hL (hi.withClock T) hB
  have e1 : (fun w => M.cv l hO h (init w) (B w)) = fun w => ((M.setup l (O h) (init w) (B w)).ext T).cv T (M.ext_regular l hO h (init w) (B w)) :=
    funext fun w => M.cv_eq_ext l hO h (init w) (B w)
  have e2 : (fun w => (M.setup l (O h) (init w) (B w)).table T) = fun w => ((M.setup l (O h) (init w) (B w)).ext T).table T :=
    funext fun w => (NoisySetup.ext_table (M.smooth l hO h (init w) (B w))).symm
  rw [e1, e2]
  exact h1

/-- **Error bars for training with dropout or random augmentation, with initial parameters and batches drawn at random, any smooth optimizer.** The setting is that of `noisy_training_bars`; the seed has any law `ν` and is
independent of the samples and their noise. For all large `b` the conclusions `SeedBars` hold with the good seeds `{w | σ² ≤ s²(w)}`. -/
theorem noisy_training_random_seed (M : NoisyModel Z ι Λ K T) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (hK : 2 ≤ K) (ρ C₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H)
      (init : Ω → Fin K → EuclideanSpace ℝ ι) (B : Ω → Fin K → ℕ → Finset (Pt K b)), SeedInit C₀ init → SeedBatches K b T ρ B →
        SeedBars ν (fun w => M.cv l hO h (init w) (B w)) P (fun w => (M.setup l (O h) (init w) (B w)).table T) {w | σ ^ 2 ≤ (M.cv l hO h (init w) (B w)).s2 P} τ z α η := by
  obtain ⟨n₀, hn⟩ := smooth_optimizer_random_seed.{v} M.ext (hO.withClock K) hK ρ
    (‖(joinGroups : EuclideanSpace ℝ ι × Clock K T →L[ℝ] EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)))‖ * max C₀ 1) hσ hz hτ hη
  refine ⟨n₀, fun b hb {Ω} _ ν _ P _ l h init B hi hB => ?_⟩
  have key := hn b hb ν P l (h, ()) (fun w k => joinGroups (init w k, tick K T k 0)) B (hi.withClock T) hB
  have e1 : (fun w => M.cv l hO h (init w) (B w)) = fun w => ((M.setup l (O h) (init w) (B w)).ext T).cv T (M.ext_regular l hO h (init w) (B w)) :=
    funext fun w => M.cv_eq_ext l hO h (init w) (B w)
  have e2 : (fun w => (M.setup l (O h) (init w) (B w)).table T) = fun w => ((M.setup l (O h) (init w) (B w)).ext T).table T :=
    funext fun w => (NoisySetup.ext_table (M.smooth l hO h (init w) (B w))).symm
  have e3 : {w | σ ^ 2 ≤ (M.cv l hO h (init w) (B w)).s2 P} = {w | σ ^ 2 ≤ (((M.setup l (O h) (init w) (B w)).ext T).cv T (M.ext_regular l hO h (init w) (B w))).s2 P} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, M.cv_eq_ext l hO h (init w) (B w)]
  rw [e1, e2, e3]
  exact key

end general

/-- **Error bars for fine-tuning a Transformer with random noise in the training passes, initial parameters and batches drawn at random, any smooth optimizer.** The setting is that of `transformer_vocab_noisy_training`. The seed
`w` has any law `ν` and is independent of the samples and their noise. For all large `b`: the window of source counts contains an integer; for every seed the training is the optimizer applied to the batch-average cross-entropy with
noise (`TfNoisySteps`); and the conclusions `SeedBars` hold with the good seeds `{w | expected cross-validated score with seed w ≤ chance level - κ₀}`. -/
theorem transformer_random_seed_noisy_training (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K T : ℕ) (hK : 2 ≤ K)
    {N : Type} [MeasurableSpace N] [Finite N] [MeasurableSingletonClass N] (noise : N → TfNoise c f)
    {O : H → Optimizer (EuclideanSpace ℝ f.Ix) V} (hO : SmoothFamily T O) (ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure ((TfSide c × (Fin K → Fin T → N)) × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (h : H) (init : Ω → Fin K → EuclideanSpace ℝ f.Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
          SeedInit C₀ init → SeedBatches K b T ρ B →
            let M := tfNoisyModel c f hR ce K T noise
            let cv := fun w => M.cv w₀ hO h (init w) (B w)
            (∀ w, TfNoisySteps c f hR ce (T := T) noise w₀ (O h) (init w) (B w)) ∧
            SeedBars ν cv P (fun w => (M.setup w₀ (O h) (init w) (B w)).table T) {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_noisy_training c f hR ce K T hK noise hO ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨max n₀ 1, fun b hb => ?_⟩
  obtain ⟨h0, hall⟩ := hn b ((le_max_left _ _).trans hb)
  refine ⟨h0, fun {Ω} _ ν _ P hPr hP w₀ h init B hi hB => ?_⟩
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    nlinarith
  have hw := fun w => hall P hP w₀ h (init w) (B w) (hi.bound w) (hB.batches w)
  have hm := (tfNoisyModel c f hR ce K T noise).seedMeas w₀ hO h hL hi hB
  refine ⟨fun w => (hw w).1, SeedBars.of_seeds hm (by omega) hb1 ν P (hm.measurableSet_score P _) hτ hz hη.le (fun w hG => ?_) (fun w _ => ?_) (fun w _ h' _ _ a _ => ⟨?_, fun ξ => ?_⟩)
    fun w hG => (hw w).2 hG⟩
  · exact lt_of_lt_of_le (by positivity) (tf_noisy_s2_ge c f hR ce noise w₀ hO h (init w) (B w) P (by omega) (by omega) hγ.le hP hκ.le hG)
  · exact Integrable.of_finite
  · exact Integrable.of_finite
  · exact Integrable.of_finite

/-- **Error bars for fine-tuning a Transformer as it is run.** Fixed: architecture `c`, fine-tuning plan `f` (LoRA on any set of weight matrices, training of any set of weights, or both), number of folds `K ≥ 2`, number of steps
`T`, damping `ε > 0` (added as `ε²` under the square root), lower bound `c₀ > 0` on the clipping level, a finite set of noise values with the factors `noise` they put on the network (dropout, LoRA dropout, changes of the input tokens), bounds `R, A, C₀`, batch
fraction `1/ρ`, label noise `γ > 0`, margin `κ₀ > 0`, `0 < τ < 1/2`. For all large `b`, uniformly in everything that follows:

* the data have any law `P` of (input, label) with label noise at least `γ`; every sample carries noise of any law `μ`, independent of the sample, one draw for every fold and step;
* the seed `w` has any law `ν` and is independent of the data and the noise; the initial trainable parameters are a measurable function of the seed bounded by `C₀`; the batches are random subsets of the training set of the fold with
  at least the fraction `1/ρ` of it;
* every step is AdamW, with hyperparameters `0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A`, decay mask in `[-1, 1]`, applied to the gradient of the batch-average cross-entropy with noise, clipped at the level `lvl ≥ c₀`
  (`TfNoisySteps`);

the conclusions `SeedBars` hold with the good seeds `{w | expected cross-validated score with seed w, computed without noise, ≤ chance level - κ₀}`: over seed, data and noise, the interval from deletion retraining and the two
intervals read from one training run cover with probability within `η + P(w is not good)` of `1 - α`, and over the good seeds the mean of `|width / ideal width - 1|` is at most `η`. -/
theorem transformer_fine_tuning_recipe (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K)
    {N : Type} [MeasurableSpace N] [Finite N] [MeasurableSingletonClass N] (noise : N → TfNoise c f)
    {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P] (μ : Measure (Fin K → Fin T → N))
        [IsProbabilityMeasure μ], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A) (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Ω → Fin K → EuclideanSpace ℝ f.Ix)
          (B : Ω → Fin K → ℕ → Finset (Pt K b)), SeedInit C₀ init → SeedBatches K b T ρ B →
            let M := tfNoisyModel c f hR ce K T noise
            let O := (adamW ε q).clip lvl
            let cv := fun w => M.cv w₀ ((adamW_smooth (ι := f.Ix) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)
            (∀ w, TfNoisySteps c f hR ce (T := T) noise w₀ O (init w) (B w)) ∧
            SeedBars ν cv (withNoise P μ) (fun w => (M.setup w₀ O (init w) (B w)).table T)
              {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b (withNoise P μ) ≤ chance c.C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_noisy_training.{v} c f hR ce K T hK noise ((adamW_smooth (ι := f.Ix) hε T A).clip hc₀) ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  exact ⟨h0, fun {Ω} mΩ ν hν P hPr μ hμ hP w₀ q hq lvl hl init B hi hB => @h Ω mΩ ν hν (withNoise P μ) inferInstance (hP.with_noise μ) w₀ (⟨q, hq⟩, ⟨lvl, hl⟩) init B hi hB⟩

end CVNet
