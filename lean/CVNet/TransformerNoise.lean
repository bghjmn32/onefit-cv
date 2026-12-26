import CVNet.NoisyTrainingBars
import CVNet.TransformerAdamW
import CVNet.TransformerDropout
/-! # Fine-tuning a Transformer with dropout and other random noise in the training passes

The noise of one training pass is an element `m` of a finite set `N`; `noise m : TfNoise c f` are the factors it puts on the states, on the attention probabilities, on the state that enters the classifier and on the
input of the LoRA path, and its change of the input tokens. Every sample carries one draw for every fold and step. The evaluation passes have no noise.

* `tfNoisyModel`: the model; `TfNoisySteps`: what the training is;
* `NoisyClass.with_noise`: noise that is independent of (input, label) keeps the label noise;
* `transformer_vocab_noisy_training`: the interval theorem for every smooth optimizer; `transformer_vocab_noisy_adamw`: for AdamW. -/

open MeasureTheory Finset Function

namespace CVNet

/-! ## Label noise with independent training noise -/

/-- The law of ((input, noise), label) when the noise has law `μ` and is independent of (input, label), whose law is `P`. -/
noncomputable def withNoise {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {C : ℕ} (P : Measure (X × Fin C)) (μ : Measure W) : Measure ((X × W) × Fin C) :=
  (P.prod μ).map fun q => ((q.1.1, q.2), q.1.2)

theorem measurable_withNoise {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {C : ℕ} : Measurable fun q : (X × Fin C) × W => ((q.1.1, q.2), q.1.2) :=
  ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)

instance {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {C : ℕ} (P : Measure (X × Fin C)) [IsProbabilityMeasure P] (μ : Measure W) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (withNoise P μ) := (Measure.isProbabilityMeasure_map_iff measurable_withNoise.aemeasurable).mpr inferInstance

/-- Training noise that is independent of input and label keeps the label noise: the conditional class probabilities do not change. -/
theorem NoisyClass.with_noise {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {C : ℕ} {γ : ℝ} {P : Measure (X × Fin C)} [IsProbabilityMeasure P] (h : NoisyClass γ P)
    (μ : Measure W) [IsProbabilityMeasure μ] : NoisyClass γ (withNoise P μ) := by
  obtain ⟨π, hπ, hγ⟩ := h
  refine ⟨fun x a => π x.1 a, ⟨fun a => (hπ.meas a).comp measurable_fst, fun x a => hπ.nonneg x.1 a, fun x a => hπ.le_one x.1 a, fun a h hh => ?_⟩, ?_⟩
  · have b1 : BM fun z : (X × W) × Fin C => h z.1 * (if z.2 = a then (1 : ℝ) else 0) := (hh.comp measurable_fst).mul (tok_bm_ind a)
    have b2 : BM fun z : (X × W) × Fin C => h z.1 * π z.1.1 a :=
      (hh.comp measurable_fst).mul ⟨(hπ.meas a).comp (measurable_fst.comp measurable_fst), 1, fun z => abs_le.mpr ⟨by linarith [hπ.nonneg z.1.1 a], hπ.le_one z.1.1 a⟩⟩
    unfold withNoise
    rw [integral_map measurable_withNoise.aemeasurable b1.1.aestronglyMeasurable, integral_map measurable_withNoise.aemeasurable b2.1.aestronglyMeasurable,
      integral_prod_symm _ (b1.comp measurable_withNoise).integrable, integral_prod_symm _ (b2.comp measurable_withNoise).integrable]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    exact hπ.cond a (fun x => h (x, w)) (hh.comp (measurable_id.prodMk measurable_const))
  · unfold withNoise
    have hs : MeasurableSet {z : (X × W) × Fin C | ∀ a, γ ≤ π z.1.1 a} := by
      have e : {z : (X × W) × Fin C | ∀ a, γ ≤ π z.1.1 a} = ⋂ a, {z : (X × W) × Fin C | γ ≤ π z.1.1 a} := by
        ext z
        simp
      rw [e]
      exact MeasurableSet.iInter fun a => measurableSet_le measurable_const ((hπ.meas a).comp (measurable_fst.comp measurable_fst))
    rw [ae_map_iff measurable_withNoise.aemeasurable hs]
    exact Measure.quasiMeasurePreserving_fst.ae hγ

/-! ## The model -/

section defs
variable (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) {N : Type} [MeasurableSpace N] [Finite N] [MeasurableSingletonClass N]
  (noise : N → TfNoise c f)

/-- The Transformer classifier with noise in the training passes. A sample is ((input `s`, noise `ω`), label `y`); in fold `k` at step `t` the training loss is the cross-entropy of the network with the random factors
`noise (ω k t)` (`tfNoisyScores`); the evaluation score uses the network without noise (`tfScores`). -/
noncomputable def tfNoisyModel : NoisyModel ((TfSide c × (Fin K → Fin T → N)) × Fin c.C) f.Ix (Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) K T :=
  NoisyModel.ofNoise (X := TfSide c × Fin c.C) (fun z => (z.1.1, z.2)) (fun z => z.1.2) (fun w₀ m z θ => ceLoss z.2 (tfNoisyScores c f w₀ (noise m) θ z.1))
    (fun w₀ z θ => if ce then ceLoss z.2 (tfScores c f w₀ θ z.1) else brierC z.2 (tfScores c f w₀ θ z.1))
    (fun m => utemp_ce (out := fun s a q => tfNoisyScores c f q.1 (noise m) q.2 s a) (temperate_tfNoisyScores c f (noise m)) hR)
    (tfModel c f hR ce).score_temp

variable {K T} {b : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The training procedure.** For all samples `x` and folds `k`, with `s_t` the state of the optimizer and `θ_t` the trainable parameters after `t` steps: `s_0 = start (init k)` and `s_{t+1} = step t s_t ĝ_t`, where `ĝ_t`
is the gradient at `θ_t` of the average over the batch `B k t` of the cross-entropy, computed for every sample `p` of the batch with the factors `noise (ω_p k t)`, `ω_p` the noise carried by the sample. -/
def TfNoisySteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (O : Optimizer (EuclideanSpace ℝ f.Ix) V) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)) : Prop :=
  ∀ (x : Pt K b → (TfSide c × (Fin K → Fin T → N)) × Fin c.C) (k : Fin K),
    let U := (tfNoisyModel c f hR ce K T noise).setup w₀ O init B
    U.state x k ∅ 0 = O.start (init k) ∧ ∀ (t : ℕ) (ht : t < T), U.state x k ∅ (t + 1) = O.step t (U.state x k ∅ t)
      (gradient (fun θ => ((B k t).card : ℝ)⁻¹ * ∑ p ∈ B k t, ceLoss (x p).2 (tfNoisyScores c f w₀ (noise ((x p).1.2 k ⟨t, ht⟩)) θ (x p).1.1)) (U.theta x k ∅ t))

theorem tfNoisySteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (O : Optimizer (EuclideanSpace ℝ f.Ix) V) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b))
    (hB : ∀ k, ∀ t < T, B k t ⊆ GDSpec.trainPts k ∅) : TfNoisySteps c f hR ce (T := T) noise w₀ O init B := fun x k =>
  ⟨rfl, fun t ht => by
    have h1 := ((tfNoisyModel c f hR ce K T noise).setup w₀ O init B).batchGrad_eq_gradient x k t
      (fun z => (((tfNoisyModel c f hR ce K T noise).loss_temp k t ht).1 (w₀, z)).differentiable (by simp)) (hB k t ht)
      (((tfNoisyModel c f hR ce K T noise).setup w₀ O init B).theta x k ∅ t)
    show O.step t _ (((tfNoisyModel c f hR ce K T noise).setup w₀ O init B).batchGrad x k ∅ t (((tfNoisyModel c f hR ce K T noise).setup w₀ O init B).theta x k ∅ t)) = _
    rw [h1]
    have h2 : ∀ (p : Pt K b) (θ : EuclideanSpace ℝ f.Ix), ((tfNoisyModel c f hR ce K T noise).setup w₀ O init B).loss k t (x p) θ
        = ceLoss (x p).2 (tfNoisyScores c f w₀ (noise ((x p).1.2 k ⟨t, ht⟩)) θ (x p).1.1) := fun p θ => by
      show (if h : t < T then (fun θ => ceLoss (x p).2 (tfNoisyScores c f w₀ (noise ((x p).1.2 k ⟨t, h⟩)) θ (x p).1.1)) else fun _ => 0) θ = _
      rw [dite_eq_left ht]
    simp only [h2]
    rfl⟩

/-- **Lower bound on the true variance**, for every sample size: with label noise at least `γ` given input and noise, and an expected cross-validated score, computed without noise, below the chance level by at least `κ₀`,
`s² ≥ γ κ₀²`. -/
theorem tf_noisy_s2_ge {H : Type*} (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) {O : H → Optimizer (EuclideanSpace ℝ f.Ix) V} (hO : SmoothFamily T O) (h : H) (init : Fin K → EuclideanSpace ℝ f.Ix)
    (B : Fin K → ℕ → Finset (Pt K b)) (P : Measure ((TfSide c × (Fin K → Fin T → N)) × Fin c.C)) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) (hP : NoisyClass γ P) {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    (hbeat : ∫ x, ((tfNoisyModel c f hR ce K T noise).cv w₀ hO h init B).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀) :
    γ * κ₀ ^ 2 ≤ ((tfNoisyModel c f hR ce K T noise).cv w₀ hO h init B).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hP
  have hC : 0 < c.C := Fin.pos_iff_nonempty.mpr (tok_nonempty_class (P := P))
  obtain ⟨M, hM⟩ := tok_bounded_of_finite ((tfNoisyModel c f hR ce K T noise).cv w₀ hO h init B)
  refine ((tfNoisyModel c f hR ce K T noise).cv w₀ hO h init B).s2_ge_of_beats_chance_class hM hK hb hπ hγ hγπ (fun x k ξ => ?_) hκ hbeat
  have h1 : ∀ a, ((tfNoisyModel c f hR ce K T noise).cv w₀ hO h init B).φ x k ∅ (ξ, a)
      = if ce then ceLoss a (tfScores c f w₀ (((tfNoisyModel c f hR ce K T noise).setup w₀ (O h) init B).theta x k ∅ T) ξ.1)
        else brierC a (tfScores c f w₀ (((tfNoisyModel c f hR ce K T noise).setup w₀ (O h) init B).theta x k ∅ T) ξ.1) := fun a => rfl
  simp only [h1]
  cases ce
  · exact brierC_chance hC _
  · exact ceLoss_chance hC _

end defs

/-- **Error bars for fine-tuning a Transformer with random noise in the training passes, any smooth optimizer.** Fixed: architecture `c`, fine-tuning plan `f`, number of folds `K ≥ 2`, number of steps `T`, the finite set of noise
values with their factors `noise`, a smooth family of optimizers, bounds `R, C₀`, batch fraction `1/ρ`, label noise `γ > 0`, margin `κ₀ > 0`, `0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* for every law `P` of ((input, noise), label) with label noise at least `γ` given input and noise (for noise independent of the data this is the label noise of the data, `NoisyClass.with_noise`), every frozen weight vector
  `‖w₀‖ ≤ R`, every optimizer of the family, all initial parameters `‖init k‖ ≤ C₀` and all batch schedules: the training is the optimizer applied to the batch-average cross-entropy with noise (`TfNoisySteps`);
* if the expected cross-validated score, computed without noise, is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`. -/
theorem transformer_vocab_noisy_training (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K T : ℕ) (hK : 2 ≤ K)
    {N : Type} [MeasurableSpace N] [Finite N] [MeasurableSingletonClass N] (noise : N → TfNoise c f)
    {O : H → Optimizer (EuclideanSpace ℝ f.Ix) V} (hO : SmoothFamily T O) (ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure ((TfSide c × (Fin K → Fin T → N)) × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (h : H) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)),
          (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            TfNoisySteps c f hR ce (T := T) noise w₀ (O h) init B ∧
            (∫ x, ((tfNoisyModel c f hR ce K T noise).cv w₀ hO h init B).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ →
              BarsOK ((tfNoisyModel c f hR ce K T noise).cv w₀ hO h init B) P (((tfNoisyModel c f hR ce K T noise).setup w₀ (O h) init B).table T) τ z α η) := by
  have hσ : 0 < √(γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(γ * κ₀ ^ 2) ^ 2 = γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨n₁, h₁⟩ := source_window_nonempty hτ hτ2
  obtain ⟨n₂, h₂⟩ := noisy_training_bars (tfNoisyModel c f hR ce K T noise) hO hK ρ C₀ hσ hz hτ hη
  refine ⟨max 1 (max n₁ n₂), fun b hb => ⟨h₁ b (((le_max_left _ _).trans (le_max_right _ _)).trans hb), fun P _ hP w₀ h init B hi hB =>
    ⟨tfNoisySteps c f hR ce noise w₀ (O h) init B hB.subset, fun hbeat => ?_⟩⟩⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  refine h₂ b (((le_max_right _ _).trans (le_max_right _ _)).trans hb) P w₀ h init B hi hB ?_
  rw [hσ2]
  exact tf_noisy_s2_ge c f hR ce noise w₀ hO h init B P (by omega) (by omega) hγ.le hP hκ.le hbeat

/-- **The same for AdamW**: damping `ε > 0` added as `ε²` under the square root, `0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A`; the noise has law `μ` and is independent of (input, label), whose law is `P`. -/
theorem transformer_vocab_noisy_adamw (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K)
    {N : Type} [MeasurableSpace N] [Finite N] [MeasurableSingletonClass N] (noise : N → TfNoise c f)
    {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P] (μ : Measure (Fin K → Fin T → N)) [IsProbabilityMeasure μ], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)),
          (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            let M := tfNoisyModel c f hR ce K T noise
            let cv := M.cv w₀ (adamW_smooth (ι := f.Ix) hε T A) ⟨q, hq⟩ init B
            TfNoisySteps c f hR ce (T := T) noise w₀ (adamW ε q) init B ∧
            (∫ x, cv.Rhat x ∂sampleLaw K b (withNoise P μ) ≤ chance c.C ce - κ₀ → BarsOK cv (withNoise P μ) ((M.setup w₀ (adamW ε q) init B).table T) τ z α η) := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_noisy_training c f hR ce K T hK noise (adamW_smooth (ι := f.Ix) hε T A) ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  exact ⟨h0, fun P hPr μ hμ hP w₀ q hq init B hi hB => h (withNoise P μ) (hP.with_noise μ) w₀ ⟨q, hq⟩ init B hi hB⟩

end CVNet
