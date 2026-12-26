import CVNet.OptimizerBars
import CVNet.Transformer.Vocabulary
import CVNet.SourceWindow
/-! # Fine-tuning a Transformer with any smooth optimizer

Inputs are token sequences over a finite vocabulary with an attention mask and a read position; the sample is (input, class label). The network `tfOut c` and the fine-tuning plan `f` are those of
the theorem for gradient descent: LoRA on any set of weight matrices, training of any set of weights, or both. The vector of trainable parameters is `θ ∈ ℝ^{f.Ix}`; the weights used by the
network are `f.wt w₀ θ`, with a frozen base `w₀`.

* `tfModel`: training loss cross-entropy; evaluation score cross-entropy or Brier score of the predicted probabilities;
* `tf_s2_ge`: the lower bound on the true variance from label noise and a score better than chance; the training procedure plays no role in it;
* `transformer_vocab_smooth_optimizer`: the interval theorem for every smooth family of optimizers. -/

open MeasureTheory Finset Function

namespace CVNet

section defs
variable (c : TfCfg) (f : FtPlan (TfIx c))

/-- Score of class `a` on the input `s`: the network with the weights `f.wt w₀ θ`. -/
noncomputable def tfScores (w₀ : EuclideanSpace ℝ (TfIx c)) (θ : EuclideanSpace ℝ f.Ix) (s : TfSide c) (a : Fin c.C) : ℝ :=
  tfOut c s (f.wt (fun ix => w₀ ix) fun j => θ j) (fun _ _ => 0) a

/-- The same network as in the theorems on gradient descent. -/
theorem tfScores_eq_tfLogit (w₀ : EuclideanSpace ℝ (TfIx c)) (θ : TfTrain c f) (s : TfSide c) (a : Fin c.C) : tfScores c f w₀ θ.snd s a = tfLogit c f w₀ θ s a := rfl

theorem tok_temperate_tfScores (s : TfSide c) (a : Fin c.C) :
    (fun q : EuclideanSpace ℝ (TfIx c) × EuclideanSpace ℝ f.Ix => tfScores c f q.1 q.2 s a).HasTemperateGrowth := by
  have h1 : ∀ ix : TfIx c, (fun q : EuclideanSpace ℝ (TfIx c) × EuclideanSpace ℝ f.Ix => q.1 ix).HasTemperateGrowth := fun ix =>
    ((EuclideanSpace.proj ix : EuclideanSpace ℝ (TfIx c) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (TfIx c)) (EuclideanSpace ℝ f.Ix))).hasTemperateGrowth
  have h2 : ∀ j : f.Ix, (fun q : EuclideanSpace ℝ (TfIx c) × EuclideanSpace ℝ f.Ix => q.2 j).HasTemperateGrowth := fun j =>
    ((EuclideanSpace.proj j : EuclideanSpace ℝ f.Ix →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (TfIx c)) (EuclideanSpace ℝ f.Ix))).hasTemperateGrowth
  exact tok_temperate_tfOut (fun ix => tok_temperate_wt f h1 h2 ix) s (x := fun _ _ _ => 0) (fun _ _ => HasTemperateGrowth.const _) a

/-- The Transformer classifier: training loss cross-entropy; evaluation score cross-entropy (`ce = true`) or Brier score; the frozen weights lie in the ball of radius `R`. -/
noncomputable def tfModel {R : ℝ} (hR : 0 ≤ R) (ce : Bool) :
    ParamModel (TfSide c × Fin c.C) (EuclideanSpace ℝ f.Ix) (Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) :=
  ParamModel.ofCountable (fun w₀ z θ => ceLoss z.2 (tfScores c f w₀ θ z.1)) (fun w₀ z θ => if ce then ceLoss z.2 (tfScores c f w₀ θ z.1) else brierC z.2 (tfScores c f w₀ θ z.1))
    (utemp_ce (out := fun s a q => tfScores c f q.1 q.2 s a) (tok_temperate_tfScores c f) hR)
    (by
      cases ce
      · exact utemp_brierC (out := fun s a q => tfScores c f q.1 q.2 s a) (tok_temperate_tfScores c f) hR
      · exact utemp_ce (out := fun s a q => tfScores c f q.1 q.2 s a) (tok_temperate_tfScores c f) hR)

variable {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `K`-fold fine-tuning of the Transformer: base `w₀`, optimizer `O`, initial trainable parameters `init k`, batches `B k t`. -/
noncomputable abbrev tfSetup (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (O : Optimizer (EuclideanSpace ℝ f.Ix) V) (init : Fin K → EuclideanSpace ℝ f.Ix)
    (B : Fin K → ℕ → Finset (Pt K b)) : TrainSetup (TfSide c × Fin c.C) (EuclideanSpace ℝ f.Ix) V K b := (tfModel c f hR ce).setup w₀ O init B

/-- The score, at a new point `(s, y)`, of the model trained for `T` steps. -/
theorem tfSetup_phi (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (O : Optimizer (EuclideanSpace ℝ f.Ix) V) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b))
    (T : ℕ) (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) (s : TfSide c) (y : Fin c.C) :
    (tfSetup c f hR ce w₀ O init B).phi T x k D (s, y) =
      if ce then ceLoss y (tfScores c f w₀ ((tfSetup c f hR ce w₀ O init B).theta x k D T) s) else brierC y (tfScores c f w₀ ((tfSetup c f hR ce w₀ O init B).theta x k D T) s) := rfl

/-- **The training procedure.** For all samples `x` and folds `k`, with `s_t` the state of the optimizer and `θ_t` the trainable parameters after `t` steps: `s_0 = start (init k)` and
`s_{t+1} = step t s_t ĝ_t`, where `ĝ_t` is the gradient at `θ_t`, with respect to the trainable parameters, of the average cross-entropy over the batch `B k t`. -/
def TfOptimizerSteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (O : Optimizer (EuclideanSpace ℝ f.Ix) V) (init : Fin K → EuclideanSpace ℝ f.Ix)
    (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ) : Prop :=
  ∀ (x : Pt K b → TfSide c × Fin c.C) (k : Fin K), (tfSetup c f hR ce w₀ O init B).state x k ∅ 0 = O.start (init k) ∧
    ∀ t < T, (tfSetup c f hR ce w₀ O init B).state x k ∅ (t + 1) = O.step t ((tfSetup c f hR ce w₀ O init B).state x k ∅ t)
      (gradient (fun θ => ((B k t).card : ℝ)⁻¹ * ∑ p ∈ B k t, ceLoss (x p).2 (tfScores c f w₀ θ (x p).1)) ((tfSetup c f hR ce w₀ O init B).theta x k ∅ t))

theorem tfOptimizerSteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (O : Optimizer (EuclideanSpace ℝ f.Ix) V) (init : Fin K → EuclideanSpace ℝ f.Ix)
    (B : Fin K → ℕ → Finset (Pt K b)) {T : ℕ} (hB : ∀ k, ∀ t < T, B k t ⊆ GDSpec.trainPts k ∅) : TfOptimizerSteps c f hR ce w₀ O init B T := fun x k =>
  ⟨rfl, fun t ht => by
    rw [TrainSetup.state_succ, (tfSetup c f hR ce w₀ O init B).batchGrad_eq_gradient (fun z => ((tfModel c f hR ce).loss_temp.1 (w₀, z)).differentiable (by simp)) x k t (hB k t ht)]
    rfl⟩

/-- **Lower bound on the true variance**, for every sample size: with label noise at least `γ` and an expected cross-validated score below the chance level by at least `κ₀`, `s² ≥ γ κ₀²`. The
optimizer plays no role. -/
theorem tf_s2_ge (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (O : Optimizer (EuclideanSpace ℝ f.Ix) V) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)) {T : ℕ}
    (hU : (tfSetup c f hR ce w₀ O init B).Regular T) (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) (hn : NoisyClass γ P)
    {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (hbeat : ∫ x, ((tfSetup c f hR ce w₀ O init B).cv T hU).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀) :
    γ * κ₀ ^ 2 ≤ ((tfSetup c f hR ce w₀ O init B).cv T hU).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hn
  have hC : 0 < c.C := Fin.pos_iff_nonempty.mpr (tok_nonempty_class (P := P))
  obtain ⟨M, hM⟩ := tok_bounded_of_finite ((tfSetup c f hR ce w₀ O init B).cv T hU)
  refine ((tfSetup c f hR ce w₀ O init B).cv T hU).s2_ge_of_beats_chance_class hM hK hb hπ hγ hγπ (fun x k ξ => ?_) hκ hbeat
  have h1 : ∀ a, ((tfSetup c f hR ce w₀ O init B).cv T hU).φ x k ∅ (ξ, a)
      = if ce then ceLoss a (tfScores c f w₀ ((tfSetup c f hR ce w₀ O init B).theta x k ∅ T) ξ)
        else brierC a (tfScores c f w₀ ((tfSetup c f hR ce w₀ O init B).theta x k ∅ T) ξ) := fun a => rfl
  simp only [h1]
  cases ce
  · exact brierC_chance hC _
  · exact ceLoss_chance hC _

end defs

/-- **Error bars for fine-tuning a Transformer with any smooth optimizer.** Fixed: architecture `c`, fine-tuning plan `f`, number of folds `K ≥ 2`, number of steps `T`, a smooth family of optimizers
`O h` (`SmoothFamily`), bounds `R, C₀`, batch fraction `1/ρ`, label noise `γ > 0`, margin `κ₀ > 0`, and `0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* for every distribution `P` of (input, label) with label noise at least `γ` given the input, every frozen weight vector `‖w₀‖ ≤ R`, every optimizer of the family, all initial trainable
  parameters `‖init k‖ ≤ C₀` and all schedules of nonempty batches of training points that hold at least the fraction `1/ρ` of the training set: the training procedure is the optimizer applied to the
  batch-average cross-entropy (`TfOptimizerSteps`);
* if moreover the expected cross-validated score is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`. -/
theorem transformer_vocab_smooth_optimizer (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K T : ℕ) (hK : 2 ≤ K)
    {O : H → Optimizer (EuclideanSpace ℝ f.Ix) V} (hO : SmoothFamily T O) (ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (h : H) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)),
          (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            TfOptimizerSteps c f hR ce w₀ (O h) init B T ∧
            (∫ x, ((tfSetup c f hR ce w₀ (O h) init B).cv T ((tfModel c f hR ce).regular w₀ hO h init B)).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ →
              BarsOK ((tfSetup c f hR ce w₀ (O h) init B).cv T ((tfModel c f hR ce).regular w₀ hO h init B)) P ((tfSetup c f hR ce w₀ (O h) init B).table T) τ z α η) := by
  have hσ : 0 < √(γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(γ * κ₀ ^ 2) ^ 2 = γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨n₁, h₁⟩ := source_window_nonempty hτ hτ2
  obtain ⟨n₂, h₂⟩ := smooth_optimizer_bars (tfModel c f hR ce) hO hK ρ C₀ hσ hz hτ hη
  refine ⟨max 1 (max n₁ n₂), fun b hb => ⟨h₁ b (((le_max_left _ _).trans (le_max_right _ _)).trans hb), fun P _ hP w₀ h init B hi hB =>
    ⟨tfOptimizerSteps c f hR ce w₀ (O h) init B hB.subset, fun hbeat => ?_⟩⟩⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  refine h₂ b (((le_max_right _ _).trans (le_max_right _ _)).trans hb) P w₀ h init B hi hB ?_
  rw [hσ2]
  exact tf_s2_ge c f hR ce w₀ (O h) init B _ P (by omega) (by omega) hγ.le hP hκ.le hbeat

end CVNet
