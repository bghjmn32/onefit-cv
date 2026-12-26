import CVNet.Transformer.Multiclass
import CVNet.Transformer.FullBatch
import CVNet.Transformer.Classifier
/-! # Error bars for transformers: full fine-tuning and LoRA -/

open MeasureTheory Finset Function

namespace CVNet

section
variable (c : TfCfg) (f : FtPlan (TfIx c))

/-- The output for class `a` as a function of (frozen base, readings). Continuous tokens first
pass through a trainable matrix `W ∈ ℝ^{m × d}` (the first part of the readings). -/
noncomputable def tfFun (s : TfSide c) (a : Fin c.C) (we : EuclideanSpace ℝ (TfIx c) × TRd c.N (Fin c.m) f.Ix) : ℝ :=
  tfOut c s (f.wt (fun ix => we.1 ix) fun j => we.2.snd j) (fun p i => we.2.fst (p, i)) a

theorem tok_temperate_tfFun (s : TfSide c) (a : Fin c.C) : (tfFun c f s a).HasTemperateGrowth := by
  have h1 : ∀ ix : TfIx c, (fun we : EuclideanSpace ℝ (TfIx c) × TRd c.N (Fin c.m) f.Ix => we.1 ix).HasTemperateGrowth := fun ix =>
    ((EuclideanSpace.proj ix : EuclideanSpace ℝ (TfIx c) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (TfIx c)) (TRd c.N (Fin c.m) f.Ix))).hasTemperateGrowth
  have h2 : ∀ j : f.Ix, (fun we : EuclideanSpace ℝ (TfIx c) × TRd c.N (Fin c.m) f.Ix => we.2.snd j).HasTemperateGrowth := fun j =>
    (((EuclideanSpace.proj j : EuclideanSpace ℝ f.Ix →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin c.N × Fin c.m)) (EuclideanSpace ℝ f.Ix))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (TfIx c)) (TRd c.N (Fin c.m) f.Ix))).hasTemperateGrowth
  have h3 : ∀ (p : Fin c.N) (i : Fin c.m),
      (fun we : EuclideanSpace ℝ (TfIx c) × TRd c.N (Fin c.m) f.Ix => we.2.fst (p, i)).HasTemperateGrowth := fun p i =>
    (((EuclideanSpace.proj (p, i) : EuclideanSpace ℝ (Fin c.N × Fin c.m) →L[ℝ] ℝ).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin c.N × Fin c.m)) (EuclideanSpace ℝ f.Ix))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (TfIx c)) (TRd c.N (Fin c.m) f.Ix))).hasTemperateGrowth
  have h4 := fun ix => tok_temperate_wt f h1 h2 ix
  exact tok_temperate_tfOut h4 s h3 a

/-- The transformer classifier: pre-trained weights frozen inside a ball of radius `R`,
fine-tuned according to the plan `f`, trained on the cross-entropy and evaluated by the Brier
score. -/
noncomputable def tfNet (R : ℝ) (hR : 0 ≤ R) :
    TokNet c.N (Fin c.m) f.Ix (TfSide c × Fin c.C) (Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) :=
  classNet (tfFun c f) (tok_temperate_tfFun c f) R hR

theorem tfNet_bdd (R : ℝ) (hR : 0 ≤ R) : ∀ l s e, |(tfNet c f R hR).score l s e| ≤ 2 := fun _ s _ => brierC_bdd s.2 _

end

theorem transformer_interval (c : TfCfg) (f : FtPlan (TfIx c)) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ R : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hR : 0 ≤ R) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure ((Tok c.N d × TfSide c) × Fin c.C)) [IsProbabilityMeasure P], TokSubG C₁ P (fun z => z.1.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP d (Fin c.m) f.Ix K b), q.Bdd T A C₀ →
          let S := (tfNet c f R hR).spec w₀ (Z := (Tok c.N d × TfSide c) × Fin c.C) (feat := fun z => z.1.1)
            (measurable_fst.comp measurable_fst) (side := fun z => (z.1.2, z.2)) ((measurable_snd.comp measurable_fst).prodMk measurable_snd) q
          σ ^ 2 ≤ (S.toCV T).s2 P → ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            ReadOK (S.toCV T) P (S.dfold T) h z α η := by
  obtain ⟨n₀, hn⟩ := tok_interval (tfNet c f R hR) one_le_two (tfNet_bdd c f R hR) K T hK A C₀ C₁ hC₀ hC₁ hσ hz hτ hη
  exact ⟨n₀, fun b d hb hd P _ hP w₀ q hq hs h h1 h2 => hn b d hb hd P _ _ hP w₀ q hq hs h h1 h2⟩

section vocab
variable (c : TfCfg) (f : FtPlan (TfIx c))

/-- The trainable parameters: `B` and `A` of LoRA and the directly trained part (without
continuous tokens the first-layer matrix is the empty `m × 0` matrix). -/
abbrev TfTrain := TPar 0 (Fin c.m) f.Ix

/-- Network output for class `a`: base `w₀`, trainable parameters `θ`, input `s`. -/
noncomputable def tfLogit (w₀ : EuclideanSpace ℝ (TfIx c)) (θ : TfTrain c f) (s : TfSide c) (a : Fin c.C) : ℝ :=
  tfOut c s (f.wt (fun ix => w₀ ix) fun j => θ.snd j) (fun _ _ => 0) a

variable {R : ℝ} (hR : 0 ≤ R) {K : ℕ}

/-- The transformer with vocabulary input trained by full-batch gradient descent; a sample is
`(s, y)`. -/
noncomputable def tfGD (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (b : ℕ) (init : Fin K → TfTrain c f) (lr : ℕ → ℝ) :
    LSpec (TfSide c × Fin c.C) (TfTrain c f) (TRd c.N (Fin c.m) f.Ix) K b :=
  (tfNet c f R hR).spec w₀ (feat := fun _ => (0 : Tok c.N 0)) measurable_const (side := fun z => z) measurable_id (THP.gd init lr)

theorem tfFun_vocab (w₀ : EuclideanSpace ℝ (TfIx c)) (θ : TfTrain c f) (s : TfSide c) (a : Fin c.C) :
    tfFun c f s a (w₀, trdL (0 : Tok c.N 0) θ) = tfLogit c f w₀ θ s a := by
  unfold tfFun tfLogit
  have h : (fun (p : Fin c.N) (i : Fin c.m) => (trdL (0 : Tok c.N 0) θ).fst (p, i)) = fun _ _ => 0 := by
    funext p i
    rw [trdL_fst]
    simp
  exact congrArg (fun x => tfOut c s (f.wt (fun ix => w₀ ix) fun j => θ.snd j) x a) h

theorem tfGD_loss (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (b : ℕ) (init : Fin K → TfTrain c f) (lr : ℕ → ℝ)
    (s : TfSide c) (y : Fin c.C) (θ : TfTrain c f) :
    (tfGD c f hR w₀ b init lr).loss (s, y) θ = brierC y (tfLogit c f w₀ θ s) := by
  have h : (tfGD c f hR w₀ b init lr).loss (s, y) θ = brierC y fun a => tfFun c f s a ((w₀ : EuclideanSpace ℝ (TfIx c)), trdL (0 : Tok c.N 0) θ) := rfl
  rw [h]
  simp only [tfFun_vocab]

theorem tfGD_step (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (b : ℕ) (init : Fin K → TfTrain c f) (lr : ℕ → ℝ)
    (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (tfGD c f hR w₀ b init lr).theta x k D (t + 1) = (tfGD c f hR w₀ b init lr).theta x k D t
      - lr t • gradient (fun θ : TfTrain c f => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1)) ((tfGD c f hR w₀ b init lr).theta x k D t) := by
  have h := (tfNet c f R hR).spec_gd w₀ (feat := fun _ : TfSide c × Fin c.C => (0 : Tok c.N 0)) measurable_const (side := fun z => z)
    measurable_id init lr x k D t
  have h2 : ∀ (θ : TfTrain c f) (s : Pt K b), (tfNet c f R hR).loss w₀ (x s) (trdL (0 : Tok c.N 0) θ)
      = ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1) := by
    intro θ s
    have h3 : (tfNet c f R hR).loss w₀ (x s) (trdL (0 : Tok c.N 0) θ)
      = ceLoss (x s).2 fun a => tfFun c f (x s).1 a ((w₀ : EuclideanSpace ℝ (TfIx c)), trdL (0 : Tok c.N 0) θ) := rfl
    rw [h3]
    simp only [tfFun_vocab]
  simp only [h2] at h
  exact h

theorem transformer_vocab_interval (T : ℕ) (hK : 2 ≤ K) (A r₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P] (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R)
        (init : Fin K → TfTrain c f) (lr : ℕ → ℝ), (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          σ ^ 2 ≤ ((tfGD c f hR w₀ b init lr).toCV T).s2 P → ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            ReadOK ((tfGD c f hR w₀ b init lr).toCV T) P ((tfGD c f hR w₀ b init lr).dfold T) h z α η := by
  have hC : 0 < max r₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨n₀, hn⟩ := tok_interval (tfNet c f R hR) one_le_two (tfNet_bdd c f R hR) K T hK (max A 1) (max r₀ 1) 1 hC one_pos hσ hz hτ hη
  refine ⟨n₀, fun b hb P _ w₀ init lr hi hlr hs h h1 h2 => ?_⟩
  have hd : ((0 : ℕ) : ℝ) ≤ max r₀ 1 * ((K : ℝ) * b) := by rw [Nat.cast_zero]; positivity
  have hP : TokSubG 1 P fun _ : TfSide c × Fin c.C => (0 : Tok c.N 0) := by
    intro p u _
    simp
  exact hn b 0 hb hd P measurable_const measurable_id hP w₀ (THP.gd init lr)
    (THP.gd_bdd init lr T (fun k => (hi k).trans (le_max_left _ _)) hlr) hs h h1 h2

end vocab

end CVNet
