import CVNet.Transformer.ClassifierBars
import CVNet.Unbounded.TanhCrossEntropyVariance
/-! # Fine-tuning a transformer with vocabulary input -/

open MeasureTheory Finset Function

namespace CVNet

theorem ceLoss_chance {C : ℕ} (hC : 0 < C) (f : Fin C → ℝ) : (C : ℝ) * Real.log C ≤ ∑ y, ceLoss y f := by
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hne : Nonempty (Fin C) := ⟨⟨0, hC⟩⟩
  have h1 : Real.exp ((∑ y, f y) / C) ≤ (∑ y, Real.exp (f y)) / C := by
    have h2 := convexOn_exp.map_sum_le (t := (univ : Finset (Fin C))) (w := fun _ => (C : ℝ)⁻¹) (p := f)
      (fun _ _ => by positivity) (by simp [hC0.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← mul_sum] at h2
    rwa [inv_mul_eq_div, inv_mul_eq_div] at h2
  have h3 : 0 < ∑ y, Real.exp (f y) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have h4 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp, Real.log_div h3.ne' hC0.ne'] at h4
  have h5 : (C : ℝ) * ((∑ y, f y) / C) = ∑ y, f y := by field_simp
  have h6 := mul_le_mul_of_nonneg_left h4 hC0.le
  rw [h5, mul_sub] at h6
  unfold ceLoss
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold lse
  linarith

/-- Chance level: `log C` for the cross-entropy, `1 - 1/C` for the multiclass Brier score. -/
noncomputable def chance (C : ℕ) (ce : Bool) : ℝ := if ce then Real.log C else 1 - 1 / C

theorem tok_bounded_of_finite {Z : Type*} [Finite Z] [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) : ∃ M, ∀ x k B ζ, |A.φ x k B ζ| ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : (Pt K b → Z) × Fin K × Finset (Pt K b) × Z => |A.φ q.1 q.2.1 q.2.2.1 q.2.2.2|).bddAbove
  exact ⟨M, fun x k B ζ => hM ⟨(x, k, B, ζ), rfl⟩⟩

section vocab
variable (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ}

/-- The transformer with vocabulary input trained by the linear-history rule on the
cross-entropy; the evaluation score is the cross-entropy (`ce = true`) or the multiclass Brier
score. A sample is `(s, y)`. -/
noncomputable def tfVocab (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP 0 (Fin c.m) f.Ix K b) :
    LSpec (TfSide c × Fin c.C) (TfTrain c f) (TRd c.N (Fin c.m) f.Ix) K b :=
  (tfNetE c f R hR ce).spec w₀ (feat := fun _ => (0 : Tok c.N 0)) measurable_const (side := fun z => z) measurable_id q

theorem tfVocab_loss (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP 0 (Fin c.m) f.Ix K b)
    (s : TfSide c) (y : Fin c.C) (θ : TfTrain c f) :
    (tfVocab c f hR ce w₀ q).loss (s, y) θ = if ce then ceLoss y (tfLogit c f w₀ θ s) else brierC y (tfLogit c f w₀ θ s) := by
  have h : (fun a => tfFun c f s a ((w₀ : EuclideanSpace ℝ (TfIx c)), trdL (0 : Tok c.N 0) θ)) = tfLogit c f w₀ θ s :=
    funext fun a => tfFun_vocab c f w₀ θ s a
  have h2 := tfNetE_score c f R hR ce w₀ s y (trdL (0 : Tok c.N 0) θ)
  rw [h] at h2
  exact h2

theorem tfVocab_theta (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP 0 (Fin c.m) f.Ix K b) :
    (tfVocab c f hR ce w₀ q).theta = (tfVocab c f hR false w₀ q).theta := by
  cases ce
  · rfl
  · funext x k D t
    exact LSpec.withScore_theta (tfVocab c f hR false w₀ q) (tfVocab c f hR true w₀ q).score (tfVocab c f hR true w₀ q).meas_score x k D t

theorem tfVocab_step (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr : ℕ → ℝ)
    (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (tfVocab c f hR ce w₀ (THP.gd init lr)).theta x k D (t + 1) = (tfVocab c f hR ce w₀ (THP.gd init lr)).theta x k D t
      - lr t • gradient (fun θ : TfTrain c f => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1)) ((tfVocab c f hR ce w₀ (THP.gd init lr)).theta x k D t) := by
  rw [tfVocab_theta]
  exact tfGD_step c f hR w₀ b init lr x k D t

theorem tfVocab_s2_ge (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP 0 (Fin c.m) f.Ix K b) (T : ℕ)
    (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) (hn : NoisyClass γ P)
    {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (hbeat : ∫ x, ((tfVocab c f hR ce w₀ q).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀) :
    γ * κ₀ ^ 2 ≤ ((tfVocab c f hR ce w₀ q).toCV T).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hn
  have hC : 0 < c.C := Fin.pos_iff_nonempty.mpr (tok_nonempty_class (P := P))
  obtain ⟨M, hM⟩ := tok_bounded_of_finite ((tfVocab c f hR ce w₀ q).toCV T)
  refine ((tfVocab c f hR ce w₀ q).toCV T).s2_ge_of_beats_chance_class hM hK hb hπ hγ hγπ (fun x k ξ => ?_) hκ hbeat
  have h1 : ∀ a, ((tfVocab c f hR ce w₀ q).toCV T).φ x k ∅ (ξ, a)
      = if ce then ceLoss a (tfLogit c f w₀ ((tfVocab c f hR ce w₀ q).theta x k ∅ T) ξ)
        else brierC a (tfLogit c f w₀ ((tfVocab c f hR ce w₀ q).theta x k ∅ T) ξ) := fun a => tfVocab_loss c f hR ce w₀ q ξ a _
  simp only [h1]
  cases ce
  · exact brierC_chance hC _
  · exact ceLoss_chance hC _

theorem transformer_vocab_bars (K T : ℕ) (hK : 2 ≤ K) (A C₀ : ℝ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP 0 (Fin c.m) f.Ix K b), q.Bdd T A C₀ →
        ∫ x, ((tfVocab c f hR ce w₀ q).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ →
          BarsOK ((tfVocab c f hR ce w₀ q).toCV T) P ((tfVocab c f hR ce w₀ q).dfold T) τ z α η := by
  have hσ : 0 < √(γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(γ * κ₀ ^ 2) ^ 2 = γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨n₀, hn⟩ := tok_bars (tfNetE c f R hR ce) K T hK A C₀ 1 hC₀ one_pos hσ hz hτ hη
  refine ⟨max n₀ 1, fun b hb P _ hL w₀ q hq hbeat => ?_⟩
  have hb1 : b ≠ 0 := by have := (le_max_right n₀ 1).trans hb; omega
  have hd : ((0 : ℕ) : ℝ) ≤ C₀ * ((K : ℝ) * b) := by rw [Nat.cast_zero]; positivity
  have hP : TokSubG 1 P fun _ : TfSide c × Fin c.C => (0 : Tok c.N 0) := by
    intro p u _
    simp
  refine hn b 0 ((le_max_left _ _).trans hb) hd P measurable_const measurable_id hP w₀ q hq ?_
  rw [hσ2]
  exact tfVocab_s2_ge c f hR ce w₀ q T P (by omega) hb1 hγ.le hL hκ.le hbeat

end vocab

end CVNet
