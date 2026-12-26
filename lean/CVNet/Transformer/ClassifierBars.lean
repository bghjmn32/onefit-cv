import CVNet.Transformer.TokenNetworksUnbounded
import CVNet.Transformer.BeatsChance
/-! # Fine-tuning a transformer: four conclusions for cross-entropy and Brier score -/

open MeasureTheory Finset Function

namespace CVNet

/-- As `tfNet`, with a choice of evaluation score: softmax cross-entropy for `ce = true`,
multiclass Brier score for `ce = false`. -/
noncomputable def tfNetE (c : TfCfg) (f : FtPlan (TfIx c)) (R : ℝ) (hR : 0 ≤ R) (ce : Bool) :
    TokNet c.N (Fin c.m) f.Ix (TfSide c × Fin c.C) (Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) :=
  if ce then
    { loss := (tfNet c f R hR).loss
      score := (tfNet c f R hR).loss
      loss_temp := (tfNet c f R hR).loss_temp
      score_temp := (tfNet c f R hR).loss_temp }
  else tfNet c f R hR

theorem tfNetE_score (c : TfCfg) (f : FtPlan (TfIx c)) (R : ℝ) (hR : 0 ≤ R) (ce : Bool) (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R)
    (s : TfSide c) (y : Fin c.C) (e : TRd c.N (Fin c.m) f.Ix) : (tfNetE c f R hR ce).score w₀ (s, y) e
      = if ce then ceLoss y (fun a => tfFun c f s a ((w₀ : EuclideanSpace ℝ (TfIx c)), e))
        else brierC y fun a => tfFun c f s a ((w₀ : EuclideanSpace ℝ (TfIx c)), e) := by
  cases ce <;> rfl

theorem transformer_bars (c : TfCfg) (f : FtPlan (TfIx c)) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ R : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hR : 0 ≤ R) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure ((Tok c.N d × TfSide c) × Fin c.C)) [IsProbabilityMeasure P], TokSubG C₁ P (fun z => z.1.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP d (Fin c.m) f.Ix K b), q.Bdd T A C₀ →
          let S := (tfNetE c f R hR ce).spec w₀ (Z := (Tok c.N d × TfSide c) × Fin c.C) (feat := fun z => z.1.1)
            (measurable_fst.comp measurable_fst) (side := fun z => (z.1.2, z.2)) ((measurable_snd.comp measurable_fst).prodMk measurable_snd) q
          σ ^ 2 ≤ (S.toCV T).s2 P → BarsOK (S.toCV T) P (S.dfold T) τ z α η := by
  obtain ⟨n₀, hn⟩ := tok_bars (tfNetE c f R hR ce) K T hK A C₀ C₁ hC₀ hC₁ hσ hz hτ hη
  exact ⟨n₀, fun b d hb hd P _ hP w₀ q hq hs => hn b d hb hd P _ _ hP w₀ q hq hs⟩

theorem transformer_error (c : TfCfg) (f : FtPlan (TfIx c)) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ R : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure ((Tok c.N d × TfSide c) × Fin c.C)) [IsProbabilityMeasure P], TokSubG C₁ P (fun z => z.1.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP d (Fin c.m) f.Ix K b), q.Bdd T A C₀ →
          let S := (tfNetE c f R hR ce).spec w₀ (Z := (Tok c.N d × TfSide c) × Fin c.C) (feat := fun z => z.1.1)
            (measurable_fst.comp measurable_fst) (side := fun z => (z.1.2, z.2)) ((measurable_snd.comp measurable_fst).prodMk measurable_snd) q
          (∫ x, |(S.toCV T).Vhat x - (S.toCV T).s2 P| ∂sampleLaw K b P ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → ReadRad (S.toCV T) P (S.dfold T) h
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨C, hC, hn⟩ := tok_error (tfNetE c f R hR ce) K T hK A C₀ C₁ hC₀ hC₁ hε
  exact ⟨C, hC, fun b d hb hd P _ hP w₀ q hq => hn b d hb hd P _ _ hP w₀ q hq⟩

theorem transformer_vocab_bars_beats_chance (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (K T : ℕ) (hK : 2 ≤ K) (A r₀ : ℝ)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr : ℕ → ℝ),
        (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          ∫ x, ((tfGD c f hR w₀ b init lr).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 - 1 / c.C - κ₀ →
            BarsOK ((tfGD c f hR w₀ b init lr).toCV T) P ((tfGD c f hR w₀ b init lr).dfold T) τ z α η := by
  have hσ : 0 < √(γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(γ * κ₀ ^ 2) ^ 2 = γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hC : 0 < max r₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨n₀, hn⟩ := tok_bars (tfNet c f R hR) K T hK (max A 1) (max r₀ 1) 1 hC one_pos hσ hz hτ hη
  refine ⟨max n₀ 1, fun b hb P _ hL w₀ init lr hi hlr hbeat => ?_⟩
  have hb1 : b ≠ 0 := by have := (le_max_right n₀ 1).trans hb; omega
  have hd : ((0 : ℕ) : ℝ) ≤ max r₀ 1 * ((K : ℝ) * b) := by rw [Nat.cast_zero]; positivity
  have hP : TokSubG 1 P fun _ : TfSide c × Fin c.C => (0 : Tok c.N 0) := by
    intro p u _
    simp
  refine hn b 0 ((le_max_left _ _).trans hb) hd P measurable_const measurable_id hP w₀ (THP.gd init lr)
    (THP.gd_bdd init lr T (fun k => (hi k).trans (le_max_left _ _)) hlr) ?_
  rw [hσ2]
  exact classNet_s2_ge (tfFun c f) (tok_temperate_tfFun c f) R hR w₀ (X := TfSide c) (ft := fun _ => (0 : Tok c.N 0)) (sd := fun s => s)
    measurable_const measurable_id (THP.gd init lr) T P (by omega) hb1 hγ.le hL hκ.le hbeat

end CVNet
