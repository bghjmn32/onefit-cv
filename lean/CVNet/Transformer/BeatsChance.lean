import CVNet.Transformer.MulticlassNoise
import CVNet.Transformer.Main
/-! # Fine-tuning a transformer under elementary conditions -/

open MeasureTheory Finset Function

namespace CVNet

theorem classNet_s2_ge {N C : ℕ} {μ ι S : Type} [Fintype μ] [Fintype ι] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (out : S → Fin C → V × TRd N μ ι → ℝ) (h : ∀ s a, (out s a).HasTemperateGrowth)
    (R : ℝ) (hR : 0 ≤ R) (w₀ : Metric.closedBall (0 : V) R) {X : Type} [MeasurableSpace X] {d K b : ℕ} {ft : X → Tok N d} {sd : X → S}
    (hf : Measurable fun z : X × Fin C => ft z.1) (hs : Measurable fun z : X × Fin C => (sd z.1, z.2)) (q : THP d μ ι K b) (T : ℕ)
    (P : Measure (X × Fin C)) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) (hn : NoisyClass γ P) {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    (hbeat : ∫ x, (((classNet out h R hR).spec w₀ hf hs q).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 - 1 / C - κ₀) :
    γ * κ₀ ^ 2 ≤ (((classNet out h R hR).spec w₀ hf hs q).toCV T).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hn
  have hC : 0 < C := Fin.pos_iff_nonempty.mpr (tok_nonempty_class (P := P))
  exact (((classNet out h R hR).spec w₀ hf hs q).toCV T).s2_ge_of_beats_chance_class (M := 2) (r₀ := 1 - 1 / C)
    (fun x k B ζ => brierC_bdd ζ.2 _) hK hb hπ hγ hγπ
    (fun x k ξ => brierC_chance hC fun a => out (sd ξ) a ((w₀ : V), trdL (ft ξ) (((classNet out h R hR).spec w₀ hf hs q).theta x k ∅ T))) hκ hbeat

theorem transformer_beats_chance (c : TfCfg) (f : FtPlan (TfIx c)) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ R : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hR : 0 ≤ R) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure ((Tok c.N d × TfSide c) × Fin c.C)) [IsProbabilityMeasure P], TokSubG C₁ P (fun z => z.1.1) → NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP d (Fin c.m) f.Ix K b), q.Bdd T A C₀ →
          let S := (tfNet c f R hR).spec w₀ (Z := (Tok c.N d × TfSide c) × Fin c.C) (feat := fun z => z.1.1)
            (measurable_fst.comp measurable_fst) (side := fun z => (z.1.2, z.2)) ((measurable_snd.comp measurable_fst).prodMk measurable_snd) q
          ∫ x, (S.toCV T).Rhat x ∂sampleLaw K b P ≤ 1 - 1 / c.C - κ₀ → ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            ReadOK (S.toCV T) P (S.dfold T) h z α η := by
  have hσ : 0 < √(γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(γ * κ₀ ^ 2) ^ 2 = γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨n₀, hn⟩ := transformer_interval c f K T hK A C₀ C₁ R hC₀ hC₁ hR hσ hz hτ hη
  refine ⟨max n₀ 1, fun b d hb hd P _ hP hL w₀ q hq => ?_⟩
  intro S hbeat h h1 h2
  have hb1 : b ≠ 0 := by have := (le_max_right n₀ 1).trans hb; omega
  refine hn b d ((le_max_left _ _).trans hb) hd P hP w₀ q hq ?_ h h1 h2
  rw [hσ2]
  exact classNet_s2_ge (tfFun c f) (tok_temperate_tfFun c f) R hR w₀ (X := Tok c.N d × TfSide c) (ft := Prod.fst) (sd := Prod.snd)
    (measurable_fst.comp measurable_fst) ((measurable_snd.comp measurable_fst).prodMk measurable_snd) q T P (by omega) hb1 hγ.le hL hκ.le hbeat

theorem transformer_vocab_beats_chance (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (K T : ℕ) (hK : 2 ≤ K) (A r₀ : ℝ)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr : ℕ → ℝ),
        (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          ∫ x, ((tfGD c f hR w₀ b init lr).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 - 1 / c.C - κ₀ →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              ReadOK ((tfGD c f hR w₀ b init lr).toCV T) P ((tfGD c f hR w₀ b init lr).dfold T) h z α η := by
  have hσ : 0 < √(γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(γ * κ₀ ^ 2) ^ 2 = γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨n₀, hn⟩ := transformer_vocab_interval c f hR T hK A r₀ hσ hz hτ hη
  refine ⟨max n₀ 1, fun b hb P _ hL w₀ init lr hi hlr hbeat h h1 h2 => ?_⟩
  have hb1 : b ≠ 0 := by have := (le_max_right n₀ 1).trans hb; omega
  refine hn b ((le_max_left _ _).trans hb) P w₀ init lr hi hlr ?_ h h1 h2
  rw [hσ2]
  exact classNet_s2_ge (tfFun c f) (tok_temperate_tfFun c f) R hR w₀ (X := TfSide c) (ft := fun _ => (0 : Tok c.N 0)) (sd := fun s => s)
    measurable_const measurable_id (THP.gd init lr) T P (by omega) hb1 hγ.le hL hκ.le hbeat

end CVNet
