import CVNet.Transformer.TokenNetworksUnbounded
import CVNet.Transformer.Attention
import CVNet.Unbounded.TanhCrossEntropyVariance
/-! # The attention network scored by the cross-entropy -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- The attention network trained on the logistic loss and scored by an arbitrary temperate
function `g y f` of label and logit. -/
noncomputable def attNetS (N m w : ℕ) (g : Bool → ℝ → ℝ) (hg : ∀ y, (g y).HasTemperateGrowth) :
    TokNet N (Fin 3 × Fin m) (AttIx m w) (Unit × Bool) Unit where
  loss := (attNet N m w).loss
  score := fun _ s e => g s.2 (attOut e)
  loss_temp := (attNet N m w).loss_temp
  score_temp := utemp_plain hg fun _ => tok_temperate_attOut

theorem tok_temperate_logit : ∀ _ : Bool, (fun f : ℝ => f).HasTemperateGrowth := fun _ => (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth

section
variable {N d m w K b : ℕ}

/-- The attention network trained by the linear-history rule on the cross-entropy and scored by
the cross-entropy. -/
noncomputable def attCE (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) : LSpec (Tok N d × Bool) (AttPar d m w) (AttRd N m w) K b :=
  (attNetS N m w logis tg_temperate_logis).spec () measurable_fst measurable_attSide q

/-- Uses the logit itself as score, with the same training; it only serves to transfer moment
bounds for the logit. -/
noncomputable def attLogit (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) : LSpec (Tok N d × Bool) (AttPar d m w) (AttRd N m w) K b :=
  (attNetS N m w (fun _ f => f) tok_temperate_logit).spec () measurable_fst measurable_attSide q

theorem attCE_loss (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) (x : Tok N d) (y : Bool) (θ : AttPar d m w) :
    (attCE q).loss (x, y) θ = logis y (attOut (trdL x θ)) := rfl

theorem attCE_phi (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) (T : ℕ) (x : Pt K b → Tok N d × Bool) (k : Fin K) (B : Finset (Pt K b))
    (ζ : Tok N d × Bool) : ((attCE q).toCV T).φ x k B ζ = logis ζ.2 (attOut (trdL ζ.1 ((attHist q).theta x k B T))) :=
  LSpec.withScore_phi (attHist q) (fun z e => logis z.2 (attOut e)) (attCE q).meas_score T x k B ζ

theorem attLogit_phi (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) (T : ℕ) (x : Pt K b → Tok N d × Bool) (k : Fin K) (B : Finset (Pt K b))
    (ζ : Tok N d × Bool) : ((attLogit q).toCV T).φ x k B ζ = attOut (trdL ζ.1 ((attHist q).theta x k B T)) :=
  LSpec.withScore_phi (attHist q) (fun _ e => attOut e) (attLogit q).meas_score T x k B ζ

theorem attCE_s2_ge (T : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) {C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (Tok N d × Bool)} [IsProbabilityMeasure P]
    (hP : TokSubG C₁ P Prod.fst) {A C₀ : ℝ} (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) (hq : q.Bdd T A C₀) {γ : ℝ} (hγ : 0 ≤ γ)
    (hn : NoisyLab γ P) {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (hbeat : ∫ x, ((attCE q).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀) :
    (4 * γ * κ₀) ^ 2 ≤ ((attCE q).toCV T).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hn
  obtain ⟨R₁, Y₁, E1⟩ := tok_env (attNetS N m w logis tg_temperate_logis) K T hK hC₁ hb P measurable_fst measurable_attSide hP () q hq
  obtain ⟨R₂, Y₂, E2⟩ := tok_env (attNetS N m w (fun _ f => f) tok_temperate_logit) K T hK hC₁ hb P measurable_fst measurable_attSide hP () q hq
  have hB : ∀ (x : Pt K b → Tok N d × Bool) (k : Fin K) (ξ : Tok N d) (y : Bool),
      ((attLogit q).toCV T).φ x k ∅ (ξ, y) = ((attLogit q).toCV T).φ x k ∅ (ξ, false) := fun x k ξ y => by
    rw [attLogit_phi, attLogit_phi]
  have hA : ∀ (x : Pt K b → Tok N d × Bool) (k : Fin K) (ζ : Tok N d × Bool), ((attCE q).toCV T).φ x k ∅ ζ
      = Real.log (1 + Real.exp (((attLogit q).toCV T).φ x k ∅ ζ)) - lab01 ζ.2 * ((attLogit q).toCV T).φ x k ∅ ζ := fun x k ζ => by
    rw [attLogit_phi, attCE_phi]
    rfl
  exact logit_s2_ge E1 E2 le_rfl le_rfl one_le_two one_le_two hK hb hB hA hπ hγ hγπ hκ hbeat

end

theorem attention_bars (K T N m w : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {σ : ℝ} (hσ : 0 < σ)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Tok N d × Bool)) [IsProbabilityMeasure P], TokSubG C₁ P Prod.fst →
        ∀ q : THP d (Fin 3 × Fin m) (AttIx m w) K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((attHist q).toCV T).s2 P →
          BarsOK ((attHist q).toCV T) P ((attHist q).dfold T) τ z α η := by
  obtain ⟨n₀, hn⟩ := tok_bars (attNet N m w) K T hK A C₀ C₁ hC₀ hC₁ hσ hz hτ hη
  exact ⟨n₀, fun b d hb hd P _ hP q hq hs => hn b d hb hd P measurable_fst measurable_attSide hP () q hq hs⟩

theorem attention_error (K T N m w : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Tok N d × Bool)) [IsProbabilityMeasure P], TokSubG C₁ P Prod.fst →
        ∀ q : THP d (Fin 3 × Fin m) (AttIx m w) K b, q.Bdd T A C₀ →
          (∫ x, |((attHist q).toCV T).Vhat x - ((attHist q).toCV T).s2 P| ∂sampleLaw K b P ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → ReadRad ((attHist q).toCV T) P ((attHist q).dfold T) h
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨C, hC, hn⟩ := tok_error (attNet N m w) K T hK A C₀ C₁ hC₀ hC₁ hε
  exact ⟨C, hC, fun b d hb hd P _ hP q hq => hn b d hb hd P measurable_fst measurable_attSide hP () q hq⟩

theorem attention_crossEntropy (K T N m w : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {σ : ℝ} (hσ : 0 < σ)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Tok N d × Bool)) [IsProbabilityMeasure P], TokSubG C₁ P Prod.fst →
        ∀ q : THP d (Fin 3 × Fin m) (AttIx m w) K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((attCE q).toCV T).s2 P →
          BarsOK ((attCE q).toCV T) P ((attCE q).dfold T) τ z α η := by
  obtain ⟨n₀, hn⟩ := tok_bars (attNetS N m w logis tg_temperate_logis) K T hK A C₀ C₁ hC₀ hC₁ hσ hz hτ hη
  exact ⟨n₀, fun b d hb hd P _ hP q hq hs => hn b d hb hd P measurable_fst measurable_attSide hP () q hq hs⟩

theorem attention_crossEntropy_beats_chance (K T N m w : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {γ κ₀ : ℝ}
    (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Tok N d × Bool)) [IsProbabilityMeasure P], TokSubG C₁ P Prod.fst → NoisyLab γ P →
        ∀ q : THP d (Fin 3 × Fin m) (AttIx m w) K b, q.Bdd T A C₀ →
          ∫ x, ((attCE q).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀ → BarsOK ((attCE q).toCV T) P ((attCE q).dfold T) τ z α η := by
  obtain ⟨n₀, hn⟩ := attention_crossEntropy K T N m w hK A C₀ C₁ hC₀ hC₁ (σ := 4 * γ * κ₀) (by positivity) hz hτ hη
  refine ⟨max n₀ 2, fun b d hb hd P _ hP hL q hq hbeat => ?_⟩
  exact hn b d ((le_max_left _ _).trans hb) hd P hP q hq (attCE_s2_ge T hK ((le_max_right _ _).trans hb) hC₁ hP q hq hγ.le hL hκ.le hbeat)

end CVNet
