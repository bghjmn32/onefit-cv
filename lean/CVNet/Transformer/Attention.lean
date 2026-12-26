import CVNet.Transformer.Binary
import CVNet.Transformer.FullBatch
import CVNet.Transformer.BinaryNoise
import CVNet.Transformer.AttentionDefs
/-! # Error bars for the attention network -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- The single-head attention network with all parameters trained on the logistic loss and
evaluated by the Brier score. -/
noncomputable def attNet (N m w : ℕ) : TokNet N (Fin 3 × Fin m) (AttIx m w) (Unit × Bool) Unit :=
  plainNet (fun _ => attOut) fun _ => tok_temperate_attOut

section
variable {N d m w K b : ℕ}

theorem measurable_attSide : Measurable fun z : Tok N d × Bool => (((), z.2) : Unit × Bool) := measurable_const.prodMk measurable_snd

/-- The attention network under the linear-history training rule; a sample is `(x,
y)` with `N` tokens `x` and a 0/1 label `y`. -/
noncomputable def attHist (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) : LSpec (Tok N d × Bool) (AttPar d m w) (AttRd N m w) K b :=
  (attNet N m w).spec () measurable_fst measurable_attSide q

/-- The attention network trained by full-batch gradient descent: fold size `b`, initial values
`init k`, step size `lr t` at step `t`. -/
noncomputable def attGD (b : ℕ) (init : Fin K → AttPar d m w) (lr : ℕ → ℝ) : LSpec (Tok N d × Bool) (AttPar d m w) (AttRd N m w) K b :=
  attHist (THP.gd init lr)

theorem attHist_loss (q : THP d (Fin 3 × Fin m) (AttIx m w) K b) (x : Tok N d) (y : Bool) (θ : AttPar d m w) :
    (attHist q).loss (x, y) θ = brier y (attOut (trdL x θ)) := rfl

theorem attGD_step (init : Fin K → AttPar d m w) (lr : ℕ → ℝ) (x : Pt K b → Tok N d × Bool) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (attGD b init lr).theta x k D (t + 1) = (attGD b init lr).theta x k D t
      - lr t • gradient (fun θ : AttPar d m w => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, logis (x s).2 (attOut (trdL (x s).1 θ))) ((attGD b init lr).theta x k D t) :=
  (attNet N m w).spec_gd () measurable_fst measurable_attSide init lr x k D t

theorem attNet_bdd (N m w : ℕ) : ∀ l s e, |(attNet N m w).score l s e| ≤ 1 := fun _ s e => brier_bdd s.2 (attOut e)

end

theorem attention_history_interval (K T N m w : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {σ : ℝ} (hσ : 0 < σ)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Tok N d × Bool)) [IsProbabilityMeasure P], TokSubG C₁ P Prod.fst →
        ∀ q : THP d (Fin 3 × Fin m) (AttIx m w) K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((attHist q).toCV T).s2 P →
          ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            ReadOK ((attHist q).toCV T) P ((attHist q).dfold T) h z α η := by
  obtain ⟨n₀, hn⟩ := tok_interval (attNet N m w) le_rfl (attNet_bdd N m w) K T hK A C₀ C₁ hC₀ hC₁ hσ hz hτ hη
  exact ⟨n₀, fun b d hb hd P _ hP q hq hs h h1 h2 => hn b d hb hd P measurable_fst measurable_attSide hP () q hq hs h h1 h2⟩

theorem attention_interval (K T N m w : ℕ) (hK : 2 ≤ K) (A r₀ C₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Tok N d × Bool)) [IsProbabilityMeasure P],
        P.map Prod.fst = Measure.pi (fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin d))) →
        ∀ (init : Fin K → AttPar d m w) (lr : ℕ → ℝ), (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          σ ^ 2 ≤ ((attGD b init lr).toCV T).s2 P → ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            ReadOK ((attGD b init lr).toCV T) P ((attGD b init lr).dfold T) h z α η := by
  have hC : 0 < max (max C₀ r₀) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨n₀, hn⟩ := attention_history_interval K T N m w hK (max A 1) (max (max C₀ r₀) 1) 2 hC two_pos hσ hz hτ hη
  refine ⟨n₀, fun b d hb hd P _ hP init lr hi hlr hs h h1 h2 => ?_⟩
  exact hn b d hb (hd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))) P
    (tokSubG_of_gauss measurable_fst hP) (THP.gd init lr)
    (THP.gd_bdd init lr T (fun k => (hi k).trans ((le_max_right _ _).trans (le_max_left _ _))) hlr) hs h h1 h2

theorem attention_interval_beats_chance (K T N m w : ℕ) (hK : 2 ≤ K) (A r₀ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (b d : ℕ), n₀ ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Tok N d × Bool)) [IsProbabilityMeasure P],
        P.map Prod.fst = Measure.pi (fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin d))) → NoisyLab γ P →
        ∀ (init : Fin K → AttPar d m w) (lr : ℕ → ℝ), (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          ∫ x, ((attGD b init lr).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 / 4 - κ₀ →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              ReadOK ((attGD b init lr).toCV T) P ((attGD b init lr).dfold T) h z α η := by
  have hσ : 0 < √(4 * γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(4 * γ * κ₀ ^ 2) ^ 2 = 4 * γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨n₀, hn⟩ := attention_interval K T N m w hK A r₀ C₀ hσ hz hτ hη
  refine ⟨max n₀ 1, fun b d hb hd P _ hP hL init lr hi hlr hbeat h h1 h2 => ?_⟩
  have hb1 : b ≠ 0 := by have := (le_max_right n₀ 1).trans hb; omega
  refine hn b d ((le_max_left _ _).trans hb) hd P hP init lr hi hlr ?_ h h1 h2
  rw [hσ2]
  exact s2_ge_beats_chance (attGD b init lr) T P (fun x θ => attOut (trdL x θ)) (fun ξ y θ => attHist_loss _ ξ y θ) (by omega) hb1
    hγ.le hL hκ.le hbeat

end CVNet
