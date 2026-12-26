import CVNet.Transformer.SquaredLoss
import CVNet.Transformer.RegressionLaw
/-! # Regression with noise: no condition on the variance -/

open MeasureTheory ProbabilityTheory Finset Function

namespace CVNet

/-- Bounds for the moments of the noisy response. -/
noncomputable def regMy (G : ℝ) (v : NNReal) (r : ℕ) : ℝ := 2 ^ r * (G ^ r + ∫ t, |t| ^ r ∂gaussianReal 0 v)

section
variable {N : ℕ} {μ ι S Λ : Type} [Fintype μ] [Fintype ι] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {out : Λ × S → TRd N μ ι → ℝ}

theorem sq_s2_ge (ho : UTemp out) (K T : ℕ) (hK : 2 ≤ K) {A C₀ C₁ G : ℝ} (hC₁ : 0 < C₁) {X : Type} [MeasurableSpace X] {b d : ℕ} (hb : 2 ≤ b)
    {ρ : Measure X} [IsProbabilityMeasure ρ] {ft : X → Tok N d} (hft : Measurable ft) {sd : X → S} (hsd : Measurable sd)
    (hρ : TokSubG C₁ ρ ft) {f : X → ℝ} (hf : Measurable f) (hG : ∀ x, |f x| ≤ G) (v : NNReal) (l : Λ) (q : THP d μ ι K b) (hq : q.Bdd T A C₀) :
    2 * (v : ℝ) ^ 2 ≤ ((sqSpec ho l (feat := fun z : X × ℝ => ft z.1) (hft.comp measurable_fst) (side := fun z => sd z.1) (hsd.comp measurable_fst)
      (y := fun z => z.2) measurable_snd q).toCV T).s2 (regLawX ρ f v) := by
  have hP : IsProbabilityMeasure (regLawX ρ f v) := isProb_regX hf
  have h1 : TokSubG C₁ (regLawX ρ f v) fun z : X × ℝ => ft z.1 := tokSubG_regLawX hf hft hρ
  have h2 : ∀ r : ℕ, Integrable (fun z : X × ℝ => |z.2| ^ r) (regLawX ρ f v) ∧ ∫ z, |z.2| ^ r ∂regLawX ρ f v ≤ regMy G v r := fun r =>
    regX_mom hf hG r
  obtain ⟨R, Y, E⟩ := sq_env ho K T hK hC₁ (regMy G v) hb (regLawX ρ f v) (feat := fun z : X × ℝ => ft z.1) (hft.comp measurable_fst)
    (side := fun z => sd z.1) (hsd.comp measurable_fst) (y := fun z => z.2) measurable_snd h1 h2 l q hq
  exact regX_s2_ge_of_env hf (fun x k => ⟨fun ξ => out (l, sd ξ) (trdL (ft ξ) ((sqSpec ho l (feat := fun z : X × ℝ => ft z.1)
    (hft.comp measurable_fst) (side := fun z => sd z.1) (hsd.comp measurable_fst) (y := fun z => z.2) measurable_snd q).theta x k ∅ T)),
      fun ζ => rfl⟩) E le_rfl le_rfl hK hb

theorem sq_bars_noise (ho : UTemp out) (K T : ℕ) (hK : 2 ≤ K) (A C₀ C₁ G : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {v : NNReal} (hv : 0 < v)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {X : Type} [MeasurableSpace X] (b d : ℕ), n₀ ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] {ft : X → Tok N d} (hft : Measurable ft) {sd : X → S} (hsd : Measurable sd), TokSubG C₁ ρ ft →
        ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ G) → ∀ (l : Λ) (q : THP d μ ι K b), q.Bdd T A C₀ →
          BarsOK ((sqSpec ho l (feat := fun z : X × ℝ => ft z.1) (hft.comp measurable_fst) (side := fun z => sd z.1) (hsd.comp measurable_fst)
            (y := fun z => z.2) measurable_snd q).toCV T) (regLawX ρ f v)
            ((sqSpec ho l (feat := fun z : X × ℝ => ft z.1) (hft.comp measurable_fst) (side := fun z => sd z.1) (hsd.comp measurable_fst)
              (y := fun z => z.2) measurable_snd q).dfold T) τ z α η := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  obtain ⟨n₀, hn⟩ := sq_bars ho K T hK A C₀ C₁ hC₀ hC₁ (regMy G v) hv' hz hτ hη
  refine ⟨max n₀ 2, fun {X} _ b d hb hd ρ _ ft hft sd hsd hρ f hf hG l q hq => ?_⟩
  have hP : IsProbabilityMeasure (regLawX ρ f v) := isProb_regX hf
  have h1 : TokSubG C₁ (regLawX ρ f v) fun z : X × ℝ => ft z.1 := tokSubG_regLawX hf hft hρ
  have h2 : ∀ r : ℕ, Integrable (fun z : X × ℝ => |z.2| ^ r) (regLawX ρ f v) ∧ ∫ z, |z.2| ^ r ∂regLawX ρ f v ≤ regMy G v r := fun r =>
    regX_mom hf hG r
  have h3 := sq_s2_ge ho K T hK hC₁ ((le_max_right _ _).trans hb) hft hsd hρ hf hG v l q hq
  refine hn b d ((le_max_left _ _).trans hb) hd (regLawX ρ f v) (feat := fun z : X × ℝ => ft z.1) (hft.comp measurable_fst)
    (side := fun z => sd z.1) (hsd.comp measurable_fst) (y := fun z => z.2) measurable_snd h1 h2 l q hq (le_trans ?_ h3)
  nlinarith [sq_nonneg (v : ℝ)]

end

end CVNet
