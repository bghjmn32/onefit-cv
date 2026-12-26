import CVNet.Unbounded.SmoothedIndicator
/-! # Coverage with a rate -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem gauss_abs_lip (u v : ℝ) : |(gaussianReal 0 1).real (Set.Iic u) - (gaussianReal 0 1).real (Set.Iic v)| ≤ |u - v| := by
  rcases le_total u v with h | h
  · have h1 := Stein.gauss_lip h
    have h2 : (gaussianReal 0 1).real (Set.Iic u) ≤ (gaussianReal 0 1).real (Set.Iic v) := NormalApprox.gauss_cdf_mono h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h1 := Stein.gauss_lip h
    have h2 : (gaussianReal 0 1).real (Set.Iic v) ≤ (gaussianReal 0 1).real (Set.Iic u) := NormalApprox.gauss_cdf_mono h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem cover_abs_rate {z α : ℝ} (hz : IsTwoSided z α) {σ : ℝ} (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Ω → ℝ} {v k : ℝ} (hWm : Measurable W) (hs2 : σ ^ 2 ≤ v)
    (hF : ∀ u : ℝ, |μ.real {x | W x ≤ u * √v} - (gaussianReal 0 1).real (Set.Iic u)| ≤ k) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    {V : Ω → ℝ} (hVint : Integrable V μ) :
    |μ.real {x | |W x| ≤ z * √(V x)} - (1 - α)| ≤ 2 * k + (2 * z + 1) * θ + (∫ x, |V x - v| ∂μ) / (θ * σ ^ 2) := by
  obtain ⟨hz0, hzα⟩ := hz
  set Φ : ℝ → ℝ := fun u => (gaussianReal 0 1).real (Set.Iic u) with hΦ
  have hlip : ∀ x y, |Φ x - Φ y| ≤ |x - y| := gauss_abs_lip
  have hθσ : 0 < θ * σ ^ 2 := by positivity
  set s := √v with hs
  have hs2pos : 0 < v := lt_of_lt_of_le (by positivity) hs2
  have hs0 : 0 < s := Real.sqrt_pos.mpr hs2pos
  have hss : s ^ 2 = v := Real.sq_sqrt hs2pos.le
  set β : ℝ := (∫ x, |V x - v| ∂μ) / (θ * σ ^ 2) with hβ
  set Bad : Set Ω := {x | θ * v ≤ |V x - v|} with hBad
  have hBadP : μ.real Bad ≤ β := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => |V x - v|)
      (ae_of_all _ fun x => abs_nonneg _) ((hVint.sub (integrable_const _)).abs) (θ * v)
    rw [hβ, le_div_iff₀ hθσ]
    calc μ.real Bad * (θ * σ ^ 2) ≤ μ.real Bad * (θ * v) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 hθ0.le) measureReal_nonneg
      _ = θ * v * μ.real Bad := mul_comm _ _
      _ ≤ _ := hmk
  set E : Set Ω := {x | |W x| ≤ z * √(V x)} with hE
  let F : ℝ → Set Ω := fun u => {x | W x ≤ u * s}
  have hFm : ∀ u, MeasurableSet (F u) := fun u => measurableSet_le hWm measurable_const
  have hF' : ∀ u, |μ.real (F u) - Φ u| ≤ k := hF
  have hgood : ∀ x, x ∉ Bad → (1 - θ) * s ≤ √(V x) ∧ √(V x) ≤ (1 + θ) * s := by
    intro x hx
    simp only [hBad, Set.mem_ofPred_eq, not_le] at hx
    rw [abs_lt, ← hss] at hx
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      nlinarith [hx.1, sq_nonneg s, mul_nonneg hθ0.le (sq_nonneg s)]
    · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [hx.2, sq_nonneg s, mul_nonneg hθ0.le (sq_nonneg s), mul_nonneg (sq_nonneg θ) (sq_nonneg s)]
  have hone : 1 - α = Φ z - Φ (-z) := by rw [← hzα]; exact NormalApprox.gauss_Icc hz0
  have hzθ0 : 0 ≤ z * θ := mul_nonneg hz0.le hθ0.le
  change |μ.real E - (1 - α)| ≤ 2 * k + (2 * z + 1) * θ + β
  rw [hone, abs_le]
  constructor
  ·
    have hsub : F (z * (1 - θ)) ⊆ F (-(z * (1 - θ))) ∪ (E ∪ Bad) := by
      intro x hx
      by_cases h1 : x ∈ F (-(z * (1 - θ)))
      · exact Or.inl h1
      · refine Or.inr ?_
        by_cases h2 : x ∈ Bad
        · exact Or.inr h2
        · refine Or.inl ?_
          have h3 := (hgood x h2).1
          simp only [F, Set.mem_ofPred_eq, not_le] at h1 hx
          simp only [hE, Set.mem_ofPred_eq]
          have h4 : z * ((1 - θ) * s) ≤ z * √(V x) := mul_le_mul_of_nonneg_left h3 hz0.le
          rw [abs_le]
          constructor <;> nlinarith
    have h1 : μ.real (F (z * (1 - θ))) ≤ μ.real (F (-(z * (1 - θ)))) + (μ.real E + μ.real Bad) :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_union_le _ _)))
    have h2 := abs_le.mp (hF' (z * (1 - θ)))
    have h3 := abs_le.mp (hF' (-(z * (1 - θ))))
    have h4 := hlip (z * (1 - θ)) z
    rw [show z * (1 - θ) - z = -(z * θ) by ring, abs_neg, abs_of_nonneg hzθ0] at h4
    have h5 := hlip (-(z * (1 - θ))) (-z)
    rw [show -(z * (1 - θ)) - -z = z * θ by ring, abs_of_nonneg hzθ0] at h5
    have h4' := abs_le.mp h4
    have h5' := abs_le.mp h5
    linarith [h2.1, h3.2, h4'.1, h5'.2]
  ·
    set w := -(z * (1 + θ)) - θ with hw
    have hsub : (E \ Bad) ∪ F w ⊆ F (z * (1 + θ)) := by
      rintro x (⟨h1, h2⟩ | h1)
      · have h3 := (hgood x h2).2
        simp only [hE, Set.mem_ofPred_eq] at h1
        simp only [F, Set.mem_ofPred_eq]
        have h4 : z * √(V x) ≤ z * ((1 + θ) * s) := mul_le_mul_of_nonneg_left h3 hz0.le
        have h5 := (abs_le.mp h1).2
        nlinarith
      · simp only [F, Set.mem_ofPred_eq] at h1 ⊢
        have h6 : w * s ≤ z * (1 + θ) * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs0.le
          have : 0 ≤ z * (1 + θ) := by positivity
          rw [hw]; linarith
        linarith
    have hdisj : Disjoint (E \ Bad) (F w) := by
      rw [Set.disjoint_left]
      rintro x ⟨h1, h2⟩ h7
      have h3 := (hgood x h2).2
      simp only [hE, Set.mem_ofPred_eq] at h1
      simp only [F, Set.mem_ofPred_eq] at h7
      have h4 : z * √(V x) ≤ z * ((1 + θ) * s) := mul_le_mul_of_nonneg_left h3 hz0.le
      have h5 := (abs_le.mp h1).1
      have h8 : w * s = -(z * ((1 + θ) * s)) - θ * s := by rw [hw]; ring
      have h9 : 0 < θ * s := by positivity
      linarith
    have h1 : μ.real (E \ Bad) + μ.real (F w) ≤ μ.real (F (z * (1 + θ))) := by
      rw [← measureReal_union hdisj (hFm w)]
      exact measureReal_mono hsub
    have h1' : μ.real E ≤ μ.real (E \ Bad) + μ.real Bad := by
      refine (measureReal_mono (?_ : E ⊆ (E \ Bad) ∪ Bad)).trans (measureReal_union_le _ _)
      intro x hx
      by_cases h2 : x ∈ Bad
      · exact Or.inr h2
      · exact Or.inl ⟨hx, h2⟩
    have h2 := abs_le.mp (hF' (z * (1 + θ)))
    have h3 := abs_le.mp (hF' w)
    have h4 := hlip (z * (1 + θ)) z
    rw [show z * (1 + θ) - z = z * θ by ring, abs_of_nonneg hzθ0] at h4
    have h5 := hlip w (-z)
    rw [show w - -z = -(z * θ + θ) by rw [hw]; ring, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ z * θ + θ)] at h5
    have h4' := abs_le.mp h4
    have h5' := abs_le.mp h5
    linarith [h2.2, h3.1, h4'.2, h5'.1]

end CVNet
