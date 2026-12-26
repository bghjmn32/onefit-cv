import CVNet.Unbounded.Defs
/-! # An abstract lemma on coverage -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem cover_abs {z α : ℝ} (hz : IsTwoSided z α) (σ : ℝ) (hσ : 0 < σ) (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ) (v : ℝ), Measurable W → σ ^ 2 ≤ v →
      (∀ u : ℝ, |μ.real {x | W x ≤ u * √v} - (gaussianReal 0 1).real (Set.Iic u)| ≤ η / 8) →
        ∀ V : Ω → ℝ, Integrable V μ →
          |μ.real {x | |W x| ≤ z * √(V x)} - (1 - α)| ≤ η + (∫ x, |V x - v| ∂μ) / δ := by
  obtain ⟨hz0, hzα⟩ := hz
  set Φ : ℝ → ℝ := fun u => (gaussianReal 0 1).real (Set.Iic u) with hΦ
  have hcont : Continuous Φ := NormalApprox.gauss_cdf_continuous
  have hη8 : 0 < η / 8 := by positivity
  obtain ⟨ρ₁, hρ₁, hc1⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := z)) (η / 8) hη8
  obtain ⟨ρ₂, hρ₂, hc2⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := -z)) (η / 8) hη8
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  have hcz : ∀ y, |y - z| < ρ → |Φ y - Φ z| ≤ η / 8 := fun y hy =>
    (hc1 (lt_of_lt_of_le hy (min_le_left _ _))).le
  have hcmz : ∀ y, |y - -z| < ρ → |Φ y - Φ (-z)| ≤ η / 8 := fun y hy =>
    (hc2 (lt_of_lt_of_le hy (min_le_right _ _))).le
  set θ := min (1 / 2) (ρ / (4 * z)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθz : z * θ ≤ ρ / 4 := by
    have h1 : θ ≤ ρ / (4 * z) := min_le_right _ _
    calc z * θ ≤ z * (ρ / (4 * z)) := mul_le_mul_of_nonneg_left h1 hz0.le
      _ = ρ / 4 := by field_simp
  have hθσ : 0 < θ * σ ^ 2 := by positivity
  refine ⟨θ * σ ^ 2, hθσ, ?_⟩
  intro Ω _ μ _ W v hWm hs2 hF V hVint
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
  have hF' : ∀ u, |μ.real (F u) - Φ u| ≤ η / 8 := hF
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
  change |μ.real E - (1 - α)| ≤ η + β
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
    have h4 := abs_le.mp (hcz (z * (1 - θ)) (by
      have : z * (1 - θ) - z = -(z * θ) := by ring
      rw [this, abs_neg, abs_of_nonneg hzθ0]; linarith))
    have h5 := abs_le.mp (hcmz (-(z * (1 - θ))) (by
      have : -(z * (1 - θ)) - -z = z * θ := by ring
      rw [this, abs_of_nonneg hzθ0]; linarith))
    linarith [h2.1, h3.2, h4.1, h5.2]
  ·
    set w := -(z * (1 + θ)) - ρ / 4 with hw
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
      have h8 : w * s = -(z * ((1 + θ) * s)) - ρ / 4 * s := by rw [hw]; ring
      have h9 : 0 < ρ / 4 * s := by positivity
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
    have h4 := abs_le.mp (hcz (z * (1 + θ)) (by
      have : z * (1 + θ) - z = z * θ := by ring
      rw [this, abs_of_nonneg hzθ0]; linarith))
    have h5 := abs_le.mp (hcmz w (by
      have : w - -z = -(z * θ + ρ / 4) := by rw [hw]; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]; linarith))
    linarith [h2.2, h3.1, h4.2, h5.1]

end CVNet
