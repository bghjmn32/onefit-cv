import CVNet.NetDef
/-! # Gaussian features are sub-Gaussian in every direction -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace CVNet

theorem nd_lintegral_exp_sq_gaussian (v : ℝ≥0) (hv : (v : ℝ) ≤ 1) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (t ^ 2 / 4)) ∂gaussianReal 0 v ≤ 2 := by
  by_cases h0 : v = 0
  · subst h0
    rw [gaussianReal_zero_var, lintegral_dirac]
    simp
  · have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
    have hm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (t ^ 2 / 4)) := by fun_prop
    rw [gaussianReal_of_var_ne_zero _ h0, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 / (2 * v) - 1 / 4 := ⟨_, rfl⟩
    have hB2 : 2 * (v : ℝ) * B = 1 - v / 2 := by rw [hB]; field_simp; ring
    have hBpos : 0 < B := by
      by_contra hneg
      have : 2 * (v : ℝ) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
      linarith
    have he : ∀ t : ℝ, (gaussianPDF 0 v * fun t => ENNReal.ofReal (Real.exp (t ^ 2 / 4))) t
        = ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ * Real.exp (-B * t ^ 2)) := by
      intro t
      rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, mul_assoc,
        ← Real.exp_add]
      congr 3
      rw [hB]; field_simp; ring
    simp only [he]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hBpos).const_mul _)
      (ae_of_all _ fun t => by positivity), integral_const_mul, integral_gaussian,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi := Real.pi_pos
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have h1 : (2 * Real.pi * (v : ℝ))⁻¹ * (Real.pi / B) = 1 / (2 * v * B) := by field_simp
    rw [h1, hB2, div_le_iff₀ (by linarith)]
    linarith

section
variable (d : ℕ)

/-- Scaled standard Gaussian features: `d` coordinates of variance `r²` each. -/
noncomputable def gaussFeat (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map fun x => r • x

instance (r : ℝ) : IsProbabilityMeasure (gaussFeat d r) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem nd_gaussFeat_subG {C₁ : ℝ} (hC₁ : 0 < C₁) (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((inner ℝ x u) ^ 2 / C₁ ^ 2)) ∂gaussFeat d (C₁ / 2) ≤ 2 := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp ((inner ℝ x u) ^ 2 / C₁ ^ 2)) := by
    fun_prop
  have hf : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (t ^ 2 / 4)) := by fun_prop
  unfold gaussFeat
  rw [lintegral_map hm (by fun_prop)]
  obtain ⟨L, hL⟩ : ∃ L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)), L = innerSL ℝ u := ⟨_, rfl⟩
  have h1 : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp ((inner ℝ ((C₁ / 2) • x) u) ^ 2 / C₁ ^ 2)) = ENNReal.ofReal (Real.exp ((L x) ^ 2 / 4)) := by
    intro x
    have h2 : (inner ℝ ((C₁ / 2) • x) u : ℝ) = C₁ / 2 * L x := by
      rw [real_inner_smul_left, real_inner_comm, hL]; rfl
    rw [h2]
    congr 2
    field_simp
    ring
  simp only [h1]
  have h3 := lintegral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) hf L.continuous.measurable
  rw [← h3, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  refine nd_lintegral_exp_sq_gaussian _ ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _), hL, innerSL_apply_norm]
  exact pow_le_one₀ (norm_nonneg u) hu

end
end CVNet
