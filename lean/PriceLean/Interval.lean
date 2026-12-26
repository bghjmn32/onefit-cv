import PriceLean.Width
/-! # The lower bound for widths of intervals -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {𝒯 𝒰 : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒰]

lemma measurableSet_band {A B : 𝒯 × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {x : (𝒯 × 𝒰) × ℝ | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1} :=
  (measurableSet_le (hA.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hB.comp measurable_fst))

lemma volume_band (a b : ℝ) : volume {r : ℝ | a ≤ r ∧ r ≤ b} = ENNReal.ofReal (b - a) :=
  Real.volume_Icc

theorem interval_width_lower_bound
    (P₀ Q : Measure 𝒯) (J : Measure (𝒯 × ℝ)) (ν : Measure 𝒰)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q] [IsProbabilityMeasure J]
    [IsProbabilityMeasure ν]
    {g : 𝒯 → ℝ} (hg : Measurable g) {v : ℝ≥0} (hv : v ≠ 0) {α ε₁ ε₂ : ℝ}
    (hT : TVLe Q P₀ ε₁) (hJ : TVLe J (gaussTarget Q g v) ε₂)
    {A B : 𝒯 × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hcov : 1 - α ≤ (J.prod ν).real
      {q : (𝒯 × ℝ) × 𝒰 | A (q.1.1, q.2) ≤ q.1.2 ∧ q.1.2 ≤ B (q.1.1, q.2)}) :
    ENNReal.ofReal (2 * √v * zq ((α + ε₁ + ε₂) / 2))
      ≤ ∫⁻ p, ENNReal.ofReal (B p - A p) ∂(P₀.prod ν) := by
  have h := width_lower_bound P₀ Q J ν hg hv (α := α) hT hJ (measurableSet_band hA hB) hcov
  refine h.trans (le_of_eq (lintegral_congr fun p => ?_))
  exact volume_band (A p) (B p)

theorem interval_width_lower_bound_real
    (P₀ Q : Measure 𝒯) (J : Measure (𝒯 × ℝ)) (ν : Measure 𝒰)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q] [IsProbabilityMeasure J]
    [IsProbabilityMeasure ν]
    {g : 𝒯 → ℝ} (hg : Measurable g) {v : ℝ≥0} (hv : v ≠ 0) {α ε₁ ε₂ : ℝ}
    (hT : TVLe Q P₀ ε₁) (hJ : TVLe J (gaussTarget Q g v) ε₂)
    {A B : 𝒯 × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B) (hAB : ∀ p, A p ≤ B p)
    (hint : Integrable (fun p => B p - A p) (P₀.prod ν))
    (hcov : 1 - α ≤ (J.prod ν).real
      {q : (𝒯 × ℝ) × 𝒰 | A (q.1.1, q.2) ≤ q.1.2 ∧ q.1.2 ≤ B (q.1.1, q.2)}) :
    2 * √v * zq ((α + ε₁ + ε₂) / 2) ≤ ∫ p, (B p - A p) ∂(P₀.prod ν) := by
  have h := interval_width_lower_bound P₀ Q J ν hg hv hT hJ hA hB hcov
  have h0 : ∀ p, 0 ≤ B p - A p := fun p => sub_nonneg.2 (hAB p)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0)).1 h

end PriceOfTable
