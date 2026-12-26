import PriceLean.TV
/-! # Total variation and independent factors -/
open MeasureTheory

namespace PubRecord
open PriceOfTable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma tv_prod_right (μ : Measure α) [IsProbabilityMeasure μ] {ν₁ ν₂ : Measure β} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {ε : ℝ} (h : TVLe ν₁ ν₂ ε) : TVLe (μ.prod ν₁) (μ.prod ν₂) ε := by
  intro S hS
  have e : ∀ ν : Measure β, ∀ [IsProbabilityMeasure ν], (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := fun ν _ => by
    rw [measureReal_def, Measure.prod_apply hS, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => measureReal_nonneg)
      ((measurable_measure_prodMk_left hS).ennreal_toReal).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => (ofReal_measureReal (measure_ne_top _ _)).symm
  have i : ∀ ν : Measure β, ∀ [IsProbabilityMeasure ν], Integrable (fun x => ν.real (Prod.mk x ⁻¹' S)) μ := fun ν _ =>
    Integrable.of_bound ((measurable_measure_prodMk_left hS).ennreal_toReal).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [e ν₁, e ν₂, ← integral_sub (i ν₁) (i ν₂)]
  refine (abs_integral_le_integral_abs).trans ?_
  have h2 : ∫ x, |ν₁.real (Prod.mk x ⁻¹' S) - ν₂.real (Prod.mk x ⁻¹' S)| ∂μ ≤ ∫ _x, ε ∂μ :=
    integral_mono ((i ν₁).sub (i ν₂)).abs (integrable_const _) fun x => h _ (measurable_prodMk_left hS)
  simpa using h2

lemma tv_prod_left {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (ν : Measure β) [IsProbabilityMeasure ν]
    {ε : ℝ} (h : TVLe μ₁ μ₂ ε) : TVLe (μ₁.prod ν) (μ₂.prod ν) ε := by
  have h1 := (tv_prod_right ν h).map measurable_swap
  rwa [Measure.prod_swap, Measure.prod_swap] at h1

end PubRecord
