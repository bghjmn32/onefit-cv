import PriceLean.Width
/-! # Total variation: mixtures and a common kernel -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

lemma tvLe_of_one_sided {α : Type*} [MeasurableSpace α] {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε : ℝ} (h : ∀ S, MeasurableSet S → P.real S ≤ Q.real S + ε) :
    TVLe P Q ε := fun S hS => by
  have h1 := h S hS
  have h2 := h Sᶜ hS.compl
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h2
  rw [abs_le]; constructor <;> linarith

theorem tvLe_mixture {𝒟 Γ α : Type*} [MeasurableSpace 𝒟] [MeasurableSpace Γ] [MeasurableSpace α]
    (μ : Measure 𝒟) [IsProbabilityMeasure μ] (ρ : Measure Γ) [IsProbabilityMeasure ρ]
    {F : 𝒟 × Γ → α} (hF : Measurable F) (ν₀ : Measure α) [IsProbabilityMeasure ν₀] {G : Set 𝒟}
    (hG : MeasurableSet G) {ε : ℝ} (hμ : μ.real Gᶜ ≤ ε)
    (h : ∀ δ ∈ G, ρ.map (fun γ => F (δ, γ)) = ν₀) : TVLe ((μ.prod ρ).map F) ν₀ ε := by
  have hP : IsProbabilityMeasure ((μ.prod ρ).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  refine tvLe_of_one_sided fun S hS => ?_
  have mA := hF hS
  have key : ((μ.prod ρ).map F) S ≤ ν₀ S + μ Gᶜ := by
    rw [Measure.map_apply hF hS, Measure.prod_apply mA]
    calc ∫⁻ δ, ρ (Prod.mk δ ⁻¹' (F ⁻¹' S)) ∂μ
        ≤ ∫⁻ δ, (ν₀ S + Gᶜ.indicator 1 δ) ∂μ := by
          refine lintegral_mono fun δ => ?_
          by_cases hδ : δ ∈ G
          · refine le_trans (le_of_eq ?_) le_self_add
            rw [← h δ hδ, Measure.map_apply (f := fun γ => F (δ, γ)) (hF.comp measurable_prodMk_left) hS]; rfl
          · refine le_trans prob_le_one (le_trans ?_ le_add_self)
            simp [hδ]
      _ = ν₀ S + μ Gᶜ := by
          rw [lintegral_add_left measurable_const, lintegral_indicator_one hG.compl]; simp
  have h2 : ((μ.prod ρ).map F).real S ≤ ν₀.real S + μ.real Gᶜ := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by simp) key
  linarith

theorem TVLe.prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (h : TVLe P Q ε) (γ : Measure β)
    [IsProbabilityMeasure γ] : TVLe (P.prod γ) (Q.prod γ) ε := by
  refine tvLe_of_one_sided fun S hS => ?_
  have key : (P.prod γ) S ≤ (Q.prod γ) S + ENNReal.ofReal ε := by
    rw [Measure.prod_apply hS, Measure.prod_apply hS]
    exact h.lintegral_le (measurable_measure_prodMk_left hS) fun _ => prob_le_one
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal h.nonneg,
    ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (by simp) key

theorem TVLe.gaussTarget {𝒯 : Type*} [MeasurableSpace 𝒯] {P Q : Measure 𝒯} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε : ℝ} (h : TVLe P Q ε) {g : 𝒯 → ℝ} (hg : Measurable g) (v : ℝ≥0) :
    TVLe (gaussTarget P g v) (gaussTarget Q g v) ε :=
  (h.prod_right (gaussianReal 0 v)).map (measurable_gaussShift hg)

end PriceOfTable
