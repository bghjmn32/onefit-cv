import NetPrice.Gs
/-! # Mixtures whose components are mostly close -/

open MeasureTheory ProbabilityTheory
open PriceOfTable (TVLe)
open NetPrice (tvLe_one tvLe_kernel)
open scoped ENNReal NNReal

namespace Secret

/-- Two mixtures whose components are close outside an unlikely set of mixing values are close. -/
theorem tvLe_mix {A B B' C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace B'] [MeasurableSpace C]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure B) [IsProbabilityMeasure ρ] (ρ' : Measure B') [IsProbabilityMeasure ρ']
    {F : A × B → C} {F' : A × B' → C} (hF : Measurable F) (hF' : Measurable F') {G : Set A} (mG : MeasurableSet G) {a p : ℝ}
    (ha : 0 ≤ a) (hG : μ.real Gᶜ ≤ p) (h : ∀ x ∈ G, TVLe (ρ.map fun b => F (x, b)) (ρ'.map fun b => F' (x, b)) a) :
    TVLe ((μ.prod ρ).map F) ((μ.prod ρ').map F') (a + p) := by
  have he : Integrable (fun x => a + Gᶜ.indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const a).add ((integrable_const (1 : ℝ)).indicator mG.compl)
  refine (tvLe_kernel μ ρ ρ' hF hF' he fun x => ?_).mono ?_
  · by_cases hx : x ∈ G
    · refine (h x hx).mono ?_
      rw [Set.indicator_of_notMem (show x ∉ Gᶜ from fun h' => h' hx), add_zero]
    · have m1 : Measurable fun b => F (x, b) := hF.comp measurable_prodMk_left
      have m2 : Measurable fun b => F' (x, b) := hF'.comp measurable_prodMk_left
      have i1 : IsProbabilityMeasure (ρ.map fun b => F (x, b)) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
      have i2 : IsProbabilityMeasure (ρ'.map fun b => F' (x, b)) := (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
      refine (tvLe_one _ _).mono ?_
      rw [Set.indicator_of_mem (show x ∈ Gᶜ from hx)]
      linarith
  · rw [integral_add (integrable_const a) ((integrable_const (1 : ℝ)).indicator mG.compl), integral_const, probReal_univ, one_smul,
      integral_indicator mG.compl, setIntegral_const, smul_eq_mul, mul_one]
    linarith

end Secret
