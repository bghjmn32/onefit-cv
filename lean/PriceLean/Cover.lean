import PriceLean.Dev
import PriceLean.Limit
/-! # Law of the error, coverage of symmetric intervals, the two-point method -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z}

lemma err_near [IsProbabilityMeasure P] (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) {v : ℝ≥0} {ε : ℝ}
    (h : TVLe (devErrLaw K b ℓ P) (((tableLaw K b ℓ P).map dev).prod (gaussianReal 0 v)) ε) :
    TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x) (gaussianReal 0 v) ε := by
  have h1 := h.map measurable_snd
  have pT : IsProbabilityMeasure (tableLaw K b ℓ P) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((tableLaw K b ℓ P).map dev) :=
    (Measure.isProbabilityMeasure_map_iff measurable_dev.aemeasurable).2 pT
  have mJ : Measurable fun x : Pt K b → Z => (dev (lossTable ℓ x), Rhat (lossTable ℓ x) - Rbar ℓ P x) :=
    (measurable_dev.comp hℓ).prodMk ((measurable_Rhat.comp hℓ).sub hR)
  have e1 : (devErrLaw K b ℓ P).map Prod.snd
      = (sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x := by
    unfold devErrLaw; rw [Measure.map_map measurable_snd mJ]; rfl
  have e2 : (((tableLaw K b ℓ P).map dev).prod (gaussianReal 0 v)).map Prod.snd = gaussianReal 0 v := by
    simp
  rwa [e1, e2] at h1

theorem cover_of_err_near [IsProbabilityMeasure P] (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) {v : ℝ≥0} (hv : v ≠ 0) {α ε w : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hw : √v * zq (α / 2) ≤ w)
    (h : TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x) (gaussianReal 0 v) ε) :
    1 - α - ε ≤ (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ w} := by
  have mE : Measurable fun x : Pt K b → Z => Rhat (lossTable ℓ x) - Rbar ℓ P x :=
    (measurable_Rhat.comp hℓ).sub hR
  set r := √(v : ℝ) * zq (α / 2)
  have hS : MeasurableSet (Icc (-r) r) := measurableSet_Icc
  have h1 := (abs_le.1 (h _ hS)).1
  rw [map_measureReal_apply mE hS] at h1
  have hm := gauss_central_mass hv (q := α / 2) (by linarith) (by linarith)
  have hm' : (gaussianReal 0 v).real (Icc (-r) r) = 1 - α := by
    rw [measureReal_def, hm, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [hm'] at h1
  have sub : (fun x : Pt K b → Z => Rhat (lossTable ℓ x) - Rbar ℓ P x) ⁻¹' (Icc (-r) r)
      ⊆ {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ w} := fun x hx =>
    (abs_le.2 ⟨hx.1, hx.2⟩).trans hw
  have h2 := measureReal_mono (μ := sampleLaw K b P) sub
  linarith

theorem two_point_floor {P₀ P₁ : Measure Z} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) {ε : ℝ}
    (hT : TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) ε) {𝒰 : Type*} [MeasurableSpace 𝒰]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {est : (Pt K b → ℝ) × 𝒰 → ℝ} (hest : Measurable est)
    {t₀ t₁ r : ℝ} (hr : t₀ + 2 * r ≤ t₁) :
    (1 - ε) / 2 ≤ ((sampleLaw K b P₀).prod ν).real {q | r ≤ |est (lossTable ℓ q.1, q.2) - t₀|} ∨
    (1 - ε) / 2 ≤ ((sampleLaw K b P₁).prod ν).real {q | r ≤ |est (lossTable ℓ q.1, q.2) - t₁|} := by
  have pT : ∀ (P : Measure Z) [IsProbabilityMeasure P], IsProbabilityMeasure (tableLaw K b ℓ P) :=
    fun P _ => (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  have := pT P₀; have := pT P₁
  have e : ∀ (P : Measure Z) [IsProbabilityMeasure P] (S : Set ((Pt K b → ℝ) × 𝒰)), MeasurableSet S →
      ((sampleLaw K b P).prod ν).real {q | (lossTable ℓ q.1, q.2) ∈ S}
        = ((tableLaw K b ℓ P).prod ν).real S := fun P _ S hS => by
    have h1 := Measure.map_prod_map (sampleLaw K b P) ν hℓ measurable_id
    rw [Measure.map_id] at h1
    unfold tableLaw
    rw [h1, map_measureReal_apply (hℓ.prodMap measurable_id) hS]; rfl
  set S₀ : Set ((Pt K b → ℝ) × 𝒰) := {y | r ≤ |est y - t₀|} with hS₀
  set S₁ : Set ((Pt K b → ℝ) × 𝒰) := {y | r ≤ |est y - t₁|} with hS₁
  have m₀ : MeasurableSet S₀ := measurableSet_le measurable_const (hest.sub_const _).abs
  have m₁ : MeasurableSet S₁ := measurableSet_le measurable_const (hest.sub_const _).abs
  have cover : S₀ ∪ S₁ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_contra hy
    simp only [hS₀, hS₁, mem_union, mem_ofPred_eq, not_or, not_le] at hy
    have h1 := (abs_lt.1 hy.1).2
    have h2 := (abs_lt.1 hy.2).1
    linarith
  have h1 : 1 ≤ ((tableLaw K b ℓ P₀).prod ν).real S₀ + ((tableLaw K b ℓ P₀).prod ν).real S₁ := by
    have := measureReal_union_le (μ := (tableLaw K b ℓ P₀).prod ν) S₀ S₁
    rw [cover] at this
    simpa using this
  have h2 := (abs_le.1 (hT.prod_right ν S₁ m₁)).2
  have e0 := e P₀ S₀ m₀
  have e1 := e P₁ S₁ m₁
  change ((sampleLaw K b P₀).prod ν).real {q | r ≤ |est (lossTable ℓ q.1, q.2) - t₀|} = _ at e0
  change ((sampleLaw K b P₁).prod ν).real {q | r ≤ |est (lossTable ℓ q.1, q.2) - t₁|} = _ at e1
  rw [e0, e1]
  by_contra h
  rw [not_or, not_le, not_le] at h
  linarith [h.1, h.2]

end PriceOfTable
