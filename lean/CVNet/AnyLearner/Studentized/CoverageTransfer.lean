import CVNet.AnyLearner.Studentized.InverseRoot
import CVNet.Unbounded.CoverRate
/-! # From the distribution function of the studentized sum to the coverage of the interval -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

section
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- Two-sided probabilities of a statistic whose distribution function is within `d` of `Φ`. -/
theorem two_sided_le {W : X → ℝ} (hW : Measurable W) {d : ℝ}
    (hd : ∀ u : ℝ, |ν.real {x | W x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)| ≤ d) {z α : ℝ} (hz : IsTwoSided z α) :
    |ν.real {x | |W x| ≤ z} - (1 - α)| ≤ 2 * d := by
  obtain ⟨hz0, hzα⟩ := hz
  have hone : 1 - α = (gaussianReal 0 1).real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic (-z)) := by
    rw [← hzα]; exact NormalApprox.gauss_Icc hz0
  have hm : ∀ u : ℝ, MeasurableSet {x | W x ≤ u} := fun u => measurableSet_le hW measurable_const
  rw [hone, abs_le]
  constructor
  · have hsub : {x | W x ≤ z} ⊆ {x | |W x| ≤ z} ∪ {x | W x ≤ -z} := fun x hx => by
      rcases le_total (W x) (-z) with h | h
      · exact Or.inr h
      · exact Or.inl (abs_le.mpr ⟨h, hx⟩)
    have h1 := (measureReal_mono hsub (μ := ν)).trans (measureReal_union_le _ _)
    have h2 := (abs_le.mp (hd z)).1
    have h3 := (abs_le.mp (hd (-z))).2
    linarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hsub : {x | |W x| ≤ z} ∪ {x | W x ≤ -z - η} ⊆ {x | W x ≤ z} := by
      rintro x (hx | hx)
      · have h1 : |W x| ≤ z := hx
        exact (abs_le.mp h1).2
      · have h1 : W x ≤ -z - η := hx
        show W x ≤ z
        linarith
    have hdisj : Disjoint {x | |W x| ≤ z} {x | W x ≤ -z - η} := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have h0 : |W x| ≤ z := hx
      have h1 := (abs_le.mp h0).1
      have h2 : W x ≤ -z - η := hx'
      linarith
    have h1 : ν.real {x | |W x| ≤ z} + ν.real {x | W x ≤ -z - η} ≤ ν.real {x | W x ≤ z} := by
      rw [← measureReal_union hdisj (hm _)]; exact measureReal_mono hsub
    have h2 := (abs_le.mp (hd z)).2
    have h3 := (abs_le.mp (hd (-z - η))).1
    have h4 := Stein.gauss_lip (by linarith : -z - η ≤ -z)
    linarith

/-- The interval `|F| ≤ z √v` and the studentized statistic with the factor bounded away from
zero agree when `v ≥ c / 2`. -/
theorem coverage_transfer {F v : X → ℝ} (hF : Measurable F) (hv : Measurable v) {c d : ℝ} (hc : 0 < c)
    (hd : ∀ u : ℝ, |ν.real {x | F x * invRoot c (v x) ≤ u} - (gaussianReal 0 1).real (Set.Iic u)| ≤ d)
    {z α : ℝ} (hz : IsTwoSided z α) :
    |ν.real {x | |F x| ≤ z * √(v x)} - (1 - α)| ≤ 2 * d + ν.real {x | v x < c / 2} := by
  have hγm : Measurable (invRoot c) := by unfold invRoot; fun_prop
  have h1 : |ν.real {x | |F x * invRoot c (v x)| ≤ z} - (1 - α)| ≤ 2 * d :=
    two_sided_le ν (W := fun x => F x * invRoot c (v x)) (hF.mul (hγm.comp hv)) hd hz
  have hiff : ∀ x, x ∉ {x | v x < c / 2} → (|F x| ≤ z * √(v x) ↔ |F x * invRoot c (v x)| ≤ z) := by
    intro x hx
    have h2 : c / 2 ≤ v x := not_lt.mp hx
    have h3 : 0 < √(v x) := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) h2)
    unfold invRoot
    rw [max_eq_left h2, abs_mul, abs_of_pos (inv_pos.mpr h3), ← div_eq_mul_inv, div_le_iff₀ h3]
  have a1 : ν.real {x | |F x| ≤ z * √(v x)} ≤ ν.real {x | |F x * invRoot c (v x)| ≤ z} + ν.real {x | v x < c / 2} := by
    refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
    by_cases h : x ∈ {x | v x < c / 2}
    · exact Or.inr h
    · exact Or.inl ((hiff x h).mp hx)
  have a2 : ν.real {x | |F x * invRoot c (v x)| ≤ z} ≤ ν.real {x | |F x| ≤ z * √(v x)} + ν.real {x | v x < c / 2} := by
    refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
    by_cases h : x ∈ {x | v x < c / 2}
    · exact Or.inr h
    · exact Or.inl ((hiff x h).mpr hx)
  have h2 := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

end

end CVNet.AnyLearner
