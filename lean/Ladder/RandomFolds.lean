import Ladder.AnyDefs
/-! # Random assignment to folds

The learning procedures of `KFold` use fixed folds: fold `k` consists of the rows `(k, 1), …, (k, b)`. This loses no generality when the
assignment is drawn independently of the data: after the rows have been arranged by the assignment, the data are again independent and
identically distributed, and still independent of the external randomness, the assignment included. -/
open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder

section
variable {Z R ι : Type*} [MeasurableSpace Z] [MeasurableSpace R] [Fintype ι]

/-- Arranging the rows by a permutation that depends on the external randomness is measurable. -/
lemma measurable_arrange {σ : R → Equiv.Perm ι} (hσ : ∀ τ, MeasurableSet {ω | σ ω = τ}) :
    Measurable fun q : R × (ι → Z) => fun i => q.2 (σ q.1 i) := by
  classical
  refine Measurable.of_eval fun i S hS => ?_
  have e : (fun q : R × (ι → Z) => q.2 (σ q.1 i)) ⁻¹' S = ⋃ τ : Equiv.Perm ι, {ω | σ ω = τ} ×ˢ ((fun x : ι → Z => x (τ i)) ⁻¹' S) := by
    ext ⟨ω, x⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod]
    constructor
    · intro h; exact ⟨σ ω, rfl, h⟩
    · rintro ⟨τ, h1, h2⟩
      have h1' : σ ω = τ := h1
      rw [h1']; exact h2
  rw [e]
  exact MeasurableSet.iUnion fun τ => (hσ τ).prod (measurable_pi_apply (τ i) hS)

/-- A fixed permutation of the rows keeps the law of independent, identically distributed rows. -/
lemma mp_arrange (P : Measure Z) [IsProbabilityMeasure P] (τ : Equiv.Perm ι) :
    MeasurePreserving (fun (x : ι → Z) i => x (τ i)) (Measure.pi fun _ : ι => P) (Measure.pi fun _ : ι => P) := by
  have hm : Measurable fun (x : ι → Z) i => x (τ i) := Measurable.of_eval fun i => measurable_pi_apply (τ i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun (x : ι → Z) i => x (τ i)) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => s (τ.symm i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
    constructor
    · intro h i; have := h (τ.symm i); rwa [Equiv.apply_symm_apply] at this
    · intro h i; have := h (τ i); rwa [Equiv.symm_apply_apply] at this
  rw [e, Measure.pi_pi]
  exact Equiv.prod_comp τ.symm fun i => P (s i)

/-- **Random folds are covered.** `ν` is the law of everything that is independent of the data: seeds, the order in which the rows are fed,
and the assignment `σ` of rows to places. The pair (rows arranged by `σ`, external randomness) has the same law as (rows, external
randomness): independent, identically distributed rows, independent of the external randomness. -/
theorem random_folds (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure R) [IsProbabilityMeasure ν] {σ : R → Equiv.Perm ι}
    (hσ : ∀ τ, MeasurableSet {ω | σ ω = τ}) :
    MeasurePreserving (fun q : (ι → Z) × R => (fun i => q.1 (σ q.2 i), q.2)) ((Measure.pi fun _ : ι => P).prod ν)
      ((Measure.pi fun _ : ι => P).prod ν) := by
  have h1 : MeasurePreserving (fun q : R × (ι → Z) => (q.1, fun i => q.2 (σ q.1 i))) (ν.prod (Measure.pi fun _ : ι => P))
      (ν.prod (Measure.pi fun _ : ι => P)) :=
    (MeasurePreserving.id ν).skew_product (g := fun ω (x : ι → Z) i => x (σ ω i)) (measurable_arrange hσ)
      (Filter.Eventually.of_forall fun ω => (mp_arrange P (σ ω)).map_eq)
  have h2 := (Measure.measurePreserving_swap (μ := ν) (ν := Measure.pi fun _ : ι => P)).comp
    (h1.comp (Measure.measurePreserving_swap (μ := Measure.pi fun _ : ι => P) (ν := ν)))
  exact h2

end
end Ladder
