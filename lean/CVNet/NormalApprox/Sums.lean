import CVNet.NormalApprox.Defs
/-! # Sums over kept points -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.NormalApprox
universe u
open CVArray

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

lemma condVar_same (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (j : Pt K b) (h : j.1 = k) :
    A.condVar P x k (insert j B) = A.condVar P x k B := by
  have h1 : A.φ x k (insert j B) = A.φ x k B := by
    refine A.reads k _ _ x x (fun p hp => ?_) (fun _ _ _ => rfl)
    rw [mem_insert]
    constructor
    · rintro (h2 | h2)
      · exact absurd (h2 ▸ h) hp
      · exact h2
    · exact Or.inr
  unfold CVArray.condVar CVArray.risk
  rw [h1]

lemma sum_filter_const_le (s : Finset (Pt K b)) {c : ℝ} (hc : 0 ≤ c) :
    ∑ _j ∈ s, c ≤ ((K : ℝ) * b) * c := by
  rw [Finset.sum_const, nsmul_eq_mul, ← card_pt (K := K) (b := b)]
  refine mul_le_mul_of_nonneg_right ?_ hc
  exact_mod_cast Finset.card_le_univ s

lemma sum_erase_eq (j : Pt K b) {F : Pt K b → ℝ} (hF : ∀ j', j' ≠ j → j'.1 = j.1 → F j' = 0) :
    ∑ j' ∈ univ.erase j, F j' = ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1), F j' := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j' hj'
    simp only [mem_filter, mem_univ, true_and] at hj'
    simp only [mem_erase, mem_univ, and_true]
    rintro rfl; exact hj' rfl
  · intro j' hj1 hj2
    simp only [mem_filter, mem_univ, true_and, not_not] at hj2
    exact hF j' (Finset.ne_of_mem_erase hj1) hj2

end

end CVNet.NormalApprox
