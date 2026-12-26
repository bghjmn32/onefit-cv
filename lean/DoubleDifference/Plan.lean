import Mathlib
/-! # Balanced plans

`f r i` is the fold of the row `i` in round `r`. A plan is balanced if each two folds of two different rounds have exactly `a` rows in
common. Then all sizes that matter are fixed: folds, training sets, shared training rows. -/

open Finset

namespace DoubleDifference

section Plan
variable {K R a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows on which the model of fold `k` in round `r` is trained. -/
def tr (f : Fin R → ι → Fin K) (r : Fin R) (k : Fin K) : Finset ι := univ.filter fun j => f r j ≠ k

/-- The rows on which this model is tested. -/
def te (f : Fin R → ι → Fin K) (r : Fin R) (k : Fin K) : Finset ι := univ.filter fun j => f r j = k

/-- The rows that are tested by the fold `k` in round `r` and by the fold `l` in round `s`. -/
def cell (f : Fin R → ι → Fin K) (r s : Fin R) (k l : Fin K) : Finset ι := univ.filter fun j => f r j = k ∧ f s j = l

/-- Each two folds of two different rounds have `a` rows in common. -/
def Balanced (f : Fin R → ι → Fin K) (a : ℕ) : Prop := ∀ r s, r ≠ s → ∀ k l, (cell f r s k l).card = a

variable {f : Fin R → ι → Fin K} {r s : Fin R} {k l : Fin K} {i j : ι}

omit [DecidableEq ι] in
lemma mem_tr : j ∈ tr f r k ↔ f r j ≠ k := by unfold tr; simp
omit [DecidableEq ι] in
lemma mem_te : j ∈ te f r k ↔ f r j = k := by unfold te; simp
omit [DecidableEq ι] in
lemma mem_cell : j ∈ cell f r s k l ↔ f r j = k ∧ f s j = l := by unfold cell; simp
omit [DecidableEq ι] in
lemma notMem_tr : i ∉ tr f r (f r i) := fun h => mem_tr.1 h rfl

omit [DecidableEq ι] in
lemma Balanced.te_card (h : Balanced f a) (hR : 2 ≤ R) (r : Fin R) (k : Fin K) : (te f r k).card = K * a := by
  have : Nontrivial (Fin R) := Fin.nontrivial_iff_two_le.2 hR
  obtain ⟨s, hs⟩ := exists_ne r
  rw [Finset.card_eq_sum_card_fiberwise (f := f s) (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _),
    Finset.sum_congr rfl fun l _ => show ((te f r k).filter fun i => f s i = l).card = a by
      rw [← h r s hs.symm k l]; congr 1; ext i; simp [mem_te, mem_cell], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma tr_eq (f : Fin R → ι → Fin K) (r : Fin R) (k : Fin K) : tr f r k = (te f r k)ᶜ := by ext i; simp [mem_tr, mem_te]

omit [DecidableEq ι] in
lemma Balanced.card_rows (h : Balanced f a) (hR : 2 ≤ R) : Fintype.card ι = K * (K * a) := by
  let r : Fin R := ⟨0, by omega⟩
  have e : ∀ k ∈ (univ : Finset (Fin K)), (univ.filter fun i => f r i = k).card = K * a := fun k _ => h.te_card hR r k
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f r) (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _),
    Finset.sum_congr rfl e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma Balanced.tr_card (h : Balanced f a) (hR : 2 ≤ R) (r : Fin R) (k : Fin K) : (tr f r k).card = (K - 1) * (K * a) := by
  rw [tr_eq, Finset.card_compl, h.card_rows hR, h.te_card hR, Nat.sub_mul, one_mul]

lemma Balanced.shared (h : Balanced f a) (hR : 2 ≤ R) (hrs : r ≠ s) (k l : Fin K) :
    (tr f r k ∩ tr f s l).card = (K - 1) * (K * a) - (K * a - a) := by
  have e1 : tr f r k ∩ tr f s l = tr f r k \ (te f s l \ cell f r s k l) := by
    ext i; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_tr, mem_te, mem_cell]; tauto
  have s1 : te f s l \ cell f r s k l ⊆ tr f r k := fun i hi => by
    simp only [Finset.mem_sdiff, mem_te, mem_cell] at hi; exact mem_tr.2 fun e => hi.2 ⟨e, hi.1⟩
  have s2 : cell f r s k l ⊆ te f s l := fun i hi => mem_te.2 (mem_cell.1 hi).2
  rw [e1, Finset.card_sdiff_of_subset s1, Finset.card_sdiff_of_subset s2, h.tr_card hR, h.te_card hR, h r s hrs]

lemma Balanced.shared_own (h : Balanced f a) (hR : 2 ≤ R) (hkl : k ≠ l) : (tr f r k ∩ tr f r l).card = (K - 2) * (K * a) := by
  have e1 : tr f r k ∩ tr f r l = tr f r k \ te f r l := by
    ext i; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_tr, mem_te]
  have s1 : te f r l ⊆ tr f r k := fun i hi => mem_tr.2 fun e => hkl (e.symm.trans (mem_te.1 hi))
  rw [e1, Finset.card_sdiff_of_subset s1, h.tr_card hR, h.te_card hR, ← Nat.sub_one_mul]
  congr 1

/-- The number of shared rows as a real number: `n (1 - 1 / K)²`. -/
lemma shared_cast (hK : 1 ≤ K) : (((K - 1) * (K * a) - (K * a - a) : ℕ) : ℝ) = (K : ℝ) * (K * a) * (1 - 1 / K) ^ 2 := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have e : (k + 1 - 1) * ((k + 1) * a) - ((k + 1) * a - a) = k * k * a := by
    have e1 : (k + 1) * a - a = k * a := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    have e2 : (k + 1 - 1) * ((k + 1) * a) = k * k * a + k * a := by rw [Nat.add_sub_cancel]; ring
    rw [e1, e2, Nat.add_sub_cancel]
  rw [e]
  push_cast at hK0 ⊢
  field_simp
  ring

lemma shared_cast_n (hK : 1 ≤ K) {n : ℝ} (hn : n = K * (K * a)) :
    (((K - 1) * (K * a) - (K * a - a) : ℕ) : ℝ) = n * (1 - 1 / K) ^ 2 := by rw [shared_cast hK, hn]

end Plan

end DoubleDifference
