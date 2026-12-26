import NoSignal.Stab

/-! Walsh expansion on the sign cube. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- product of the signs in `B` -/
noncomputable def chi (B : Finset ι) (s : ι → Bool) : ℝ := ∏ l ∈ B, sg (s l)
/-- Walsh coefficient -/
noncomputable def wal (f : (ι → Bool) → ℝ) (B : Finset ι) : ℝ := avg (fun s => f s * chi B s)

lemma sum_chi_mul (s s' : ι → Bool) :
    ∑ B : Finset ι, chi B s * chi B s' = if s = s' then 2 ^ Fintype.card ι else 0 := by
  have h1 : ∑ B : Finset ι, chi B s * chi B s' = ∏ l, (1 + sg (s l) * sg (s' l)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine sum_congr rfl fun B _ => ?_
    unfold chi; rw [prod_mul_distrib]
  rw [h1]
  split_ifs with h
  · subst h
    simp only [sg_mul_self]
    rw [prod_const, card_univ]; norm_num
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ l) ?_
    cases h1 : s l <;> cases h2 : s' l <;> simp_all

lemma parseval (f g : (ι → Bool) → ℝ) :
    ∑ B : Finset ι, wal f B * wal g B = avg (fun s => f s * g s) := by
  have hN := two_pow_card_pos (ι := ι)
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have h1 : ∀ B, wal f B * wal g B =
      (∑ s, ∑ s', f s * g s' * (chi B s * chi B s')) / (N * N) := by
    intro B
    unfold wal avg
    rw [div_mul_div_comm, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
  simp_rw [h1]
  rw [← sum_div, sum_comm]
  have h2 : ∀ s, ∑ B : Finset ι, ∑ s', f s * g s' * (chi B s * chi B s') = f s * g s * N := by
    intro s
    rw [sum_comm]
    simp_rw [← mul_sum, sum_chi_mul]
    simp [hNdef]
  simp_rw [h2]
  unfold avg
  rw [← sum_mul, ← hNdef]
  field_simp

lemma chi_update {B : Finset ι} {i : ι} (hi : i ∉ B) (s : ι → Bool) (b : Bool) :
    chi B (Function.update s i b) = chi B s := by
  unfold chi
  refine prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hi)]

lemma chi_erase {B : Finset ι} {i : ι} (hi : i ∈ B) (s : ι → Bool) :
    chi B s = sg (s i) * chi (B.erase i) s := by
  unfold chi; rw [← mul_prod_erase B _ hi]

lemma wal_eq_zero {f : (ι → Bool) → ℝ} {i : ι} (hf : ∀ s b, f (Function.update s i b) = f s)
    {B : Finset ι} (hi : i ∈ B) : wal f B = 0 := by
  unfold wal
  have e : ∀ s, f s * chi B s = sg (s i) * (f s * chi (B.erase i) s) := by
    intro s; rw [chi_erase hi]; ring
  simp_rw [e]
  refine avg_sg_mul_eq_zero i _ fun s b => ?_
  rw [hf, chi_update (by simp)]

lemma wal_sg_mul_mem (f : (ι → Bool) → ℝ) {i : ι} {B : Finset ι} (hi : i ∈ B) :
    wal (fun s => sg (s i) * f s) B = wal f (B.erase i) := by
  unfold wal
  congr 1; funext s
  rw [chi_erase hi]
  have := sg_mul_self (s i)
  calc sg (s i) * f s * (sg (s i) * chi (B.erase i) s) =
      (sg (s i) * sg (s i)) * (f s * chi (B.erase i) s) := by ring
    _ = _ := by rw [this, one_mul]

lemma wal_sg_mul_not_mem (f : (ι → Bool) → ℝ) {i : ι} {B : Finset ι} (hi : i ∉ B) :
    wal (fun s => sg (s i) * f s) B = wal f (insert i B) := by
  unfold wal
  congr 1; funext s
  rw [chi_erase (mem_insert_self i B), erase_insert hi]; ring

/-- the pair average in Walsh coefficients: only sets `B ∪ {i, j}` with `B` outside both blocks
survive -/
lemma avg_pair_eq {P Q : Finset ι} (hPQ : Disjoint P Q) {i j : ι} (hi : i ∈ P) (hj : j ∈ Q)
    {f g : (ι → Bool) → ℝ}
    (hf : ∀ l ∈ P, ∀ s b, f (Function.update s l b) = f s)
    (hg : ∀ l ∈ Q, ∀ s b, g (Function.update s l b) = g s) :
    avg (fun s => (sg (s i) * f s) * (sg (s j) * g s)) =
      ∑ B ∈ (univ \ (P ∪ Q)).powerset, wal f (insert j B) * wal g (insert i B) := by
  have hij : i ≠ j := fun h => (disjoint_left.1 hPQ hi) (h ▸ hj)
  rw [← parseval]
  symm
  have hout : ∀ B ∈ (univ \ (P ∪ Q)).powerset, i ∉ B ∧ j ∉ B := by
    intro B hB
    rw [mem_powerset] at hB
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (mem_sdiff.1 (hB h)).2; exact this (mem_union_left _ hi)
    · have := (mem_sdiff.1 (hB h)).2; exact this (mem_union_right _ hj)
  refine Finset.sum_of_injOn (fun B => insert i (insert j B)) ?_ ?_ ?_ ?_
  · intro B hB B' hB' h
    have h1 := hout B hB
    have h2 := hout B' hB'
    have h3 : ∀ C : Finset ι, i ∉ C ∧ j ∉ C → ((insert i (insert j C)).erase i).erase j = C := by
      intro C hC
      rw [erase_insert (by simp [hij, hC.1]), erase_insert hC.2]
    rw [← h3 B h1, ← h3 B' h2]
    simp only at h
    rw [h]
  · intro B _; exact mem_coe.2 (mem_univ _)
  · intro B _ hB
    by_cases hiB : i ∈ B
    · by_cases hjB : j ∈ B
      · have h1 : ∃ m ∈ (B.erase i).erase j, m ∈ P ∪ Q := by
          by_contra hcon
          push Not at hcon
          refine hB ⟨(B.erase i).erase j, ?_, ?_⟩
          · refine mem_coe.2 (mem_powerset.2 fun m hm => mem_sdiff.2 ⟨mem_univ _, hcon m hm⟩)
          · simp only
            rw [insert_erase (mem_erase.2 ⟨hij.symm, hjB⟩), insert_erase hiB]
        obtain ⟨m, hm, hmPQ⟩ := h1
        have hmj := (mem_erase.1 hm).1
        have hmi := (mem_erase.1 (mem_erase.1 hm).2).1
        have hmB := (mem_erase.1 (mem_erase.1 hm).2).2
        rcases mem_union.1 hmPQ with h2 | h2
        · rw [wal_sg_mul_mem f hiB, wal_eq_zero (hf m h2) (mem_erase.2 ⟨hmi, hmB⟩), zero_mul]
        · rw [wal_sg_mul_mem g hjB, wal_eq_zero (hg m h2) (mem_erase.2 ⟨hmj, hmB⟩), mul_zero]
      · rw [wal_sg_mul_not_mem g hjB, wal_eq_zero (hg j hj) (mem_insert_self _ _), mul_zero]
    · rw [wal_sg_mul_not_mem f hiB, wal_eq_zero (hf i hi) (mem_insert_self _ _), zero_mul]
  · intro B hB
    have h1 := hout B hB
    rw [wal_sg_mul_mem f (mem_insert_self _ _), wal_sg_mul_mem g (mem_insert_of_mem (mem_insert_self _ _)),
      erase_insert (by simp [hij, h1.1]), insert_comm, erase_insert (by simp [hij.symm, h1.2])]

end NoSignal
