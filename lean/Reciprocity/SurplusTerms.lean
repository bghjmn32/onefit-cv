import Reciprocity.HeadlineOwnSwap
/-! # Alternating sums over subsets of training rows

`(fwdDiff 1)^[j] f 0` is the `j`-th forward difference of `f` at zero. `newton` recovers `f` from these differences, `alt_pairs` writes the
`j`-th difference as an alternating sum over all pairs of subsets of `j` rows, and `weight_pos` gives the signs of the weights with which
the parts of the centred loss enter the excess of the reading. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity.Surplus

section Sums

/-- Newton's forward difference formula with a common range. -/
lemma newton (f : ℕ → ℝ) {c m : ℕ} (hc : c < m) : f c = ∑ k ∈ range m, (c.choose k : ℝ) * (fwdDiff (1 : ℕ))^[k] f 0 := by
  have e := shift_eq_sum_fwdDiff_iter 1 f c 0
  rw [zero_add, smul_eq_mul, mul_one] at e
  rw [e]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.1 hk; omega), Nat.cast_zero, zero_mul]

/-- The alternating sum over the sets that contain `C`. -/
lemma alt_above {j : ℕ} (C : Finset (Fin j)) :
    ∑ A : Finset (Fin j), (if C ⊆ A then (-1 : ℝ) ^ (j - A.card) else 0) = if C = univ then 1 else 0 := by
  have e : ∑ A : Finset (Fin j), (if C ⊆ A then (-1 : ℝ) ^ (j - A.card) else 0) = ∑ B ∈ (Cᶜ).powerset, (-1 : ℝ) ^ B.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun A => Aᶜ) (fun B => Bᶜ) (fun A hA => ?_) (fun B hB => ?_) (fun A _ => compl_compl A)
      (fun B _ => compl_compl B) fun A _ => ?_
    · exact Finset.mem_powerset.2 (Finset.compl_subset_compl.2 (Finset.mem_filter.1 hA).2)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have := Finset.compl_subset_compl.2 (Finset.mem_powerset.1 hB)
      rwa [compl_compl] at this
    · show (-1 : ℝ) ^ (j - A.card) = (-1 : ℝ) ^ (Aᶜ).card
      rw [Finset.card_compl, Fintype.card_fin]
  have h := Finset.sum_powerset_neg_one_pow_card (x := Cᶜ)
  have h' : ∑ B ∈ (Cᶜ).powerset, (-1 : ℝ) ^ B.card = ((∑ B ∈ (Cᶜ).powerset, (-1 : ℤ) ^ B.card : ℤ) : ℝ) := by push_cast; rfl
  rw [e, h', h]
  by_cases hC : C = univ
  · subst hC; simp
  · rw [ite_eq_right hC, ite_eq_right (fun h => hC (Finset.compl_eq_empty_iff C |>.1 h))]; simp

/-- A function of the number of common elements, summed with alternating signs over all pairs of sets. -/
theorem alt_pairs (f : ℕ → ℝ) (j : ℕ) :
    ∑ A : Finset (Fin j), ∑ B : Finset (Fin j), (-1 : ℝ) ^ (j - A.card) * (-1) ^ (j - B.card) * f (A ∩ B).card
      = (fwdDiff (1 : ℕ))^[j] f 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun k => (fwdDiff (1 : ℕ))^[k] f 0 := ⟨_, rfl⟩
  have h1 : ∀ S : Finset (Fin j), f S.card = ∑ C : Finset (Fin j), if C ⊆ S then d C.card else 0 := fun S => by
    rw [newton f (Nat.lt_succ_self S.card), ← Finset.sum_filter,
      show (univ.filter fun C : Finset (Fin j) => C ⊆ S) = S.powerset by ext; simp, Finset.sum_powerset_apply_card]
    simp only [nsmul_eq_mul, hd]
  have h2 : ∀ A B : Finset (Fin j), (-1 : ℝ) ^ (j - A.card) * (-1) ^ (j - B.card) * f (A ∩ B).card
      = ∑ C : Finset (Fin j), d C.card * ((if C ⊆ A then (-1 : ℝ) ^ (j - A.card) else 0) * if C ⊆ B then (-1 : ℝ) ^ (j - B.card) else 0) :=
    fun A B => by
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases a : C ⊆ A <;> by_cases b : C ⊆ B <;> simp [a, b, Finset.subset_inter_iff]
      ring
  simp only [h2]
  have h3 : ∀ A : Finset (Fin j), ∑ B : Finset (Fin j), ∑ C : Finset (Fin j), d C.card * ((if C ⊆ A then (-1 : ℝ) ^ (j - A.card) else 0)
      * if C ⊆ B then (-1 : ℝ) ^ (j - B.card) else 0)
      = ∑ C : Finset (Fin j), d C.card * ((if C ⊆ A then (-1 : ℝ) ^ (j - A.card) else 0) * if C = univ then 1 else 0) := fun A => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, alt_above]
  rw [Finset.sum_congr rfl fun A _ => h3 A, Finset.sum_comm, Finset.sum_eq_single_of_mem univ (Finset.mem_univ _)]
  · simp only [ite_true, mul_one]
    rw [← Finset.mul_sum, alt_above, ite_eq_left rfl, mul_one, Finset.card_univ, Fintype.card_fin, hd]
  · intro C _ hC
    simp only [ite_eq_right hC, mul_zero, Finset.sum_const_zero]

/-- The subsets of `i + 1` rows are the subsets of the first `i` rows, without and with the last row. -/
lemma split_sum {i : ℕ} (F : Finset (Fin (i + 1)) → ℝ) :
    ∑ A, F A = ∑ A : Finset (Fin i), (F (A.map Fin.castSuccEmb) + F (insert (Fin.last i) (A.map Fin.castSuccEmb))) := by
  have hl : Fin.last i ∉ (univ : Finset (Fin i)).map Fin.castSuccEmb := fun h => by
    obtain ⟨k, -, hk⟩ := Finset.mem_map.1 h
    exact Fin.castSucc_ne_last k hk
  rw [← Finset.powerset_univ, Fin.univ_castSuccEmb, Finset.cons_eq_insert, Finset.sum_powerset_insert hl, ← Finset.sum_add_distrib]
  symm
  refine Finset.sum_bij (fun A _ => A.map Fin.castSuccEmb) (fun A _ => ?_) (fun A _ B _ h => Finset.map_injective _ h) (fun t ht => ?_)
    fun _ _ => rfl
  · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.subset_univ _))
  · obtain ⟨A, -, rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 ht)
    exact ⟨A, Finset.mem_univ _, rfl⟩

/-- The weight of the part of order `j`: zero for `j = 1` and positive from `j = 2` on. `h` is the number of rows that the new model
exchanges with an old one, and `m` the number of rows that two old models share. -/
lemma weight_pos {K h m L : ℕ} (hL : L = K * h) (hm : m + 2 ≤ L) (hh : m ≤ L - h) (hhL : h ≤ L) :
    (K * ((L.choose 1 : ℝ) - (L - h).choose 1) - L * m.choose 0 = 0) ∧
    ∀ j, 2 ≤ j → j ≤ L → (0 : ℝ) < K * ((L.choose j : ℝ) - (L - h).choose j) - L * m.choose (j - 1) := by
  have key : ∀ j, ∀ t ≤ h, (t : ℝ) * m.choose j ≤ (L - h + t).choose (j + 1) - (L - h).choose (j + 1) := fun j t => by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 : ((L - h + (t + 1)).choose (j + 1) : ℝ) = (L - h + t).choose j + (L - h + t).choose (j + 1) := by
        rw [← add_assoc, Nat.choose_succ_succ]; push_cast; rfl
      have h3 : (m.choose j : ℝ) ≤ (L - h + t).choose j := by exact_mod_cast Nat.choose_le_choose j (by omega)
      push_cast
      linarith
  have hK : (L : ℝ) = K * h := by exact_mod_cast hL
  have h0 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with e | e
    · subst e; omega
    · exact e
  have K0 : (0 : ℝ) < K := by
    have : 0 < K := Nat.pos_of_ne_zero fun e => by subst e; omega
    exact_mod_cast this
  refine ⟨?_, fun j hj hjL => ?_⟩
  · rw [Nat.choose_one_right, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_sub hhL, hK]; push_cast; ring
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h1 := key i (h - 1) (Nat.sub_le _ _)
    have h2 : ((L.choose (i + 1) : ℕ) : ℝ) = (L - 1).choose i + (L - 1).choose (i + 1) := by
      obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
      rw [Nat.choose_succ_succ]; push_cast; rfl
    have h3 : m.choose i < (L - 1).choose i := by
      have a := Nat.choose_le_choose i (show m + 1 ≤ L - 1 by omega)
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      by_cases hk : k ≤ m
      · have b := Nat.choose_succ_succ' m k
        have c := Nat.choose_pos hk
        omega
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.choose_pos (by omega)
    have h3' : (m.choose i : ℝ) < (L - 1).choose i := by exact_mod_cast h3
    rw [show L - h + (h - 1) = L - 1 by omega, Nat.cast_sub h0] at h1
    push_cast at h1
    have h4 : (h : ℝ) * m.choose i < L.choose (i + 1) - (L - h).choose (i + 1) := by rw [h2]; linarith
    rw [hK]
    have := mul_lt_mul_of_pos_left h4 K0
    linarith

end Sums

end Reciprocity.Surplus
