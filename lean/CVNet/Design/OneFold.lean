import CVNet.Design.Averages
/-! # Sampling without replacement inside one fold -/

open Finset

namespace CVNet
variable {K b : ℕ}

/-- Average over the sources of one fold: uniform over subsets of `h` elements. -/
noncomputable def dsg_foldMean (h : ℕ) (g : Finset (Fin b) → ℝ) : ℝ :=
  dsg_avg ((univ : Finset (Fin b)).powersetCard h) g

theorem dsg_fold_nonempty {h : ℕ} (hb : h ≤ b) : ((univ : Finset (Fin b)).powersetCard h).Nonempty := by
  rw [powersetCard_nonempty]; simpa using hb

theorem dsg_foldMean_const {h : ℕ} (hb : h ≤ b) (c : ℝ) : dsg_foldMean h (fun _ : Finset (Fin b) => c) = c :=
  dsg_avg_const (dsg_fold_nonempty hb) c

theorem dsg_foldMean_mono {h : ℕ} {f g : Finset (Fin b) → ℝ} (H : ∀ s, s.card = h → f s ≤ g s) :
    dsg_foldMean h f ≤ dsg_foldMean h g :=
  dsg_avg_mono fun s hs => H s (mem_powersetCard.1 hs).2

theorem dsg_foldMean_subset {h : ℕ} (r : Finset (Fin b)) (hr : r.card ≤ h) :
    dsg_foldMean h (fun s => if r ⊆ s then 1 else 0)
      = ((b - r.card).choose (h - r.card) : ℝ) / (b.choose h : ℝ) := by
  unfold dsg_foldMean dsg_avg
  rw [sum_boole, card_filter_powersetCard_subset r univ h (subset_univ r) hr]
  simp

theorem dsg_fold_incl {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (i : Fin b) :
    dsg_foldMean h (fun s => if i ∈ s then 1 else 0) = (h : ℝ) / b := by
  have h1 := dsg_foldMean_subset {i} (by simpa using hh)
  simp only [singleton_subset_iff, card_singleton] at h1
  rw [h1]
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hc : (0 : ℝ) < ((b' + 1).choose (h' + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have hid : ((b' : ℝ) + 1) * (b'.choose h' : ℝ) = ((b' + 1).choose (h' + 1) : ℝ) * ((h' : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq b' h'
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, div_eq_div_iff hc.ne' (by positivity)]
  push_cast
  linarith

theorem dsg_fold_incl2 {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) {i i' : Fin b} (hi : i ≠ i') :
    dsg_foldMean h (fun s => if i ∈ s ∧ i' ∈ s then 1 else 0)
      = ((h : ℝ) * ((h : ℝ) - 1)) / ((b : ℝ) * ((b : ℝ) - 1)) := by
  have hcard : ({i, i'} : Finset (Fin b)).card = 2 := Finset.card_pair hi
  rcases Nat.lt_or_ge h 2 with h2 | h2
  ·
    obtain rfl : h = 1 := by omega
    have : dsg_foldMean 1 (fun s : Finset (Fin b) => if i ∈ s ∧ i' ∈ s then (1 : ℝ) else 0)
        = dsg_foldMean 1 (fun _ : Finset (Fin b) => (0 : ℝ)) := by
      refine dsg_avg_congr fun s hs => ?_
      have hs1 := (mem_powersetCard.1 hs).2
      refine ite_eq_right fun hmem => ?_
      have hsub : ({i, i'} : Finset (Fin b)) ⊆ s := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hmem.1
        · rw [mem_singleton.1 hx]; exact hmem.2
      have := card_le_card hsub
      omega
    rw [this, dsg_foldMean_const hb]
    simp
  · have h1 := dsg_foldMean_subset (h := h) {i, i'} (by rw [hcard]; exact h2)
    rw [hcard] at h1
    have hfun : (fun s : Finset (Fin b) => if ({i, i'} : Finset (Fin b)) ⊆ s then (1 : ℝ) else 0)
        = fun s => if i ∈ s ∧ i' ∈ s then 1 else 0 := by
      funext s
      simp only [insert_subset_iff, singleton_subset_iff]
    rw [hfun] at h1
    rw [h1]
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have hc : (0 : ℝ) < ((b' + 2).choose (h' + 2) : ℝ) := by exact_mod_cast Nat.choose_pos hb
    have e1 : ((b' : ℝ) + 1) * (b'.choose h' : ℝ) = ((b' + 1).choose (h' + 1) : ℝ) * ((h' : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq b' h'
    have e2 : ((b' : ℝ) + 1 + 1) * ((b' + 1).choose (h' + 1) : ℝ)
        = ((b' + 2).choose (h' + 2) : ℝ) * ((h' : ℝ) + 1 + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (b' + 1) (h' + 1)
    have hb0 : (0 : ℝ) < ((b' + 2 : ℕ) : ℝ) * (((b' + 2 : ℕ) : ℝ) - 1) := by
      push_cast
      have : (0 : ℝ) ≤ b' := Nat.cast_nonneg _
      nlinarith
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, div_eq_div_iff hc.ne' hb0.ne']
    push_cast
    calc (b'.choose h' : ℝ) * (((b' : ℝ) + 2) * ((b' : ℝ) + 2 - 1))
        = ((b' : ℝ) + 1 + 1) * (((b' : ℝ) + 1) * (b'.choose h' : ℝ)) := by ring
      _ = (((b' : ℝ) + 1 + 1) * ((b' + 1).choose (h' + 1) : ℝ)) * ((h' : ℝ) + 1) := by rw [e1]; ring
      _ = (((h' : ℝ) + 2) * ((h' : ℝ) + 2 - 1)) * ((b' + 2).choose (h' + 2) : ℝ) := by rw [e2]; ring

theorem dsg_sum_mem_eq (s : Finset (Fin b)) (w : Fin b → ℝ) :
    ∑ i ∈ s, w i = ∑ i, w i * (if i ∈ s then 1 else 0) := by
  simp

theorem dsg_fold_sum {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (w : Fin b → ℝ) :
    dsg_foldMean h (fun s => ∑ i ∈ s, w i) = (h : ℝ) / b * ∑ i, w i := by
  have h1 : dsg_foldMean h (fun s => ∑ i ∈ s, w i)
      = dsg_foldMean h (fun s => ∑ i, w i * (if i ∈ s then 1 else 0)) := by
    congr 1; funext s; exact dsg_sum_mem_eq s w
  rw [h1]
  unfold dsg_foldMean
  rw [dsg_avg_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dsg_avg_const_mul]
  have := dsg_fold_incl hh hb i
  unfold dsg_foldMean at this
  rw [this, mul_comm]

theorem dsg_fold_unbiased {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (w : Fin b → ℝ) :
    dsg_foldMean h (fun s => (b : ℝ) / h * ∑ i ∈ s, w i) = ∑ i, w i := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (hh.trans hb)
  have h1 := dsg_fold_sum hh hb w
  unfold dsg_foldMean at h1 ⊢
  rw [dsg_avg_const_mul, h1, ← mul_assoc]
  have : (b : ℝ) / h * (h / b) = 1 := by field_simp
  rw [this, one_mul]

theorem dsg_fold_sq {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (w : Fin b → ℝ) :
    dsg_foldMean h (fun s => (∑ i ∈ s, w i) ^ 2)
      = ((h : ℝ) * ((h : ℝ) - 1)) / ((b : ℝ) * ((b : ℝ) - 1)) * (∑ i, w i) ^ 2
        + ((h : ℝ) / b - ((h : ℝ) * ((h : ℝ) - 1)) / ((b : ℝ) * ((b : ℝ) - 1))) * ∑ i, w i ^ 2 := by
  set β : ℝ := ((h : ℝ) * ((h : ℝ) - 1)) / ((b : ℝ) * ((b : ℝ) - 1)) with hβ
  have h1 : dsg_foldMean h (fun s => (∑ i ∈ s, w i) ^ 2)
      = dsg_foldMean h (fun s => ∑ i, ∑ i', (w i * w i') * (if i ∈ s ∧ i' ∈ s then 1 else 0)) := by
    congr 1; funext s
    rw [dsg_sum_mem_eq s w, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
    by_cases h1 : i ∈ s <;> by_cases h2 : i' ∈ s <;> simp [h1, h2]
  have h2 : ∀ i i' : Fin b, dsg_foldMean h (fun s => (w i * w i') * (if i ∈ s ∧ i' ∈ s then 1 else 0))
      = β * (w i * w i') + (if i = i' then ((h : ℝ) / b - β) * w i ^ 2 else 0) := by
    intro i i'
    unfold dsg_foldMean
    rw [dsg_avg_const_mul]
    by_cases hi : i = i'
    · subst hi
      have := dsg_fold_incl hh hb i
      unfold dsg_foldMean at this
      simp only [and_self, ite_true]
      rw [this]; ring
    · have := dsg_fold_incl2 hh hb hi
      unfold dsg_foldMean at this
      rw [this, ite_eq_right hi, add_zero, mul_comm]
  rw [h1]
  have h3 : dsg_foldMean h (fun s => ∑ i, ∑ i', (w i * w i') * (if i ∈ s ∧ i' ∈ s then (1 : ℝ) else 0))
      = ∑ i, ∑ i', dsg_foldMean h (fun s => (w i * w i') * (if i ∈ s ∧ i' ∈ s then 1 else 0)) := by
    unfold dsg_foldMean
    rw [dsg_avg_sum]
    exact sum_congr rfl fun i _ => dsg_avg_sum _ _ _
  rw [h3]
  simp only [h2, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
  rw [sq (∑ i, w i), sum_mul_sum]
  simp only [mul_sum]

theorem dsg_fold_var {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (w : Fin b → ℝ) :
    dsg_foldMean h (fun s => ((b : ℝ) / h * ∑ i ∈ s, w i - ∑ i, w i) ^ 2) ≤ (b : ℝ) / h * ∑ i, w i ^ 2 := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (hh.trans hb)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (hh.trans hb)
  have hhb : (h : ℝ) ≤ b := by exact_mod_cast hb
  set c : ℝ := (b : ℝ) / h with hc
  set β : ℝ := ((h : ℝ) * ((h : ℝ) - 1)) / ((b : ℝ) * ((b : ℝ) - 1)) with hβ
  set W : ℝ := ∑ i, w i with hW
  set W2 : ℝ := ∑ i, w i ^ 2 with hW2
  have hc0 : 0 < c := by positivity
  have hca : c * ((h : ℝ) / b) = 1 := by rw [hc]; field_simp
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact div_nonneg (mul_nonneg hh0.le (by linarith)) (mul_nonneg hb0.le (by linarith))
  have hβ1 : β ≤ ((h : ℝ) / b) ^ 2 := by
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · rw [hβ, ← h1]; simp
    · rw [hβ, div_pow, div_le_div_iff₀ (mul_pos hb0 (by linarith)) (by positivity)]
      have : 0 ≤ (h : ℝ) * b * (b - h) := by
        have := sub_nonneg.2 hhb
        positivity
      nlinarith
  have hE1 := dsg_fold_sum hh hb w
  have hE2 := dsg_fold_sq hh hb w
  have hexp : dsg_foldMean h (fun s => (c * ∑ i ∈ s, w i - W) ^ 2)
      = c ^ 2 * dsg_foldMean h (fun s => (∑ i ∈ s, w i) ^ 2)
        - 2 * c * W * dsg_foldMean h (fun s => ∑ i ∈ s, w i) + W ^ 2 := by
    have h1 : dsg_foldMean h (fun s => (c * ∑ i ∈ s, w i - W) ^ 2)
        = dsg_foldMean h (fun s => c ^ 2 * (∑ i ∈ s, w i) ^ 2 - 2 * c * W * (∑ i ∈ s, w i) + W ^ 2) := by
      congr 1; funext s; ring
    have h2 := dsg_foldMean_const hb (W ^ 2)
    rw [h1]
    unfold dsg_foldMean at h2 ⊢
    rw [dsg_avg_add, dsg_avg_sub, dsg_avg_const_mul, dsg_avg_const_mul, h2]
  rw [hexp, hE1, hE2]
  have hcβ : c ^ 2 * β ≤ 1 := by
    calc c ^ 2 * β ≤ c ^ 2 * ((h : ℝ) / b) ^ 2 := mul_le_mul_of_nonneg_left hβ1 (by positivity)
      _ = (c * ((h : ℝ) / b)) ^ 2 := by ring
      _ = 1 := by rw [hca]; norm_num
  have hW2' : 0 ≤ W2 := sum_nonneg fun i _ => sq_nonneg _
  have hid : c ^ 2 * (β * W ^ 2 + ((h : ℝ) / b - β) * W2) - 2 * c * W * ((h : ℝ) / b * W) + W ^ 2
      = (c ^ 2 * β - 1) * W ^ 2 + c * (c * ((h : ℝ) / b)) * W2 - c ^ 2 * β * W2
        + 2 * W ^ 2 * (1 - c * ((h : ℝ) / b)) := by ring
  rw [hid, hca]
  have t1 : (c ^ 2 * β - 1) * W ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have t2 : 0 ≤ c ^ 2 * β * W2 := by positivity
  linarith

theorem dsg_fold_sq_le {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (v : Fin b → ℝ) :
    dsg_foldMean h (fun s => ((b : ℝ) / h * ∑ i ∈ s, v i) ^ 2) ≤ (b : ℝ) * ∑ i, v i ^ 2 := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (hh.trans hb)
  have h1 : dsg_foldMean h (fun s => ((b : ℝ) / h * ∑ i ∈ s, v i) ^ 2)
      ≤ dsg_foldMean h (fun s => (((b : ℝ) / h) ^ 2 * h) * ∑ i ∈ s, v i ^ 2) := by
    refine dsg_foldMean_mono fun s hs => ?_
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := v)
    rw [hs] at this
    calc ((b : ℝ) / h * ∑ i ∈ s, v i) ^ 2 = ((b : ℝ) / h) ^ 2 * (∑ i ∈ s, v i) ^ 2 := by ring
      _ ≤ ((b : ℝ) / h) ^ 2 * (h * ∑ i ∈ s, v i ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine h1.trans_eq ?_
  have h2 := dsg_fold_sum hh hb fun i => v i ^ 2
  unfold dsg_foldMean at h2 ⊢
  rw [dsg_avg_const_mul, h2]
  field_simp

end CVNet
