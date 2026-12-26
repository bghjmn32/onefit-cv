import Reciprocity.SurplusTerms
/-! # The excess of the reading as a sum over the number of training rows that a part involves

`f` and `g` stand for the curves `ov` and `recip`, `s j` and `κ (i + 1)` for their forward differences at zero. -/

open Finset

namespace Reciprocity.Surplus

section Total

lemma icc_one (G : ℕ → ℝ) (L : ℕ) : ∑ j ∈ Icc 1 L, G j = ∑ i ∈ range L, G (i + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma icc_two {G : ℕ → ℝ} (h : G 1 = 0) (L : ℕ) : ∑ j ∈ Icc 2 L, G j = ∑ i ∈ range L, G (i + 1) := by
  rw [← icc_one]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left one_le_two) fun j hj hj' => ?_
  have h1 := Finset.mem_Icc.1 hj
  have : j = 1 := by
    by_contra hne
    exact hj' (Finset.mem_Icc.2 ⟨by omega, h1.2⟩)
  rw [this, h]

/-- The excess, written with the differences of the two curves. -/
theorem surplus_sum {K : ℝ} {L m m' : ℕ} (hm : m < L) (hm' : m' ≤ L) {f g s κ c : ℕ → ℝ}
    (hs : ∀ j ≤ L, s j = (fwdDiff (1 : ℕ))^[j] f 0) (hκ : ∀ i, i + 1 ≤ L → κ (i + 1) = (fwdDiff (1 : ℕ))^[i] g 0)
    (hc : ∀ j, c j = K * ((L.choose j : ℝ) - m'.choose j) - L * m.choose (j - 1)) (hc1 : c 1 = 0) :
    K * (f L - f m') - L * g m = L * ∑ j ∈ Icc 1 L, (m.choose (j - 1) : ℝ) * (s j - κ j) + ∑ j ∈ Icc 2 L, c j * s j := by
  have e1 : ∀ t ≤ L, f t = ∑ i ∈ range L, (t.choose (i + 1) : ℝ) * s (i + 1) + f 0 := fun t ht => by
    rw [newton f (Nat.lt_succ_of_le ht), Finset.sum_range_succ']
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [hs (i + 1) (Finset.mem_range.1 hi)]
    · simp
  have e2 : g m = ∑ i ∈ range L, (m.choose i : ℝ) * κ (i + 1) := by
    rw [newton g hm]
    exact Finset.sum_congr rfl fun i hi => by rw [hκ i (Finset.mem_range.1 hi)]
  rw [icc_one, icc_two (G := fun j => c j * s j) (by rw [hc1, zero_mul]), e1 L le_rfl, e1 m' hm', e2, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, Nat.add_sub_cancel]
  ring

/-- The excess is a sum of terms that are not negative, so it is zero only if each of them is. -/
theorem surplus_zero {K τ : ℝ} {L m : ℕ} (hK : 0 < K) (hL : 1 ≤ L) {s κ c : ℕ → ℝ} (hτ : 0 ≤ τ) (hs : ∀ j, 0 ≤ s j)
    (hκ : ∀ j ∈ Icc 1 L, |κ j| ≤ s j) (hc : ∀ j ∈ Icc 2 L, 0 < c j) :
    K * τ + L * ∑ j ∈ Icc 1 L, (m.choose (j - 1) : ℝ) * (s j - κ j) + ∑ j ∈ Icc 2 L, c j * s j = 0 ↔
      τ = 0 ∧ (∀ j ∈ Icc 2 L, s j = 0) ∧ κ 1 = s 1 := by
  have t1 : ∀ j ∈ Icc 1 L, 0 ≤ (m.choose (j - 1) : ℝ) * (s j - κ j) := fun j hj =>
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ((le_abs_self _).trans (hκ j hj)))
  have t2 : ∀ j ∈ Icc 2 L, 0 ≤ c j * s j := fun j hj => mul_nonneg (hc j hj).le (hs j)
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have a0 := mul_nonneg hK.le hτ
  have a1 := mul_nonneg L0.le (Finset.sum_nonneg t1)
  have a2 := Finset.sum_nonneg t2
  constructor
  · intro h
    have b0 : K * τ = 0 := by linarith
    have b1 : L * ∑ j ∈ Icc 1 L, (m.choose (j - 1) : ℝ) * (s j - κ j) = 0 := by linarith
    have b2 : ∑ j ∈ Icc 2 L, c j * s j = 0 := by linarith
    have d1 := (Finset.sum_eq_zero_iff_of_nonneg t1).1 ((mul_eq_zero.1 b1).resolve_left L0.ne') 1 (Finset.mem_Icc.2 ⟨le_rfl, hL⟩)
    rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at d1
    exact ⟨(mul_eq_zero.1 b0).resolve_left hK.ne', fun j hj =>
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg t2).1 b2 j hj)).resolve_left (hc j hj).ne', by linarith⟩
  · rintro ⟨h0, h2, h1⟩
    have z1 : ∀ j ∈ Icc 1 L, (m.choose (j - 1) : ℝ) * (s j - κ j) = 0 := fun j hj => by
      rcases eq_or_ne j 1 with rfl | hj1
      · rw [h1, sub_self, mul_zero]
      · have hj2 := Finset.mem_Icc.1 hj
        have hz := h2 j (Finset.mem_Icc.2 ⟨by omega, hj2.2⟩)
        have k := hκ j hj
        rw [hz] at k
        rw [hz, abs_nonpos_iff.1 k, sub_zero, mul_zero]
    rw [h0, Finset.sum_eq_zero z1, Finset.sum_eq_zero fun j hj => by rw [h2 j hj, mul_zero]]
    simp

end Total

end Reciprocity.Surplus
