import EchoFit.Facts
/-! # The weights and the scale factor are Lipschitz in the response -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkE

variable {b : ℕ}

theorem psi_sub_le (τ x y : ℝ) : psi τ x - psi τ y ≤ |x - y| := by
  have h1 : 0 ≤ psi τ y := Real.sqrt_nonneg _
  have h2 := abs_le_psi τ y
  have h3 : psi τ y ^ 2 = y ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have h4 : psi τ x ≤ psi τ y + |x - y| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h5 : (x - y) * y ≤ |x - y| * |y| := by rw [← abs_mul]; exact le_abs_self _
    have h6 : |x - y| * |y| ≤ |x - y| * psi τ y := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith [sq_abs (x - y)]
  linarith

theorem abs_psi_sub_le (τ x y : ℝ) : |psi τ x - psi τ y| ≤ |x - y| :=
  abs_sub_le_iff.mpr ⟨psi_sub_le τ x y, by rw [abs_sub_comm]; exact psi_sub_le τ y x⟩

/-- Each weight moves by at most as much as its response. -/
theorem abs_wgt_sub_le {τ ω : ℝ} (hω : ω = 1 ∨ ω = -1) (u u' : Fin b → ℝ) (r : Fin b) :
    |wgt τ ω u' r - wgt τ ω u r| ≤ |u' r - u r| := by
  have h1 := abs_psi_sub_le τ (u' r) (u r)
  have h2 := abs_sign_mul hω (u' r - u r)
  have e : wgt τ ω u' r - wgt τ ω u r = ((psi τ (u' r) - psi τ (u r)) + ω * (u' r - u r)) / 2 := by
    unfold wgt; ring
  have h3 := abs_add_le (psi τ (u' r) - psi τ (u r)) (ω * (u' r - u r))
  rw [h2] at h3
  rw [e, abs_div, abs_two]
  linarith

variable [Tuning] {h : ℕ} {w w' : Fin b → ℝ}

/-- The reciprocal of the scale factor is a maximum of two terms. -/
theorem one_div_cap (hb : 0 < b) (hh : 0 < h) (hw : ∀ r, 0 < w r) :
    1 / cap h w = max ((∑ r, w r) / h) ((⨆ r, w r) / theta) := by
  have hne : (univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  have h1 : 0 < ∑ r, w r := Finset.sum_pos (fun r _ => hw r) hne
  have h2 : 0 < ⨆ r, w r := (hw ⟨0, hb⟩).trans_le (le_iSup_wgt w _)
  have h3 : (0 : ℝ) < h := by exact_mod_cast hh
  have e1 : (∑ r, w r) / h = 1 / ((h : ℝ) / ∑ r, w r) := (one_div_div _ _).symm
  have e2 : (⨆ r, w r) / theta = 1 / (theta / ⨆ r, w r) := (one_div_div _ _).symm
  have p1 : 0 < (h : ℝ) / ∑ r, w r := div_pos h3 h1
  have p2 : 0 < theta / ⨆ r, w r := div_pos theta_pos h2
  rw [e1, e2, cap]
  rcases le_total ((h : ℝ) / ∑ r, w r) (theta / ⨆ r, w r) with h4 | h4
  · rw [min_eq_left h4, max_eq_left (one_div_le_one_div_of_le p1 h4)]
  · rw [min_eq_right h4, max_eq_right (one_div_le_one_div_of_le p2 h4)]

omit [Tuning] in
theorem abs_iSup_sub_le (hb : 0 < b) {M : ℝ} (hM : ∀ r, |w' r - w r| ≤ M) :
    |(⨆ r, w' r) - ⨆ r, w r| ≤ M := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have key : ∀ x y : Fin b → ℝ, (∀ r, |x r - y r| ≤ M) → (⨆ r, x r) - ⨆ r, y r ≤ M := fun x y hxy => by
    have h1 : (⨆ r, x r) ≤ (⨆ r, y r) + M := ciSup_le fun r => by
      have h2 := le_iSup_wgt y r
      have h3 := le_abs_self (x r - y r)
      linarith [hxy r]
    linarith
  exact abs_sub_le_iff.mpr ⟨key w' w hM, key w w' fun r => by rw [abs_sub_comm]; exact hM r⟩

/-- Change of the reciprocal scale factor. -/
theorem abs_inv_cap_sub_le (hb : 0 < b) (hh : 0 < h) (hw : ∀ r, 0 < w r) (hw' : ∀ r, 0 < w' r) {M L : ℝ}
    (hM : ∀ r, |w' r - w r| ≤ M) (hL0 : 0 ≤ L) (hL : ∑ r, (w' r - w r) ^ 2 ≤ L ^ 2) :
    |1 / cap h w' - 1 / cap h w| ≤ max (√(b : ℝ) * L / h) (M / theta) := by
  rw [one_div_cap hb hh hw', one_div_cap hb hh hw]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max ?_ ?_)
  · rw [← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right (abs_le_of_sq_le_sq ?_ (by positivity)) (Nat.cast_nonneg _)
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
  · rw [← sub_div, abs_div, abs_of_pos theta_pos]
    exact div_le_div_of_nonneg_right (abs_iSup_sub_le hb hM) theta_pos.le

end EchoFit.BlkE
