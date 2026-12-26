import BlindFit.Defs
/-! # Deletion differences of the table learner: trigonometric identities and bounds -/

open Finset

namespace BlindFit.BlkD
variable {κ : Type*}

/-- `1 - cos u ≤ u² / 2`. -/
theorem abs_one_sub_cos_le (u : ℝ) : |1 - Real.cos u| ≤ u ^ 2 / 2 := by
  rw [abs_of_nonneg (by linarith [Real.cos_le_one u])]
  linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

/-- `|sin u - u| ≤ u²`. -/
theorem abs_sin_sub_self_le (u : ℝ) : |Real.sin u - u| ≤ u ^ 2 := by
  have key : ∀ v : ℝ, 0 ≤ v → |Real.sin v - v| ≤ v ^ 2 := by
    intro v hv
    have h1 : Real.sin v ≤ v := Real.sin_le hv
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases le_total v 2 with h | h
    · have h2 := Real.sin_ge_sub_cube hv
      nlinarith [mul_nonneg hv hv, mul_nonneg (mul_nonneg hv hv) (by linarith : (0 : ℝ) ≤ 6 - v)]
    · nlinarith [Real.neg_one_le_sin v]
  rcases le_total 0 u with h | h
  · exact key u h
  · have h2 := key (-u) (by linarith)
    rw [Real.sin_neg] at h2
    rw [abs_sub_comm]
    calc |u - Real.sin u| = |-Real.sin u - -u| := by congr 1; ring
      _ ≤ (-u) ^ 2 := h2
      _ = u ^ 2 := by ring

/-- One removed row moves the loss by at most `|u|`. -/
theorem abs_step_le (f u : ℝ) : |Real.sin f - Real.sin (f - u)| ≤ |u| := by
  have h := Real.abs_sin_sub_sin_le f (f - u)
  rwa [sub_sub_cancel] at h

/-- The weighted sum of the first-order differences. -/
theorem sum_first_sq_le (R : Finset κ) (c u : κ → ℝ) (f : ℝ) :
    (∑ r ∈ R, c r * (Real.sin f - Real.sin (f - u r))) ^ 2
      ≤ (∑ r ∈ R, c r * (1 - Real.cos (u r))) ^ 2 + (∑ r ∈ R, c r * Real.sin (u r)) ^ 2 := by
  have h : ∑ r ∈ R, c r * (Real.sin f - Real.sin (f - u r))
      = Real.sin f * ∑ r ∈ R, c r * (1 - Real.cos (u r)) + Real.cos f * ∑ r ∈ R, c r * Real.sin (u r) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [Real.sin_sub]; ring
  rw [h]
  generalize ∑ r ∈ R, c r * (1 - Real.cos (u r)) = a
  generalize ∑ r ∈ R, c r * Real.sin (u r) = b
  have e : (Real.sin f * a + Real.cos f * b) ^ 2
      = (Real.sin f ^ 2 + Real.cos f ^ 2) * (a ^ 2 + b ^ 2) - (Real.cos f * a - Real.sin f * b) ^ 2 := by ring
  rw [e, Real.sin_sq_add_cos_sq]
  nlinarith [sq_nonneg (Real.cos f * a - Real.sin f * b)]

/-- The weighted sum of the second-order differences. -/
theorem sum_second_sq_le (R : Finset κ) (c u : κ → ℝ) (f v : ℝ) :
    (∑ r ∈ R, c r * (Real.sin f - Real.sin (f - v) - Real.sin (f - u r) + Real.sin (f - v - u r))) ^ 2
      ≤ v ^ 2 * ((∑ r ∈ R, c r * (1 - Real.cos (u r))) ^ 2 + (∑ r ∈ R, c r * Real.sin (u r)) ^ 2) := by
  have h : ∑ r ∈ R, c r * (Real.sin f - Real.sin (f - v) - Real.sin (f - u r) + Real.sin (f - v - u r))
      = (1 - Real.cos v) * (Real.sin f * ∑ r ∈ R, c r * (1 - Real.cos (u r))
            + Real.cos f * ∑ r ∈ R, c r * Real.sin (u r))
        + Real.sin v * (Real.cos f * ∑ r ∈ R, c r * (1 - Real.cos (u r))
            - Real.sin f * ∑ r ∈ R, c r * Real.sin (u r)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [Real.sin_sub (f - v) (u r), Real.sin_sub f (u r), Real.sin_sub f v, Real.cos_sub f v]; ring
  rw [h]
  generalize ∑ r ∈ R, c r * (1 - Real.cos (u r)) = a
  generalize ∑ r ∈ R, c r * Real.sin (u r) = b
  have e1 : (Real.sin f * a + Real.cos f * b) ^ 2 + (Real.cos f * a - Real.sin f * b) ^ 2 = a ^ 2 + b ^ 2 := by
    have : (Real.sin f * a + Real.cos f * b) ^ 2 + (Real.cos f * a - Real.sin f * b) ^ 2
        = (Real.sin f ^ 2 + Real.cos f ^ 2) * (a ^ 2 + b ^ 2) := by ring
    rw [this, Real.sin_sq_add_cos_sq, one_mul]
  have e2 : (1 - Real.cos v) ^ 2 + Real.sin v ^ 2 ≤ v ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq v, Real.one_sub_sq_div_two_le_cos (x := v)]
  generalize Real.sin f * a + Real.cos f * b = X at e1 ⊢
  generalize Real.cos f * a - Real.sin f * b = Y at e1 ⊢
  rw [← e1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e2 (by positivity))
  nlinarith [sq_nonneg ((1 - Real.cos v) * Y - Real.sin v * X)]

/-- The second-order difference on the diagonal. -/
theorem abs_diag_le (f v : ℝ) :
    |Real.sin f - Real.sin (f - v) - Real.sin (f - v) + Real.sin (f - v - v)| ≤ v ^ 2 := by
  have h1 : Real.sin f = Real.sin (f - v) * Real.cos v + Real.cos (f - v) * Real.sin v := by
    rw [← Real.sin_add, sub_add_cancel]
  have h2 : Real.sin (f - v - v) = Real.sin (f - v) * Real.cos v - Real.cos (f - v) * Real.sin v := Real.sin_sub _ _
  have h3 : Real.sin f - Real.sin (f - v) - Real.sin (f - v) + Real.sin (f - v - v)
      = -2 * Real.sin (f - v) * (1 - Real.cos v) := by rw [h1, h2]; ring
  rw [h3, abs_mul, abs_mul, abs_neg, abs_two]
  have h4 := abs_one_sub_cos_le v
  have h5 := Real.abs_sin_le_one (f - v)
  nlinarith [abs_nonneg (1 - Real.cos v), abs_nonneg (Real.sin (f - v)),
    mul_le_mul h5 h4 (abs_nonneg _) zero_le_one]

end BlindFit.BlkD
