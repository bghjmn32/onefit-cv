import EchoFit.DSize
/-! # The second extra fit: its average

The average of the second fit along `a` is the first-order prediction minus the remainder of `BlockMean`; the main terms
cancel exactly after division by the scale factor. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkD

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ lo : ℝ}

omit [Tuning] in
/-- The average response along `a`: first-order prediction minus the remainder. -/
theorem mean_resp_eq (χ : Finset (Fin b) → Fin b → ℝ) (a p : Fin b → ℝ) :
    Ex p (fun H => ∑ j, a j * (χ ∅ j - χ H j)) = (∑ r, p r * ∑ j, a j * d1 χ ∅ r j)
      - ∑ j, a j * (Ex p (fun H => χ H j) - χ ∅ j + ∑ r, p r * d1 χ ∅ r j) := by
  have e1 : ∀ j, Ex p (fun H => a j * (χ ∅ j - χ H j)) = a j * (χ ∅ j - Ex p (fun H => χ H j)) := fun j => by
    rw [Ex_const_mul, Ex_sub, Ex_const]
  have e2 : ∑ r, p r * ∑ j, a j * d1 χ ∅ r j = ∑ j, a j * ∑ r, p r * d1 χ ∅ r j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  rw [Ex_sum, e2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [e1]; ring

omit [Tuning] in
/-- After division by the scale factor only the remainder is left. -/
theorem mean_err_eq (χ : Finset (Fin b) → Fin b → ℝ) (a w : Fin b → ℝ) {c : ℝ} (hc : c ≠ 0) :
    Ex (fun r => c * w r) (fun H => ∑ j, a j * (χ ∅ j - χ H j)) / c - ∑ r, w r * ∑ j, a j * d1 χ ∅ r j
      = -(∑ j, a j * (Ex (fun r => c * w r) (fun H => χ H j) - χ ∅ j + ∑ r, c * w r * d1 χ ∅ r j)) / c := by
  have e : ∑ r, c * w r * ∑ j, a j * d1 χ ∅ r j = c * ∑ r, w r * ∑ j, a j * d1 χ ∅ r j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [mean_resp_eq, e, sub_div, mul_div_cancel_left₀ _ hc]
  ring

/-- **First half.** The average of the second fit is its first-order prediction up to `ℓ³ h² / √b`. -/
theorem mean_bound (S : Scale A₁ b h ℓ) (hlo : 0 < lo) {W C₁ : ℝ} (hC₁ : 0 ≤ C₁) (χ : Finset (Fin b) → Fin b → ℝ)
    {a w : Fin b → ℝ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 2 / lo * √((h : ℝ) / b)) (hw : ∑ r, w r ^ 2 ≤ (W * ℓ) ^ 2 * h)
    (ha : ∑ j, a j ^ 2 ≤ 3 * h)
    (hrem : ∑ i, (Ex (fun r => c * w r) (fun G => χ G i) - χ ∅ i + ∑ r, c * w r * d1 χ ∅ r i) ^ 2
      ≤ C₁ * ℓ ^ 2 * (∑ r, (c * w r) ^ 2) ^ 2) :
    (Ex (fun r => c * w r) (fun H => ∑ j, a j * (χ ∅ j - χ H j)) / c - ∑ r, w r * ∑ j, a j * d1 χ ∅ r j) ^ 2
      ≤ 12 * C₁ * W ^ 4 / lo ^ 2 * ℓ ^ 6 * (h : ℝ) ^ 4 / b := by
  rw [mean_err_eq χ a w hc.ne', div_pow, neg_sq]
  set rem : Fin b → ℝ := fun j => Ex (fun r => c * w r) (fun H => χ H j) - χ ∅ j + ∑ r, c * w r * d1 χ ∅ r j with hr
  have hw0 : 0 ≤ ∑ r, w r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr0 : 0 ≤ ∑ j, rem j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ j, a j * rem j) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, rem j ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq univ a rem
  have h2 : ∑ r, (c * w r) ^ 2 = c ^ 2 * ∑ r, w r ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  have h3 : ∑ j, rem j ^ 2 ≤ C₁ * ℓ ^ 2 * (c ^ 2 * ∑ r, w r ^ 2) ^ 2 := by rw [← h2]; exact hrem
  have h4 : c ^ 2 ≤ 4 / lo ^ 2 * ((h : ℝ) / b) := by
    calc c ^ 2 ≤ (2 / lo * √((h : ℝ) / b)) ^ 2 := pow_le_pow_left₀ hc.le hc1 2
      _ = _ := by rw [mul_pow, ratio_sq S]; ring
  have h5 : (∑ r, w r ^ 2) ^ 2 ≤ ((W * ℓ) ^ 2 * h) ^ 2 := pow_le_pow_left₀ hw0 hw 2
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  rw [div_le_iff₀ (pow_pos hc 2)]
  calc (∑ j, a j * rem j) ^ 2 ≤ (3 * h) * (C₁ * ℓ ^ 2 * (c ^ 2 * ∑ r, w r ^ 2) ^ 2) :=
        h1.trans (mul_le_mul ha h3 hr0 (by positivity))
    _ = 3 * h * C₁ * ℓ ^ 2 * (c ^ 2 * (∑ r, w r ^ 2) ^ 2) * c ^ 2 := by ring
    _ ≤ 3 * h * C₁ * ℓ ^ 2 * (4 / lo ^ 2 * ((h : ℝ) / b) * ((W * ℓ) ^ 2 * h) ^ 2) * c ^ 2 := by
        have hb := S.b_pos
        gcongr
    _ = 12 * C₁ * W ^ 4 / lo ^ 2 * ℓ ^ 6 * (h : ℝ) ^ 4 / b * c ^ 2 := by ring

end EchoFit.BlkD
