import EchoFit.ERem
/-! # The error of the first-order prediction is a sum against the centred indicators

The file also contains the arithmetic of the final bound. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkE

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ}

/-- `meanErr` is minus the sum of the centred indicators times the remainders in units of the scale factor. -/
theorem meanErr_eq (φ χ : Finset (Fin b) → Fin b → ℝ) (τ ω : ℝ) (G : Finset (Fin b))
    (hc : cap h (wgt τ ω (resp φ G)) ≠ 0) :
    meanErr h φ χ τ ω G = -∑ i, dev ((h : ℝ) / b) G i
      * (Rem χ (prob h (wgt τ ω (resp φ G))) i / cap h (wgt τ ω (resp φ G))) := by
  set w := wgt τ ω (resp φ G) with hw
  set c := cap h w with hc'
  set a : Fin b → ℝ := fun j => dev ((h : ℝ) / b) G j with ha
  have e1 : Ex (prob h w) (fun H => ∑ j, a j * (χ ∅ j - χ H j))
      = ∑ j, a j * (χ ∅ j - Ex (prob h w) (fun H => χ H j)) := by
    rw [Ex_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Ex_const_mul, Ex_sub, Ex_const]
  have e2 : ∑ r, w r * ∑ j, a j * d1 χ ∅ r j = ∑ j, a j * ∑ r, w r * d1 χ ∅ r j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  have e3 : ∀ j, ∑ r, prob h w r * d1 χ ∅ r j = c * ∑ r, w r * d1 χ ∅ r j := fun j => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [prob]; ring
  have e4 : meanErr h φ χ τ ω G = (Ex (prob h w) fun H => ∑ j, a j * (χ ∅ j - χ H j)) / c
      - ∑ r, w r * ∑ j, a j * d1 χ ∅ r j := rfl
  rw [e4, e1, e2, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rem, e3 j]
  field_simp
  ring

/-- Arithmetic of the final bound. -/
theorem final_arith {ℓ K₀ K : ℝ} (S : Scale A₁ b h ℓ) (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K) :
    √((h : ℝ) / b * (K₀ * (ℓ ^ 6 * ((h : ℝ) ^ 2 * ((h : ℝ) / b)))) + ((h : ℝ) / b) ^ 2 * (b * (K * (ℓ ^ 10 * h))))
        + 2 * ((h : ℝ) / b) * √(b * (K * (ℓ ^ 10 * h)))
      ≤ (√(K₀ + K) + 2 * √K) * ℓ ^ 5 * (h * √((h : ℝ) / b)) := by
  have hb := S.b_pos
  have hh := S.h_pos
  have hl := S.ℓ_pos
  set t : ℝ := (h : ℝ) / b with ht
  have ht0 : 0 ≤ t := S.ratio_nonneg
  have ht1 : t ≤ 1 := S.ratio_le_one
  have htb : t * b = h := by rw [ht]; field_simp
  set B : ℝ := ℓ ^ 5 * (h * √t) with hB
  have hB0 : 0 ≤ B := by positivity
  have hB2 : B ^ 2 = ℓ ^ 10 * (h : ℝ) ^ 2 * t := by
    calc B ^ 2 = ℓ ^ 10 * (h : ℝ) ^ 2 * √t ^ 2 := by rw [hB]; ring
      _ = _ := by rw [Real.sq_sqrt ht0]
  have e2 : t ^ 2 * (b * (K * (ℓ ^ 10 * h))) = K * B ^ 2 := by
    calc _ = K * (ℓ ^ 10 * h * t * (t * b)) := by ring
      _ = _ := by rw [htb, hB2]; ring
  have e1 : t * (K₀ * (ℓ ^ 6 * ((h : ℝ) ^ 2 * t))) ≤ K₀ * B ^ 2 := by
    have h1 : ℓ ^ 6 ≤ ℓ ^ 10 := pow_le_pow_right₀ S.one_le (by norm_num)
    have h2 : t * ℓ ^ 6 ≤ 1 * ℓ ^ 10 := mul_le_mul ht1 h1 (by positivity) zero_le_one
    calc _ = K₀ * ((h : ℝ) ^ 2 * t) * (t * ℓ ^ 6) := by ring
      _ ≤ K₀ * ((h : ℝ) ^ 2 * t) * (1 * ℓ ^ 10) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [hB2]; ring
  have s1 : √(t * (K₀ * (ℓ ^ 6 * ((h : ℝ) ^ 2 * t))) + t ^ 2 * (b * (K * (ℓ ^ 10 * h)))) ≤ √(K₀ + K) * B := by
    rw [e2]
    refine (Real.sqrt_le_sqrt (show _ ≤ (K₀ + K) * B ^ 2 by linarith)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]
  have s2 : t * √(b * (K * (ℓ ^ 10 * h))) = √K * B := by
    have h3 : t * √(b * (K * (ℓ ^ 10 * h))) = √(t ^ 2 * (b * (K * (ℓ ^ 10 * h)))) := by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
    rw [h3, e2, Real.sqrt_mul hK, Real.sqrt_sq hB0]
  calc _ ≤ √(K₀ + K) * B + 2 * (t * √(b * (K * (ℓ ^ 10 * h)))) := by linarith
    _ = _ := by rw [s2, hB]; ring

end EchoFit.BlkE
