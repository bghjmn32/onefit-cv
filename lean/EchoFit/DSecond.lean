import EchoFit.DMean
import EchoFit.DVar
/-! # The second extra fit, for a fixed first group -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

/-- **The second of the two fits.** For a fixed first group, the average of the second fit is its first-order prediction up to
`ℓ⁴ h² / √b`, and its variance is at most `ℓ⁸ (h + h ‖ζ‖)`. -/
theorem blockSecond (A₁ : ℕ) (A₀ lo hi : ℝ) (hT : BlockTail A₁) (hM : BlockMean A₁ A₀) : BlockSecond A₁ A₀ lo hi := by
  intro hlo
  obtain ⟨C₁, hC₁, hrem⟩ := hM
  have hV : (1 : ℝ) ≤ 17 + hi ^ 2 := by nlinarith [sq_nonneg hi]
  have hV0 : (0 : ℝ) < 17 + hi ^ 2 := zero_lt_one.trans_le hV
  refine ⟨12 * C₁ * (A₁ * (17 + hi ^ 2)) ^ 4 / lo ^ 2 + (18 * (A₁ * (17 + hi ^ 2)) ^ 2 + 108 * (A₁ * (17 + hi ^ 2)) ^ 2 * A₀ ^ 2),
    by positivity, ?_⟩
  intro b h ℓ S χ hχ a ha ha1 u v ζ hu hu0 hu2 hv τ hτ1 hτ2 ω hω
  have hs := BlkD.ratio_sqrt_pos S
  have hVW : 17 + hi ^ 2 ≤ A₁ * (17 + hi ^ 2) := le_mul_of_one_le_left hV0.le S.one_le_range
  set W : ℝ := A₁ * (17 + hi ^ 2) with hWd
  have hW : 1 ≤ W := hV.trans hVW
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hτ0 : 0 < τ := (mul_pos hlo hs).trans_le hτ1
  have hw0 : ∀ r, 0 < wgt τ ω u r := wgt_pos hω hτ0
  have hw0' : ∀ r, 0 ≤ wgt τ ω u r := fun r => (hw0 r).le
  have hv2 := BlkD.sum_wgt_sq_le S hω hτ0.le hτ2 hu2
  have hw2 : ∑ r, wgt τ ω u r ^ 2 ≤ (W * ℓ) ^ 2 * h := by
    refine hv2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hV0.le S.ℓ_pos.le) ?_ 2) S.h_pos.le)
    exact mul_le_mul_of_nonneg_right hVW S.ℓ_pos.le
  have hw3 : ∀ r, wgt τ ω u r ≤ W * ℓ ^ 2 * √((h : ℝ) / b) + |ζ r| := fun r => by
    refine (BlkD.wgt_le_split S hω hτ0.le hτ2 hu hv r).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVW (sq_nonneg _)) hs.le
  have hc : 0 < cap h (wgt τ ω u) := cap_pos S.pos S.h_pos' hw0
  have hc1 : cap h (wgt τ ω u) ≤ 2 / lo * √((h : ℝ) / b) := BlkD.cap_wgt_le S hlo hτ1 hu0
  have hR : 0 ≤ (17 + hi ^ 2) * ℓ := mul_nonneg hV0.le S.ℓ_pos.le
  have hc2 : 1 / cap h (wgt τ ω u) ≤ 3 * (W * ℓ) / √((h : ℝ) / b) := by
    refine (BlkD.one_div_cap_le S hR hw0 hv2).trans (le_of_eq ?_)
    rw [hWd, mul_assoc]
  have hℓ8 : ℓ ^ 6 ≤ ℓ ^ 8 := pow_le_pow_right₀ S.one_le (by norm_num)
  have hb := S.b_pos
  have hℓ := S.ℓ_pos
  constructor
  · have h1 := BlkD.mean_bound S hlo hC₁ χ hc hc1 hw2 ha
      (hrem b h ℓ S χ hχ (prob h (wgt τ ω u)) (prob_nonneg hw0') (prob_le hw0') (sum_prob_le hw0'))
    refine h1.trans ?_
    have h2 : 12 * C₁ * W ^ 4 / lo ^ 2 * ℓ ^ 6 * (h : ℝ) ^ 4 / b
        ≤ 12 * C₁ * W ^ 4 / lo ^ 2 * ℓ ^ 8 * (h : ℝ) ^ 4 / b := by gcongr
    have h3 : 0 ≤ (18 * W ^ 2 + 108 * W ^ 2 * A₀ ^ 2) * ℓ ^ 8 * (h : ℝ) ^ 4 / b := by positivity
    refine h2.trans ((le_add_of_nonneg_right h3).trans (le_of_eq ?_))
    ring
  · have h1 := BlkD.var_bound hT S hχ hW hc hc2 hw0' (prob_le_one hw0') (sum_prob_le hw0') hw2
      hw3 ha ha1
    refine h1.trans ?_
    have h3 : 0 ≤ 12 * C₁ * W ^ 4 / lo ^ 2 * ℓ ^ 8 * (h + h * √(∑ r, ζ r ^ 2)) := by positivity
    refine (le_add_of_nonneg_left h3).trans (le_of_eq ?_)
    ring

end EchoFit
