import EchoFit.Facts
/-! # The second extra fit: sizes of the weights and of the scale factor

Throughout `W = 17 + hi²`. The weights have squared norm at most `(W ℓ)² h`, the scale factor `c` lies between
`√(h/b) / (3 A₁ W ℓ)` and `(2/lo) √(h/b)`. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkD

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ lo hi τ ω : ℝ} {u : Fin b → ℝ}

theorem ratio_sq (S : Scale A₁ b h ℓ) : √((h : ℝ) / b) ^ 2 = (h : ℝ) / b := Real.sq_sqrt S.ratio_nonneg

theorem ratio_sqrt_pos (S : Scale A₁ b h ℓ) : 0 < √((h : ℝ) / b) := Real.sqrt_pos.mpr S.ratio_pos

theorem ratio_sqrt_mul (S : Scale A₁ b h ℓ) : √((h : ℝ) / b) * √(b : ℝ) = √(h : ℝ) := by
  rw [← Real.sqrt_mul S.ratio_nonneg, div_mul_cancel₀ _ S.b_pos.ne']

/-- This is where `h² ≤ A₁ theta² b` is used. -/
theorem sqrt_mul_ratio_le (S : Scale A₁ b h ℓ) : √(h : ℝ) * √((h : ℝ) / b) ≤ theta * A₁ := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg h)]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg theta_pos.le S.range_pos.le, ?_⟩
  have h1 : (h : ℝ) * ((h : ℝ) / b) ≤ A₁ * theta ^ 2 := by
    rw [← mul_div_assoc, ← sq, div_le_iff₀ S.b_pos]
    exact S.small_theta.trans (le_of_eq (by ring))
  calc _ ≤ (A₁ : ℝ) * theta ^ 2 := h1
    _ ≤ (A₁ : ℝ) ^ 2 * theta ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ S.one_le_range two_ne_zero) (sq_nonneg _)
    _ = _ := by ring

/-- The weights have squared norm at most `(W ℓ)² h`. -/
theorem sum_wgt_sq_le (S : Scale A₁ b h ℓ) (hω : ω = 1 ∨ ω = -1) (hτ0 : 0 ≤ τ) (hτ : τ ≤ hi * √((h : ℝ) / b))
    (hu : ∑ r, u r ^ 2 ≤ 8 * ℓ ^ 2 * h) : ∑ r, wgt τ ω u r ^ 2 ≤ ((17 + hi ^ 2) * ℓ) ^ 2 * h := by
  have h1 : ∀ r ∈ (univ : Finset (Fin b)), wgt τ ω u r ^ 2 ≤ 2 * u r ^ 2 + τ ^ 2 / 2 := fun r _ => by
    have h2 : wgt τ ω u r ≤ |u r| + τ / 2 := wgt_le hω hτ0 r
    have h3 : 0 ≤ wgt τ ω u r := wgt_nonneg hω r
    calc wgt τ ω u r ^ 2 ≤ (|u r| + τ / 2) ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ ≤ 2 * |u r| ^ 2 + τ ^ 2 / 2 := by nlinarith [sq_nonneg (|u r| - τ / 2)]
      _ = _ := by rw [sq_abs]
  have h4 : ∑ r, wgt τ ω u r ^ 2 ≤ 2 * ∑ r, u r ^ 2 + b * (τ ^ 2 / 2) := by
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : b * τ ^ 2 ≤ hi ^ 2 * h := by
    have h6 : τ ^ 2 ≤ hi ^ 2 * ((h : ℝ) / b) := by
      calc τ ^ 2 ≤ (hi * √((h : ℝ) / b)) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
        _ = _ := by rw [mul_pow, ratio_sq S]
    calc (b : ℝ) * τ ^ 2 ≤ b * (hi ^ 2 * ((h : ℝ) / b)) := mul_le_mul_of_nonneg_left h6 S.b_pos.le
      _ = hi ^ 2 * h * (b / b) := by ring
      _ = _ := by rw [div_self S.b_pos.ne', mul_one]
  have h7 : 1 ≤ ℓ ^ 2 := one_le_pow₀ S.one_le
  have h8 : 16 * ℓ ^ 2 + hi ^ 2 / 2 ≤ ((17 + hi ^ 2) * ℓ) ^ 2 := by
    rw [mul_pow]
    have h9 : 17 + hi ^ 2 ≤ (17 + hi ^ 2) ^ 2 := by nlinarith [sq_nonneg hi]
    have h10 : hi ^ 2 / 2 ≤ hi ^ 2 * ℓ ^ 2 := by nlinarith [sq_nonneg hi]
    have h11 := mul_le_mul_of_nonneg_right h9 (sq_nonneg ℓ)
    linarith
  calc _ ≤ 2 * (8 * ℓ ^ 2 * h) + hi ^ 2 * h / 2 := by linarith
    _ = (16 * ℓ ^ 2 + hi ^ 2 / 2) * h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h8 S.h_pos.le

section General
variable {w : Fin b → ℝ} {R : ℝ}

omit [Tuning] in
/-- The sum of the weights, from their squared norm. -/
theorem sum_le_of_sq (hR : 0 ≤ R) (hw : ∑ r, w r ^ 2 ≤ R ^ 2 * h) : ∑ r, w r ≤ √(b : ℝ) * (R * √(h : ℝ)) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin b => (1 : ℝ)) w
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg b), Real.sq_sqrt (Nat.cast_nonneg h)]
  exact h1.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg b))

omit [Tuning] in
/-- The largest weight, from their squared norm. -/
theorem iSup_le_of_sq (hb : 0 < b) (hR : 0 ≤ R) (hw : ∑ r, w r ^ 2 ≤ R ^ 2 * h) : ⨆ r, w r ≤ R * √(h : ℝ) := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  refine ciSup_le fun r => (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)]
  exact (Finset.single_le_sum (f := fun r => w r ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans hw

/-- The reciprocal of the scale factor is at most `3 A₁ R / √(h/b)`. -/
theorem one_div_cap_le (S : Scale A₁ b h ℓ) (hR : 0 ≤ R) (hw0 : ∀ r, 0 < w r) (hw : ∑ r, w r ^ 2 ≤ R ^ 2 * h) :
    1 / cap h w ≤ 3 * (A₁ * R) / √((h : ℝ) / b) := by
  have hs := ratio_sqrt_pos S
  have h2 := sum_le_of_sq hR hw
  have h3 := iSup_le_of_sq S.pos hR hw
  have h4 := sqrt_mul_ratio_le S
  have h5 := ratio_sqrt_mul S
  refine (inv_cap_le S.pos S.h_pos' hw0).trans ?_
  rw [le_div_iff₀ hs]
  have h6 : (∑ r, w r) / h * √((h : ℝ) / b) ≤ R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ S.h_pos]
    calc (∑ r, w r) * √((h : ℝ) / b) ≤ √(b : ℝ) * (R * √(h : ℝ)) * √((h : ℝ) / b) := mul_le_mul_of_nonneg_right h2 hs.le
      _ = R * √(h : ℝ) * (√((h : ℝ) / b) * √(b : ℝ)) := by ring
      _ = R * h := by rw [h5, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg h)]
  have h8 : R ≤ A₁ * R := le_mul_of_one_le_left hR S.one_le_range
  have h7 : (⨆ r, w r) / theta * √((h : ℝ) / b) ≤ A₁ * R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ theta_pos]
    calc _ ≤ R * √(h : ℝ) * √((h : ℝ) / b) := mul_le_mul_of_nonneg_right h3 hs.le
      _ = R * (√(h : ℝ) * √((h : ℝ) / b)) := by ring
      _ ≤ R * (theta * A₁) := mul_le_mul_of_nonneg_left h4 hR
      _ = A₁ * R * theta := by ring
  calc _ = (∑ r, w r) / h * √((h : ℝ) / b) + (⨆ r, w r) / theta * √((h : ℝ) / b) := by ring
    _ ≤ 3 * (A₁ * R) := by linarith

end General

/-- The scale factor is at most `(2/lo) √(h/b)`. -/
theorem cap_wgt_le (S : Scale A₁ b h ℓ) (hlo : 0 < lo) (hτ : lo * √((h : ℝ) / b) ≤ τ) (hu : ∑ r, u r = 0) :
    cap h (wgt τ ω u) ≤ 2 / lo * √((h : ℝ) / b) := by
  have hs := ratio_sqrt_pos S
  have hb := S.b_pos
  have h3 : (h : ℝ) = √((h : ℝ) / b) ^ 2 * b := by rw [ratio_sq S, div_mul_cancel₀ _ hb.ne']
  have hτ0 : 0 < τ := (mul_pos hlo hs).trans_le hτ
  have h1 : 0 < (b : ℝ) * (lo * √((h : ℝ) / b)) / 2 := by positivity
  have h2 : (b : ℝ) * (lo * √((h : ℝ) / b)) / 2 ≤ ∑ r, wgt τ ω u r := by
    refine le_trans ?_ (le_sum_wgt hτ0.le hu)
    have := mul_le_mul_of_nonneg_left hτ hb.le
    linarith
  refine cap_le_left.trans ((div_le_div_of_nonneg_left S.h_pos.le h1 h2).trans (le_of_eq ?_))
  generalize √((h : ℝ) / b) = s at h1 h3 ⊢
  rw [div_eq_iff h1.ne', h3]
  field_simp

/-- One weight is at most `W ℓ² √(h/b)` plus the error of the response there. -/
theorem wgt_le_split (S : Scale A₁ b h ℓ) (hω : ω = 1 ∨ ω = -1) (hτ0 : 0 ≤ τ) (hτ : τ ≤ hi * √((h : ℝ) / b)) {v ζ : Fin b → ℝ}
    (hu : ∀ r, u r = v r + ζ r) (hv : ∀ r, |v r| ≤ 16 * ℓ ^ 2 * √((h : ℝ) / b)) (r : Fin b) :
    wgt τ ω u r ≤ (17 + hi ^ 2) * ℓ ^ 2 * √((h : ℝ) / b) + |ζ r| := by
  have h1 : wgt τ ω u r ≤ |u r| + τ / 2 := wgt_le hω hτ0 r
  have h2 : |u r| ≤ |v r| + |ζ r| := by rw [hu r]; exact abs_add_le _ _
  have h7 : 1 ≤ ℓ ^ 2 := one_le_pow₀ S.one_le
  have h3 : hi / 2 ≤ (1 + hi ^ 2) * ℓ ^ 2 := by
    have h4 : hi / 2 ≤ 1 + hi ^ 2 := by nlinarith [sq_nonneg (hi - 1 / 4)]
    have h5 : (1 + hi ^ 2) * 1 ≤ (1 + hi ^ 2) * ℓ ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
    linarith
  have h6 := mul_le_mul_of_nonneg_right h3 (ratio_sqrt_pos S).le
  have h8 := hv r
  calc wgt τ ω u r ≤ 16 * ℓ ^ 2 * √((h : ℝ) / b) + hi / 2 * √((h : ℝ) / b) + |ζ r| := by linarith
    _ ≤ 16 * ℓ ^ 2 * √((h : ℝ) / b) + (1 + hi ^ 2) * ℓ ^ 2 * √((h : ℝ) / b) + |ζ r| := by linarith
    _ = _ := by ring

end EchoFit.BlkD
