import EchoFit.Facts
/-! # The smoothed absolute value: bounds in one variable

`qf u = 1/√(u²+1)` and `gf u = u/√(u²+1)`, the derivative of `√(u²+1)`. The smoothed absolute value of scale `τ`
is `τ √((u/τ)²+1)`. -/

namespace EchoFit.BlkC

/-- `1 / √(u² + 1)`. -/
noncomputable def qf (u : ℝ) : ℝ := (√(u ^ 2 + 1))⁻¹

/-- `u / √(u² + 1)`, the derivative of `√(u² + 1)`. -/
noncomputable def gf (u : ℝ) : ℝ := u * qf u

theorem sqrt1_pos (u : ℝ) : 0 < √(u ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)

theorem qf_pos (u : ℝ) : 0 < qf u := inv_pos.mpr (sqrt1_pos u)

theorem qf_le_one (u : ℝ) : qf u ≤ 1 := by
  unfold qf
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
  nlinarith [sq_nonneg u]

theorem qf_sq (u : ℝ) : qf u ^ 2 * (u ^ 2 + 1) = 1 := by
  unfold qf
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem gf_neg (u : ℝ) : gf (-u) = - gf u := by
  unfold gf qf; rw [neg_sq]; ring

theorem abs_gf_le (u : ℝ) : |gf u| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.mpr ?_
  have h := qf_sq u
  unfold gf
  nlinarith [sq_nonneg (qf u)]

theorem hasDerivAt_sqrt1 (u : ℝ) : HasDerivAt (fun u : ℝ => √(u ^ 2 + 1)) (gf u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2 + 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const 1
  have h2 := h1.sqrt (by positivity : u ^ 2 + 1 ≠ 0)
  convert h2 using 1
  unfold gf qf
  have := (sqrt1_pos u).ne'
  field_simp

theorem hasDerivAt_qf (u : ℝ) : HasDerivAt qf (-(u * qf u ^ 3)) u := by
  have h : HasDerivAt qf _ u := (hasDerivAt_sqrt1 u).inv (sqrt1_pos u).ne'
  refine h.congr_deriv ?_
  unfold gf qf
  have := (sqrt1_pos u).ne'
  field_simp

theorem hasDerivAt_gf (u : ℝ) : HasDerivAt gf (qf u ^ 3) u := by
  have h : HasDerivAt gf (1 * qf u + u * -(u * qf u ^ 3)) u := (hasDerivAt_id u).mul (hasDerivAt_qf u)
  refine h.congr_deriv ?_
  linear_combination (- qf u) * qf_sq u

theorem hasDerivAt_g1 (u : ℝ) : HasDerivAt (fun u => qf u ^ 3) (-(3 * u * qf u ^ 5)) u := by
  have h : HasDerivAt (fun u => qf u ^ 3) _ u := (hasDerivAt_qf u).pow 3
  refine h.congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_g2 (u : ℝ) :
    HasDerivAt (fun u => -(3 * u * qf u ^ 5)) (-(3 * qf u ^ 5) + 15 * u ^ 2 * qf u ^ 7) u := by
  have h1 : HasDerivAt (fun u : ℝ => 3 * u) (3 * 1) u := (hasDerivAt_id u).const_mul 3
  have h2 : HasDerivAt (fun u => qf u ^ 5) (((5 : ℕ) : ℝ) * qf u ^ (5 - 1) * -(u * qf u ^ 3)) u := (hasDerivAt_qf u).pow 5
  have h : HasDerivAt (fun u => -(3 * u * qf u ^ 5)) _ u := (h1.mul h2).neg
  refine h.congr_deriv ?_
  push_cast; ring

theorem abs_g3_le (u : ℝ) : |-(3 * qf u ^ 5) + 15 * u ^ 2 * qf u ^ 7| ≤ 18 := by
  have h1 := qf_pos u; have h2 := qf_le_one u; have h3 := qf_sq u
  have h5 : qf u ^ 5 ≤ 1 := pow_le_one₀ h1.le h2
  have h5' : 0 ≤ qf u ^ 5 := by positivity
  have h4 : u ^ 2 * qf u ^ 2 ≤ 1 := by nlinarith [sq_nonneg (qf u)]
  have h4' : 0 ≤ u ^ 2 * qf u ^ 2 := by positivity
  have e : -(3 * qf u ^ 5) + 15 * u ^ 2 * qf u ^ 7 = qf u ^ 5 * (15 * (u ^ 2 * qf u ^ 2) - 3) := by ring
  rw [e, abs_mul, abs_of_nonneg h5']
  have h6 : |15 * (u ^ 2 * qf u ^ 2) - 3| ≤ 18 := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ 1 * 18 := mul_le_mul h5 h6 (abs_nonneg _) zero_le_one
    _ = 18 := by norm_num

/-! ### Remainders -/

/-- A function that vanishes at zero and has a derivative of size at most `M |x|ⁿ` is at most `M |x|ⁿ⁺¹`. -/
theorem abs_le_of_deriv {f f' : ℝ → ℝ} {M : ℝ} {n : ℕ} (hM : 0 ≤ M) (h0 : f 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x, |f' x| ≤ M * |x| ^ n) (y : ℝ) : |f y| ≤ M * |y| ^ (n + 1) := by
  have h := (convex_closedBall (0 : ℝ) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (C := M * |y| ^ n) (x := 0) (y := y) (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hb x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (by simpa using hx) n) hM))
    (by simp) (by simp)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc _ ≤ _ := h
    _ = _ := by ring

theorem lip_of_deriv {f f' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ M) (x y : ℝ) :
    |f y - f x| ≤ M * |y - x| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := M) (x := x) (y := y)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => hb x) (Set.mem_univ _) (Set.mem_univ _)
  simpa only [Real.norm_eq_abs] using h

theorem gf_lip (x y : ℝ) : |gf y - gf x| ≤ |y - x| := by
  have h := lip_of_deriv (M := 1) hasDerivAt_gf (fun x => by
    rw [abs_of_nonneg (by have := qf_pos x; positivity)]
    exact pow_le_one₀ (qf_pos x).le (qf_le_one x)) x y
  simpa using h

theorem sqrt1_second (s x : ℝ) : |√((s + x) ^ 2 + 1) - √(s ^ 2 + 1) - x * gf s| ≤ |x| ^ 2 := by
  have h := abs_le_of_deriv (f := fun x => √((s + x) ^ 2 + 1) - √(s ^ 2 + 1) - x * gf s)
    (f' := fun x => gf (s + x) - gf s) (M := 1) (n := 1) zero_le_one (by simp) (fun x => by
      have h1 := (hasDerivAt_sqrt1 (s + x)).comp_const_add s x
      have h2 : HasDerivAt (fun x => √((s + x) ^ 2 + 1) - √(s ^ 2 + 1) - x * gf s) (gf (s + x) - 1 * gf s) x :=
        (h1.sub_const (√(s ^ 2 + 1))).sub ((hasDerivAt_id x).mul_const (gf s))
      exact h2.congr_deriv (by ring)) (fun x => by
      have := gf_lip s (s + x)
      simpa using this) x
  simpa using h

/-- Third-order remainder of the difference of the values at `u + y` and `u - y`. -/
theorem gf_third (u y : ℝ) : |gf (u + y) - gf (u - y) - 2 * y * qf u ^ 3| ≤ 36 * |y| ^ 3 := by
  have h1 : ∀ y, |qf (u + y) ^ 3 + qf (u - y) ^ 3 - 2 * qf u ^ 3| ≤ 36 * |y| ^ 2 := by
    refine abs_le_of_deriv (f := fun y => qf (u + y) ^ 3 + qf (u - y) ^ 3 - 2 * qf u ^ 3)
      (f' := fun y => -(3 * (u + y) * qf (u + y) ^ 5) - -(3 * (u - y) * qf (u - y) ^ 5)) (n := 1) (by norm_num)
      (by simp; ring) (fun x => ?_) (fun x => ?_)
    · have h2 := (hasDerivAt_g1 (u + x)).comp_const_add u x
      have h3 := (hasDerivAt_g1 (u - x)).comp_const_sub u x
      have h4 : HasDerivAt (fun y => qf (u + y) ^ 3 + qf (u - y) ^ 3 - 2 * qf u ^ 3) _ x :=
        (h2.add h3).sub_const (2 * qf u ^ 3)
      exact h4.congr_deriv (by ring)
    · have h2 := lip_of_deriv hasDerivAt_g2 abs_g3_le (u - x) (u + x)
      refine h2.trans (le_of_eq ?_)
      rw [show u + x - (u - x) = 2 * x by ring, abs_mul, abs_two]; ring
  refine abs_le_of_deriv (f := fun y => gf (u + y) - gf (u - y) - 2 * y * qf u ^ 3)
      (f' := fun y => qf (u + y) ^ 3 + qf (u - y) ^ 3 - 2 * qf u ^ 3) (n := 2) (by norm_num)
      (by simp) (fun x => ?_) h1 y
  have h2 := (hasDerivAt_gf (u + x)).comp_const_add u x
  have h3 := (hasDerivAt_gf (u - x)).comp_const_sub u x
  have h4 : HasDerivAt (fun y => gf (u + y) - gf (u - y) - 2 * y * qf u ^ 3)
      (qf (u + x) ^ 3 - -(qf (u - x) ^ 3) - 2 * 1 * qf u ^ 3) x :=
    (h2.sub h3).sub (((hasDerivAt_id x).const_mul 2).mul_const (qf u ^ 3))
  exact h4.congr_deriv (by ring)

/-! ### The smoothed absolute value of scale `τ` -/

theorem psi_scale {τ : ℝ} (hτ : 0 < τ) (u : ℝ) : psi τ u = τ * √((u / τ) ^ 2 + 1) := by
  have h : u ^ 2 + τ ^ 2 = τ ^ 2 * ((u / τ) ^ 2 + 1) := by field_simp
  rw [psi, h, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]

theorem psi_nonneg (τ u : ℝ) : 0 ≤ psi τ u := Real.sqrt_nonneg _

theorem psi_sq (τ u : ℝ) : psi τ u ^ 2 = u ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)

theorem psi_sub_le (τ u v : ℝ) : psi τ u ≤ psi τ v + |u - v| := by
  have h1 := abs_le_psi τ v
  have h2 := psi_nonneg τ v
  have h3 := psi_sq τ v
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h4 : v * (u - v) ≤ psi τ v * |u - v| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)))
  nlinarith [sq_abs (u - v)]

/-- The smoothed absolute value is `1`-Lipschitz. -/
theorem psi_lip (τ u v : ℝ) : |psi τ u - psi τ v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [psi_sub_le τ u v]
  · have := psi_sub_le τ v u; rw [abs_sub_comm] at this; linarith

/-- First-order expansion of the smoothed absolute value. -/
theorem psi_taylor {τ : ℝ} (hτ : 0 < τ) (s x : ℝ) : |psi τ (s + x) - psi τ s - x * gf (s / τ)| ≤ x ^ 2 / τ := by
  have h := sqrt1_second (s / τ) (x / τ)
  have e : psi τ (s + x) - psi τ s - x * gf (s / τ)
      = τ * (√((s / τ + x / τ) ^ 2 + 1) - √((s / τ) ^ 2 + 1) - x / τ * gf (s / τ)) := by
    rw [psi_scale hτ, psi_scale hτ, add_div]
    have : x = τ * (x / τ) := by field_simp
    linear_combination (- gf (s / τ)) * this
  rw [e, abs_mul, abs_of_pos hτ]
  calc _ ≤ τ * |x / τ| ^ 2 := mul_le_mul_of_nonneg_left h hτ.le
    _ = x ^ 2 / τ := by rw [sq_abs]; field_simp

/-- The same expansion about the other end point. -/
theorem psi_taylor' {τ : ℝ} (hτ : 0 < τ) (s x : ℝ) :
    |psi τ (s + x) - psi τ s - x * gf ((s + x) / τ)| ≤ x ^ 2 / τ := by
  have h := psi_taylor hτ (s + x) (-x)
  rw [neg_sq, add_neg_cancel_right] at h
  rw [abs_sub_comm] at h
  refine (le_of_eq ?_).trans h
  congr 1; ring

/-- Third-order remainder at scale `τ`. -/
theorem gf_third_scaled {τ : ℝ} (hτ : 0 < τ) (u y : ℝ) :
    |gf ((u + y) / τ) - gf ((u - y) / τ) - 2 * (y / τ) * qf (u / τ) ^ 3| ≤ 36 * (|y| ^ 3 / τ ^ 3) := by
  have h := gf_third (u / τ) (y / τ)
  rw [add_div, sub_div]
  refine h.trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hτ, div_pow]

end EchoFit.BlkC
