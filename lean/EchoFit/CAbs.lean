import EchoFit.CPsi
import EchoFit.CQuad
/-! # The term with the smoothed absolute value is negligible

`T = Σ_r ψ(S_r) v_r`. Its variance is at most `C h ℓ⁶` by Efron–Stein. Its mean is at most `C ℓ⁵ √h` because `ψ'` is an
odd function and its mean is small. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkC

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ : ℝ} {X Y : Fin b → Fin b → ℝ}

/-- The statistic with the smoothed absolute value. -/
noncomputable def TT (X Y : Fin b → Fin b → ℝ) (t τ : ℝ) (G : Finset (Fin b)) : ℝ :=
  ∑ r, psi τ (SS X t G r) * vv Y t G r

/-! ### Sizes of the smoothing scale -/

section Tau
variable {lo hi τ : ℝ} (S : Scale A₁ b h ℓ) (hlo : 0 < lo) (h1 : lo * √((h : ℝ) / b) ≤ τ)
include S hlo h1

theorem tau_pos : 0 < τ := (mul_pos hlo (Real.sqrt_pos.mpr S.ratio_pos)).trans_le h1

theorem ratio_div_sq_le : (h : ℝ) / b / τ ^ 2 ≤ 1 / lo ^ 2 := by
  have h3 : √((h : ℝ) / b) ^ 2 = (h : ℝ) / b := Real.sq_sqrt S.ratio_nonneg
  have h4 : 0 ≤ lo * √((h : ℝ) / b) := by positivity
  rw [div_le_div_iff₀ (pow_pos (tau_pos S hlo h1) 2) (by positivity), one_mul]
  calc (h : ℝ) / b * lo ^ 2 = (lo * √((h : ℝ) / b)) ^ 2 := by rw [mul_pow, h3]; ring
    _ ≤ _ := pow_le_pow_left₀ h4 h1 2

omit hlo h1 in
theorem sqrt_h_eq : √(h : ℝ) = √((h : ℝ) / b) * √(b : ℝ) := by
  rw [← Real.sqrt_mul S.ratio_nonneg, ratio_mul_b S]

omit hlo in
theorem lo_sqrt_le : lo * √(h : ℝ) ≤ τ * √(b : ℝ) := by
  rw [sqrt_h_eq S, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)

theorem ratio_div_cube_le : (h : ℝ) / b / τ ^ 3 * (1 / √(b : ℝ)) ≤ 1 / (lo ^ 3 * √(h : ℝ)) := by
  have h3 : √((h : ℝ) / b) ^ 2 = (h : ℝ) / b := Real.sq_sqrt S.ratio_nonneg
  have h4 : 0 ≤ lo * √((h : ℝ) / b) := by positivity
  have h5 : 0 < √(b : ℝ) := Real.sqrt_pos.mpr S.b_pos
  have h6 := tau_pos S hlo h1
  have h7 := sqrt_h_pos S
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (h : ℝ) / b * (lo ^ 3 * √(h : ℝ)) = (lo * √((h : ℝ) / b)) ^ 3 * √(b : ℝ) := by
        rw [sqrt_h_eq S]; linear_combination (- lo ^ 3 * √((h : ℝ) / b) * √(b : ℝ)) * h3
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h4 h1 3) h5.le

theorem tau_sq_le (h2 : τ ≤ hi * √((h : ℝ) / b)) : τ ^ 2 ≤ hi ^ 2 := by
  have h3 : √((h : ℝ) / b) ^ 2 = (h : ℝ) / b := Real.sq_sqrt S.ratio_nonneg
  calc τ ^ 2 ≤ (hi * √((h : ℝ) / b)) ^ 2 := pow_le_pow_left₀ (tau_pos S hlo h1).le h2 2
    _ = hi ^ 2 * ((h : ℝ) / b) := by rw [mul_pow, h3]
    _ ≤ hi ^ 2 * 1 := mul_le_mul_of_nonneg_left S.ratio_le_one (sq_nonneg _)
    _ = _ := mul_one _

end Tau

/-! ### Variance -/

omit [Tuning] in
/-- The second-order part of the change when `j` is added. -/
theorem remainder_sq_le (M : Mats b ℓ X Y) {τ : ℝ} (hτ : 0 < τ) (s v : Fin b → ℝ) :
    ∑ j, (∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r) ^ 2
      ≤ ℓ ^ 4 / τ ^ 2 * ∑ r, v r ^ 2 := by
  have h1 : ∀ j ∈ (univ : Finset (Fin b)),
      (∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r) ^ 2
        ≤ ℓ ^ 2 / τ ^ 2 * ∑ r, X r j ^ 2 * v r ^ 2 := by
    intro j _
    have h2 : |∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r|
        ≤ (∑ r, |X r j| * (|X r j| * |v r|)) / τ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (psi_taylor hτ (s r) (X r j)) (abs_nonneg _)).trans (le_of_eq ?_)
      rw [← sq_abs (X r j)]; ring
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun r => |X r j|) fun r => |X r j| * |v r|
    have h4 : ∑ r, (|X r j| * |v r|) ^ 2 = ∑ r, X r j ^ 2 * v r ^ 2 :=
      Finset.sum_congr rfl fun r _ => by rw [mul_pow, sq_abs, sq_abs]
    have h5 : ∑ r, |X r j| ^ 2 = ∑ r, X r j ^ 2 := Finset.sum_congr rfl fun r _ => sq_abs _
    rw [h4, h5] at h3
    have h6 : 0 ≤ ∑ r, X r j ^ 2 * v r ^ 2 := Finset.sum_nonneg fun r _ => by positivity
    calc _ = |∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r| ^ 2 := (sq_abs _).symm
      _ ≤ ((∑ r, |X r j| * (|X r j| * |v r|)) / τ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = (∑ r, |X r j| * (|X r j| * |v r|)) ^ 2 / τ ^ 2 := div_pow _ _ _
      _ ≤ (ℓ ^ 2 * ∑ r, X r j ^ 2 * v r ^ 2) / τ ^ 2 :=
          div_le_div_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_right (M.colX j) h6)) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h7 : ∑ r, ∑ j, X r j ^ 2 * v r ^ 2 ≤ ℓ ^ 2 * ∑ r, v r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (M.rowX r) (sq_nonneg _)
  calc _ ≤ ℓ ^ 2 / τ ^ 2 * (ℓ ^ 2 * ∑ r, v r ^ 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

omit [Tuning] in
/-- Sum over the points of the squared changes of `T`. -/
theorem TT_change (M : Mats b ℓ X Y) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (G : Finset (Fin b)) :
    ∑ j, (TT X Y t τ G - TT X Y t τ (insert j G)) ^ 2
      ≤ (8 * ℓ ^ 4 + 4 * ℓ ^ 6 / τ ^ 2) * aa t G + (4 * ℓ ^ 2 * τ ^ 2 + 4 * ℓ ^ 4) * b := by
  set s := SS X t G with hs
  set v := vv Y t G with hv
  have h1 : ∀ j ∈ (univ : Finset (Fin b)), (TT X Y t τ G - TT X Y t τ (insert j G)) ^ 2
      ≤ 4 * (∑ r, (gf (s r / τ) * v r) * X r j) ^ 2
        + 4 * (∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r) ^ 2
        + 4 * (∑ r, psi τ (s r) * Y j r) ^ 2 + 4 * ℓ ^ 4 := by
    intro j _
    by_cases hj : j ∈ G
    · rw [Finset.insert_eq_of_mem hj, sub_self, zero_pow two_ne_zero]; positivity
    · have e : TT X Y t τ G - TT X Y t τ (insert j G)
          = -((∑ r, (gf (s r / τ) * v r) * X r j)
              + (∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r)
              + (∑ r, psi τ (s r) * Y j r) + ∑ r, (psi τ (s r + X r j) - psi τ (s r)) * Y j r) := by
        unfold TT
        simp only [SS_insert X t hj, vv_insert Y t hj]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by rw [hs, hv]; ring
      have h2 : |∑ r, (psi τ (s r + X r j) - psi τ (s r)) * Y j r| ≤ ℓ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans (M.sum_abs_mul_le j))
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h3 := psi_lip τ (s r + X r j) (s r)
        rwa [add_sub_cancel_left] at h3
      have h3 : (∑ r, (psi τ (s r + X r j) - psi τ (s r)) * Y j r) ^ 2 ≤ ℓ ^ 4 := by
        calc _ = |∑ r, (psi τ (s r + X r j) - psi τ (s r)) * Y j r| ^ 2 := (sq_abs _).symm
          _ ≤ (ℓ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = _ := by ring
      rw [e]
      generalize (∑ r, (gf (s r / τ) * v r) * X r j) = a at *
      generalize (∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r) = c at *
      generalize (∑ r, psi τ (s r) * Y j r) = d at *
      generalize (∑ r, (psi τ (s r + X r j) - psi τ (s r)) * Y j r) = f at *
      nlinarith [sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (c - d), sq_nonneg (a - f), sq_nonneg (c - f),
        sq_nonneg (d - f)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv2 : ∑ r, v r ^ 2 ≤ ℓ ^ 2 * aa t G := M.sum_vv_sq t G
  have hs2 : ∑ r, s r ^ 2 ≤ ℓ ^ 2 * aa t G := M.sum_SS_sq t G
  have h4 : ∑ j, (∑ r, (gf (s r / τ) * v r) * X r j) ^ 2 ≤ ℓ ^ 4 * aa t G := by
    refine (M.XcT fun r => gf (s r / τ) * v r).trans ?_
    have h5 : ∑ r, (gf (s r / τ) * v r) ^ 2 ≤ ∑ r, v r ^ 2 := Finset.sum_le_sum fun r _ => by
      rw [mul_pow]
      have h6 : gf (s r / τ) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_gf_le _)
      exact mul_le_of_le_one_left (sq_nonneg _) h6
    calc _ ≤ ℓ ^ 2 * (ℓ ^ 2 * aa t G) := mul_le_mul_of_nonneg_left (h5.trans hv2) (sq_nonneg _)
      _ = _ := by ring
  have h7 : ∑ j, (∑ r, (psi τ (s r + X r j) - psi τ (s r) - X r j * gf (s r / τ)) * v r) ^ 2
      ≤ ℓ ^ 6 / τ ^ 2 * aa t G := by
    refine (remainder_sq_le M hτ s v).trans ?_
    calc _ ≤ ℓ ^ 4 / τ ^ 2 * (ℓ ^ 2 * aa t G) := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = _ := by ring
  have h8 : ∑ j, (∑ r, psi τ (s r) * Y j r) ^ 2 ≤ ℓ ^ 4 * aa t G + ℓ ^ 2 * τ ^ 2 * b := by
    refine (M.Yc fun r => psi τ (s r)).trans ?_
    have h9 : ∑ r, psi τ (s r) ^ 2 = (∑ r, s r ^ 2) + b * τ ^ 2 := by
      simp only [psi_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h9]
    calc _ ≤ ℓ ^ 2 * (ℓ ^ 2 * aa t G + b * τ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = _ := by ring
  calc _ ≤ 4 * (ℓ ^ 4 * aa t G) + 4 * (ℓ ^ 6 / τ ^ 2 * aa t G) + 4 * (ℓ ^ 4 * aa t G + ℓ ^ 2 * τ ^ 2 * b)
        + b * (4 * ℓ ^ 4) := by linarith
    _ = _ := by ring

/-- Constant of the variance bound. -/
noncomputable def cV (lo hi : ℝ) : ℝ := 4 * (3 + 1 / lo ^ 2 + hi ^ 2)

omit [Tuning] in
theorem one_le_cV (lo hi : ℝ) : 1 ≤ cV lo hi := by
  have h1 : 0 ≤ 1 / lo ^ 2 := by positivity
  have h2 := sq_nonneg hi
  unfold cV; linarith

theorem TT_var (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) {lo hi τ : ℝ} (hlo : 0 < lo) (h1 : lo * √((h : ℝ) / b) ≤ τ)
    (h2 : τ ≤ hi * √((h : ℝ) / b)) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => (TT X Y ((h : ℝ) / b) τ G
      - Ex (fun _ : Fin b => (h : ℝ) / b) (TT X Y ((h : ℝ) / b) τ)) ^ 2) ≤ cV lo hi * h * ℓ ^ 6 := by
  have hτ := tau_pos S hlo h1
  refine (var_le_of_sum S.ratio_nonneg S.ratio_le_one _ (TT_change M _ hτ)).trans ?_
  rw [Ex_add, Ex_const_mul, Ex_const]
  have h3 := Ex_aa_le S
  have h4 := ratio_mul_b S
  have h5 := S.ratio_nonneg
  have h6 := ratio_div_sq_le S hlo h1
  have h7 := tau_sq_le S hlo h1 h2
  have h8 := S.h_pos
  have h9 : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ S.one_le (by norm_num)
  have h10 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ S.one_le (by norm_num)
  have h11 : 0 ≤ ℓ ^ 6 := by positivity
  calc _ ≤ (h : ℝ) / b * ((8 * ℓ ^ 4 + 4 * ℓ ^ 6 / τ ^ 2) * h + (4 * ℓ ^ 2 * τ ^ 2 + 4 * ℓ ^ 4) * b) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) le_rfl) h5
    _ = h * (8 * ((h : ℝ) / b * ℓ ^ 4) + 4 * ((h : ℝ) / b / τ ^ 2 * ℓ ^ 6))
          + (4 * (ℓ ^ 2 * τ ^ 2) + 4 * ℓ ^ 4) * ((h : ℝ) / b * b) := by ring
    _ ≤ h * (8 * (1 * ℓ ^ 6) + 4 * (1 / lo ^ 2 * ℓ ^ 6)) + (4 * (ℓ ^ 6 * hi ^ 2) + 4 * ℓ ^ 6) * h := by
        rw [h4]
        have a1 : (h : ℝ) / b * ℓ ^ 4 ≤ 1 * ℓ ^ 6 := mul_le_mul S.ratio_le_one h9 (by positivity) zero_le_one
        have a2 : (h : ℝ) / b / τ ^ 2 * ℓ ^ 6 ≤ 1 / lo ^ 2 * ℓ ^ 6 := mul_le_mul_of_nonneg_right h6 h11
        have a3 : ℓ ^ 2 * τ ^ 2 ≤ ℓ ^ 6 * hi ^ 2 := mul_le_mul h10 h7 (by positivity) h11
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) h8.le) (mul_le_mul_of_nonneg_right (by linarith) h8.le)
    _ = _ := by unfold cV; ring

theorem TT_abs_sub (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) {lo hi τ : ℝ} (hlo : 0 < lo) (h1 : lo * √((h : ℝ) / b) ≤ τ)
    (h2 : τ ≤ hi * √((h : ℝ) / b)) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => |TT X Y ((h : ℝ) / b) τ G
      - Ex (fun _ : Fin b => (h : ℝ) / b) (TT X Y ((h : ℝ) / b) τ)|) ≤ cV lo hi * ℓ ^ 3 * √(h : ℝ) := by
  have hc := one_le_cV lo hi
  have hh := S.h_pos
  have hl := S.ℓ_pos
  refine (Ex_abs_le_sqrt (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) _).trans ?_
  refine (Real.sqrt_le_sqrt (TT_var S M hlo h1 h2)).trans ?_
  have h3 : cV lo hi * h * ℓ ^ 6 ≤ (cV lo hi * ℓ ^ 3) ^ 2 * h := by
    have h4 : 0 ≤ (h : ℝ) * ℓ ^ 6 := by positivity
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ cV lo hi) (by linarith : 0 ≤ cV lo hi - 1)) h4]
  refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end EchoFit.BlkC
