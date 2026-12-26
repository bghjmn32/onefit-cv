import EchoFit.EWgt
import EchoFit.EResp
import EchoFit.ERem
/-! # Sizes attached to one first group, and their change when one point is added -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkE

variable [Tuning] {A₁ : ℕ}

section Size
variable {b h : ℕ} {ℓ lo hi τ ω A₀ : ℝ} {φ : Finset (Fin b) → Fin b → ℝ}

/-- Weights of the second sampling step as a function of the first group. -/
noncomputable def wG (φ : Finset (Fin b) → Fin b → ℝ) (τ ω : ℝ) (G : Finset (Fin b)) : Fin b → ℝ := wgt τ ω (resp φ G)

/-- Scale factor of the second sampling step as a function of the first group. -/
noncomputable def cG (h : ℕ) (φ : Finset (Fin b) → Fin b → ℝ) (τ ω : ℝ) (G : Finset (Fin b)) : ℝ := cap h (wG φ τ ω G)

/-- Selection probabilities of the second sampling step as a function of the first group. -/
noncomputable def pG (h : ℕ) (φ : Finset (Fin b) → Fin b → ℝ) (τ ω : ℝ) (G : Finset (Fin b)) : Fin b → ℝ :=
  prob h (wG φ τ ω G)

/-- Standing assumptions. -/
structure Setup (A₁ : ℕ) (b h : ℕ) (ℓ lo hi τ ω A₀ : ℝ) (φ : Finset (Fin b) → Fin b → ℝ) : Prop where
  S : Scale A₁ b h ℓ
  lo_pos : 0 < lo
  le_τ : lo * √((h : ℝ) / b) ≤ τ
  τ_le : τ ≤ hi * √((h : ℝ) / b)
  sign : ω = 1 ∨ ω = -1
  tame : Tame φ A₀ ℓ (2 * h)
  move : BlockMove

/-- Constant in the bound on the squared weights. -/
noncomputable def cW (hi : ℝ) : ℝ := 16 + hi ^ 2 / 2

/-- Constant in the bound on the squared scale factor. -/
noncomputable def cC (lo : ℝ) : ℝ := 4 / lo ^ 2

omit [Tuning] in
theorem cW_nonneg (hi : ℝ) : 0 ≤ cW hi := by unfold cW; positivity
omit [Tuning] in
theorem cC_nonneg (lo : ℝ) : 0 ≤ cC lo := by unfold cC; positivity

namespace Setup
variable (U : Setup A₁ b h ℓ lo hi τ ω A₀ φ)
include U

theorem τ_pos : 0 < τ := (mul_pos U.lo_pos (Real.sqrt_pos.mpr U.S.ratio_pos)).trans_le U.le_τ

theorem w_pos (G : Finset (Fin b)) (r : Fin b) : 0 < wG φ τ ω G r := wgt_pos U.sign U.τ_pos r

theorem c_pos (G : Finset (Fin b)) : 0 < cG h φ τ ω G := cap_pos U.S.pos U.S.h_pos' (U.w_pos G)

theorem adm (G : Finset (Fin b)) : Adm h (pG h φ τ ω G) :=
  ⟨prob_nonneg fun r => (U.w_pos G r).le, prob_le fun r => (U.w_pos G r).le, sum_prob_le fun r => (U.w_pos G r).le⟩

theorem w_sq_le {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) : ∑ r, wG φ τ ω G r ^ 2 ≤ cW hi * (ℓ ^ 2 * h) := by
  have hb := U.S.b_pos
  have h1 : ∀ r, wG φ τ ω G r ^ 2 ≤ 2 * resp φ G r ^ 2 + τ ^ 2 / 2 := fun r => by
    have h2 : wG φ τ ω G r ≤ |resp φ G r| + τ / 2 := wgt_le U.sign U.τ_pos.le r
    have h3 := pow_le_pow_left₀ (U.w_pos G r).le h2 2
    nlinarith [sq_abs (resp φ G r), sq_nonneg (|resp φ G r| - τ / 2)]
  have h4 : τ ^ 2 ≤ hi ^ 2 * ((h : ℝ) / b) := by
    have h5 := pow_le_pow_left₀ U.τ_pos.le U.τ_le 2
    rwa [mul_pow, Real.sq_sqrt U.S.ratio_nonneg] at h5
  have h6 : (b : ℝ) * τ ^ 2 ≤ hi ^ 2 * h := by
    calc (b : ℝ) * τ ^ 2 ≤ b * (hi ^ 2 * ((h : ℝ) / b)) := mul_le_mul_of_nonneg_left h4 hb.le
      _ = _ := by field_simp
  have h7 := resp_sq_le U.move U.S U.tame hG
  have h8 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ U.S.one_le
  have h9 : hi ^ 2 * (h : ℝ) ≤ hi ^ 2 * (ℓ ^ 2 * h) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left U.S.h_pos.le h8) (sq_nonneg _)
  refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cW]
  nlinarith

theorem c_sq_le (G : Finset (Fin b)) : cG h φ τ ω G ^ 2 ≤ cC lo * ((h : ℝ) / b) := by
  have hb := U.S.b_pos
  have hlo := U.lo_pos
  have hc := U.c_pos G
  set s : ℝ := √((h : ℝ) / b) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr U.S.ratio_pos
  have hs2 : s ^ 2 = (h : ℝ) / b := Real.sq_sqrt U.S.ratio_nonneg
  have h1 : b * τ / 2 ≤ ∑ r, wG φ τ ω G r := le_sum_wgt U.τ_pos.le (sum_resp U.S.pos φ G)
  have h2 : 0 < ∑ r, wG φ τ ω G r := lt_of_lt_of_le (by have := U.τ_pos; positivity) h1
  have h3 : cG h φ τ ω G * ∑ r, wG φ τ ω G r ≤ h := (le_div_iff₀ h2).mp cap_le_left
  have h4 : cG h φ τ ω G * (b * (lo * s) / 2) ≤ h := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ h1) hc.le) h3
    have := mul_le_mul_of_nonneg_left U.le_τ hb.le
    linarith
  have h5 : (h : ℝ) = b * s ^ 2 := by rw [hs2]; field_simp
  have h6 : cG h φ τ ω G * lo ≤ 2 * s := by
    have h7 : (cG h φ τ ω G * lo) * (b * s) ≤ (2 * s) * (b * s) := by
      calc _ = 2 * (cG h φ τ ω G * (b * (lo * s) / 2)) := by ring
        _ ≤ 2 * h := by linarith
        _ = _ := by rw [h5]; ring
    exact le_of_mul_le_mul_right h7 (by positivity)
  have h8 := pow_le_pow_left₀ (mul_pos hc hlo).le h6 2
  rw [mul_pow, mul_pow, hs2] at h8
  rw [cC, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

omit U in
/-- Squared norm of the selection probabilities. -/
theorem p_sq_eq (G : Finset (Fin b)) : ∑ r, pG h φ τ ω G r ^ 2 = cG h φ τ ω G ^ 2 * ∑ r, wG φ τ ω G r ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by simp only [pG, prob, cG]; ring

theorem p_sq_le {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) :
    ∑ r, pG h φ τ ω G r ^ 2 ≤ cC lo * cW hi * (ℓ ^ 2 * (h * ((h : ℝ) / b))) := by
  rw [Setup.p_sq_eq G]
  refine (mul_le_mul (U.c_sq_le G) (U.w_sq_le hG) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (cC_nonneg lo) U.S.ratio_nonneg)).trans (le_of_eq (by ring))

theorem w_step {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) (v : Fin b) :
    ∑ r, (wG φ τ ω (insert v G) r - wG φ τ ω G r) ^ 2 ≤ ℓ ^ 2 :=
  (Finset.sum_le_sum fun r _ => sq_le_sq.mpr (abs_wgt_sub_le U.sign (resp φ G) (resp φ (insert v G)) r)).trans
    (resp_step_sq_le U.S.pos U.tame hG v)

/-- Change of the reciprocal scale factor when one point is added. -/
theorem inv_c_step {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) (v : Fin b) :
    |1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G| ≤ √(b : ℝ) * ℓ / h := by
  have hb := U.S.b_pos
  have hh := U.S.h_pos
  have hl := U.S.ℓ_pos
  refine (abs_inv_cap_sub_le (M := 2 * (ℓ / √(b : ℝ))) (L := ℓ) U.S.pos U.S.h_pos' (U.w_pos G) (U.w_pos (insert v G))
    (fun r => (abs_wgt_sub_le U.sign (resp φ G) (resp φ (insert v G)) r).trans (resp_step_le U.S.pos U.tame hG v r))
    hl.le (U.w_step hG v)).trans (max_le le_rfl ?_)
  have hs : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hb
  have hs2 : √(b : ℝ) * √(b : ℝ) = b := Real.mul_self_sqrt hb.le
  have h1 : 2 * (h : ℝ) ≤ theta * b := by linarith [U.S.h_ge, U.S.few_theta]
  rw [div_le_div_iff₀ theta_pos hh]
  calc 2 * (ℓ / √(b : ℝ)) * h = ℓ / √(b : ℝ) * (2 * h) := by ring
    _ ≤ ℓ / √(b : ℝ) * (theta * b) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ℓ * theta * (√(b : ℝ) * √(b : ℝ) / √(b : ℝ)) := by rw [hs2]; ring
    _ = √(b : ℝ) * ℓ * theta := by rw [mul_div_cancel_right₀ _ hs.ne']; ring

theorem inv_c_step_sq {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) (v : Fin b) :
    (1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G) ^ 2 * (h * ((h : ℝ) / b)) ≤ ℓ ^ 2 := by
  have hb := U.S.b_pos
  have hh := U.S.h_pos
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (U.inv_c_step hG v) 2
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hb.le] at h1
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Change of the selection probabilities when one point is added, in units of the new scale factor. -/
theorem p_step {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) (v : Fin b) :
    ∑ r, (pG h φ τ ω (insert v G) r - pG h φ τ ω G r) ^ 2
      ≤ 2 * (1 + cC lo * cW hi) * ℓ ^ 4 * cG h φ τ ω (insert v G) ^ 2 := by
  set c := cG h φ τ ω G with hc
  set c' := cG h φ τ ω (insert v G) with hc'
  have hc0 : 0 < c := U.c_pos G
  have hc0' : 0 < c' := U.c_pos (insert v G)
  have hP : 0 ≤ cC lo * cW hi := mul_nonneg (cC_nonneg lo) (cW_nonneg hi)
  have e : ∀ r, pG h φ τ ω (insert v G) r - pG h φ τ ω G r
      = c' * ((wG φ τ ω (insert v G) r - wG φ τ ω G r) - (1 / c' - 1 / c) * pG h φ τ ω G r) := fun r => by
    have h1 : pG h φ τ ω (insert v G) r = c' * wG φ τ ω (insert v G) r := rfl
    have h2 : pG h φ τ ω G r = c * wG φ τ ω G r := rfl
    rw [h1, h2]; field_simp; ring
  have h1 : ∀ r, (pG h φ τ ω (insert v G) r - pG h φ τ ω G r) ^ 2
      ≤ c' ^ 2 * (2 * (wG φ τ ω (insert v G) r - wG φ τ ω G r) ^ 2 + 2 * (1 / c' - 1 / c) ^ 2 * pG h φ τ ω G r ^ 2) :=
    fun r => by
      rw [e r, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [sq_nonneg ((wG φ τ ω (insert v G) r - wG φ τ ω G r) + (1 / c' - 1 / c) * pG h φ τ ω G r)]
  refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := U.w_step hG v
  have h3 : (1 / c' - 1 / c) ^ 2 * ∑ r, pG h φ τ ω G r ^ 2 ≤ cC lo * cW hi * ℓ ^ 4 := by
    calc _ ≤ (1 / c' - 1 / c) ^ 2 * (cC lo * cW hi * (ℓ ^ 2 * (h * ((h : ℝ) / b)))) :=
          mul_le_mul_of_nonneg_left (U.p_sq_le hG) (sq_nonneg _)
      _ = cC lo * cW hi * ℓ ^ 2 * ((1 / c' - 1 / c) ^ 2 * (h * ((h : ℝ) / b))) := by ring
      _ ≤ cC lo * cW hi * ℓ ^ 2 * ℓ ^ 2 := mul_le_mul_of_nonneg_left (U.inv_c_step_sq hG v) (by positivity)
      _ = _ := by ring
  have h4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ U.S.one_le (by norm_num)
  calc _ ≤ c' ^ 2 * (2 * ℓ ^ 4 + 2 * (cC lo * cW hi * ℓ ^ 4)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = _ := by ring

end Setup

end Size

end EchoFit.BlkE
