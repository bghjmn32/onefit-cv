import EchoFit.Cube
/-! # Elementary facts on the sizes, the weights and the selection probabilities -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable {A₁ : ℕ}

namespace Scale
variable [Tuning] {b h : ℕ} {ℓ : ℝ} (S : Scale A₁ b h ℓ)
include S

theorem small : (h : ℝ) ^ 2 ≤ A₁ * b :=
  S.small_theta.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ theta_pos.le theta_lt_one.le)) (Nat.cast_nonneg _))

theorem few : 30 * (h : ℝ) ≤ b :=
  S.few_theta.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) theta_lt_one.le)

theorem b_pos : (0 : ℝ) < b := by exact_mod_cast S.pos

theorem one_le_log : 1 ≤ Real.log (Real.exp 1 * b) := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast S.pos
  rw [Real.log_mul (Real.exp_pos 1).ne' S.b_pos.ne', Real.log_exp]
  linarith [Real.log_nonneg hb]

theorem h_ge : (30 : ℝ) ≤ h := by linarith [S.one_le_log, S.big]
theorem h_pos : (0 : ℝ) < h := by linarith [S.h_ge]
theorem h_pos' : 0 < h := by exact_mod_cast S.h_pos
theorem b_ge : (900 : ℝ) ≤ b := by linarith [S.h_ge, S.few]
theorem one_le_range : (1 : ℝ) ≤ A₁ := by exact_mod_cast S.range
theorem range_pos : (0 : ℝ) < A₁ := zero_lt_one.trans_le S.one_le_range

/-- The selection probability `h / b` is at most `A₁ / h`. -/
theorem ratio_le_inv : (h : ℝ) / b ≤ A₁ / h := by
  rw [div_le_div_iff₀ S.b_pos S.h_pos]; nlinarith [S.small]

theorem sq_div_le : (h : ℝ) ^ 2 / b ≤ A₁ := (div_le_iff₀ S.b_pos).mpr S.small

theorem mul_ratio_le : (h : ℝ) * ((h : ℝ) / b) ≤ A₁ := by rw [← mul_div_assoc, ← sq]; exact S.sq_div_le

theorem ratio_le : (h : ℝ) / b ≤ 1 / 30 := by
  rw [div_le_div_iff₀ S.b_pos (by norm_num)]; linarith [S.few]

theorem ratio_pos : 0 < (h : ℝ) / b := div_pos S.h_pos S.b_pos
theorem ratio_nonneg : 0 ≤ (h : ℝ) / b := S.ratio_pos.le
theorem ratio_le_one : (h : ℝ) / b ≤ 1 := S.ratio_le.trans (by norm_num)
theorem ℓ_pos : 0 < ℓ := zero_lt_one.trans_le S.one_le
theorem two_h_lt : 2 * h < b := by
  have : (2 : ℝ) * h < b := by linarith [S.h_ge, S.few]
  exact_mod_cast this

end Scale

section Weights
variable {b : ℕ} {τ ω : ℝ} {u : Fin b → ℝ}

theorem abs_le_psi (τ u : ℝ) : |u| ≤ psi τ u := Real.abs_le_sqrt (by nlinarith [sq_nonneg τ])
theorem psi_le {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) : psi τ u ≤ |u| + τ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs u, mul_nonneg (abs_nonneg u) hτ]
theorem le_psi {τ : ℝ} (_hτ : 0 ≤ τ) (u : ℝ) : τ ≤ psi τ u := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg u])

theorem abs_sign_mul (hω : ω = 1 ∨ ω = -1) (x : ℝ) : |ω * x| = |x| := by rcases hω with h | h <;> simp [h]
theorem sign_sq (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by rcases hω with h | h <;> simp [h]

theorem wgt_nonneg (hω : ω = 1 ∨ ω = -1) (r : Fin b) : 0 ≤ wgt τ ω u r := by
  have h1 := abs_le_psi τ (u r)
  have h2 := neg_abs_le (ω * u r)
  rw [abs_sign_mul hω] at h2
  unfold wgt; linarith

theorem wgt_pos (hω : ω = 1 ∨ ω = -1) (hτ : 0 < τ) (r : Fin b) : 0 < wgt τ ω u r := by
  have h1 : |u r| < psi τ (u r) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith)
  have h2 := neg_abs_le (ω * u r)
  rw [abs_sign_mul hω] at h2
  unfold wgt; linarith

theorem wgt_le (hω : ω = 1 ∨ ω = -1) (hτ : 0 ≤ τ) (r : Fin b) : wgt τ ω u r ≤ |u r| + τ / 2 := by
  have h1 := psi_le hτ (u r)
  have h2 := le_abs_self (ω * u r)
  rw [abs_sign_mul hω] at h2
  unfold wgt; linarith

/-- The weights have a sum of at least `b τ / 2` when the responses are centred. -/
theorem le_sum_wgt (hτ : 0 ≤ τ) (hu : ∑ r, u r = 0) : b * τ / 2 ≤ ∑ r, wgt τ ω u r := by
  have h1 : ∑ r, wgt τ ω u r = (∑ r, psi τ (u r)) / 2 := by
    unfold wgt
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_zero, add_zero]
  have h2 : ∑ _r : Fin b, τ ≤ ∑ r, psi τ (u r) := Finset.sum_le_sum fun r _ => le_psi hτ _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [h1]; linarith

/-- The product of the sign and the weight splits into the linear part and the signed absolute value. -/
theorem sign_mul_wgt (hω : ω = 1 ∨ ω = -1) (r : Fin b) : ω * wgt τ ω u r = (u r + ω * psi τ (u r)) / 2 := by
  have := sign_sq hω
  unfold wgt; linear_combination (u r / 2) * this

variable [Tuning] {h : ℕ} {w : Fin b → ℝ}

omit [Tuning] in
theorem le_iSup_wgt (w : Fin b → ℝ) (r : Fin b) : w r ≤ ⨆ r, w r := le_ciSup (Set.finite_range w).bddAbove r

omit [Tuning] in
theorem iSup_nonneg' (hw : ∀ r, 0 ≤ w r) : 0 ≤ ⨆ r, w r := Real.iSup_nonneg hw

theorem cap_nonneg (hw : ∀ r, 0 ≤ w r) : 0 ≤ cap h w :=
  le_min (div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r _ => hw r))
    (div_nonneg theta_pos.le (iSup_nonneg' hw))

theorem cap_pos (hb : 0 < b) (hh : 0 < h) (hw : ∀ r, 0 < w r) : 0 < cap h w := by
  have hne : (univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  have h1 : 0 < ∑ r, w r := Finset.sum_pos (fun r _ => hw r) hne
  have h2 : 0 < ⨆ r, w r := (hw ⟨0, hb⟩).trans_le (le_iSup_wgt w _)
  exact lt_min (div_pos (by exact_mod_cast hh) h1) (div_pos theta_pos h2)

theorem cap_le_left : cap h w ≤ (h : ℝ) / ∑ r, w r := min_le_left _ _

theorem prob_nonneg (hw : ∀ r, 0 ≤ w r) (r : Fin b) : 0 ≤ prob h w r := mul_nonneg (cap_nonneg hw) (hw r)

theorem prob_le (hw : ∀ r, 0 ≤ w r) (r : Fin b) : prob h w r ≤ theta := by
  have h1 : prob h w r ≤ theta / (⨆ r, w r) * w r := mul_le_mul_of_nonneg_right (min_le_right _ _) (hw r)
  refine h1.trans ?_
  rcases (iSup_nonneg' hw).eq_or_lt with h2 | h2
  · rw [← h2, div_zero, zero_mul]; exact theta_pos.le
  · rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (le_iSup_wgt w r) theta_pos.le

theorem prob_le_one (hw : ∀ r, 0 ≤ w r) (r : Fin b) : prob h w r ≤ 1 := (prob_le hw r).trans theta_lt_one.le

theorem sum_prob_le (hw : ∀ r, 0 ≤ w r) : ∑ r, prob h w r ≤ h := by
  unfold prob
  rw [← Finset.mul_sum]
  rcases (Finset.sum_nonneg fun r (_ : r ∈ univ) => hw r).eq_or_lt with h2 | h2
  · rw [← h2, mul_zero]; exact Nat.cast_nonneg _
  · exact (mul_le_mul_of_nonneg_right cap_le_left h2.le).trans (le_of_eq (div_mul_cancel₀ _ h2.ne'))

/-- The reciprocal of the scale factor. -/
theorem inv_cap_le (hb : 0 < b) (hh : 0 < h) (hw : ∀ r, 0 < w r) :
    1 / cap h w ≤ (∑ r, w r) / h + (⨆ r, w r) / theta := by
  have hne : (univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  have h1 : 0 < ∑ r, w r := Finset.sum_pos (fun r _ => hw r) hne
  have h2 : 0 < ⨆ r, w r := (hw ⟨0, hb⟩).trans_le (le_iSup_wgt w _)
  have h3 : (0 : ℝ) < h := by exact_mod_cast hh
  unfold cap
  rcases min_cases ((h : ℝ) / ∑ r, w r) (theta / ⨆ r, w r) with ⟨h4, _⟩ | ⟨h4, _⟩
  · rw [h4, one_div_div]; exact le_add_of_nonneg_right (div_pos h2 theta_pos).le
  · rw [h4, one_div_div]; exact le_add_of_nonneg_left (div_pos h1 h3).le

end Weights

/-- The centred response has mean zero. -/
theorem sum_resp {b : ℕ} (hb : 0 < b) (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) : ∑ r, resp φ G r = 0 := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold resp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hb', sub_self]

end EchoFit
