import OpenInterp.RatioI
/-! # Values of the factor

`√(1 + r_5(3.92)) > 1.573`, `√(1 + r_10(9)) > 2.076`, and `r_K(x) → 1` as `x → 0`. -/
open Finset Filter Topology

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-- With `q = e^{-x/(K-1)}`: `r_K(x) ≥ x q (1 + q^{2(K-2)})`. -/
lemma rK_lower {K : ℕ} (hK : 2 ≤ K) {x q : ℝ} (hx : 0 < x) (hq0 : 0 ≤ q) (hq : q ≤ Real.exp (-(x / ((K : ℝ) - 1)))) :
    x * (q * (1 + q ^ (2 * (K - 2)))) ≤ rK K x := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.exp (-(x / ((K : ℝ) - 1))) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; exact Real.exp_pos _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp (((K : ℝ) - 2) / (K - 1) * x) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; exact Real.exp_pos _
  have e1 : Q ^ (2 * (K - 2)) = (P ^ 2)⁻¹ := by
    rw [hQ, hP, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1; push_cast [Nat.cast_sub hK]; field_simp
  have e2 : Real.exp x = P / Q := by
    rw [hQ, hP, ← Real.exp_sub]; congr 1; field_simp; ring
  have h1 : x * (q * (1 + q ^ (2 * (K - 2)))) ≤ x * (Q * (1 + Q ^ (2 * (K - 2)))) := by
    rw [← hQ] at hq
    gcongr
  have h2 : 1 < P / Q := by rw [← e2]; exact Real.one_lt_exp_iff.2 hx
  have h3 : Real.sinh x ≤ P / Q / 2 := by
    rw [Real.sinh_eq, e2]; linarith [Real.exp_pos (-x)]
  have h4 : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  refine h1.trans ?_
  unfold rK
  rw [le_div_iff₀ h4, Real.cosh_eq, Real.exp_neg, ← hP, e1]
  calc x * (Q * (1 + (P ^ 2)⁻¹)) * Real.sinh x ≤ x * (Q * (1 + (P ^ 2)⁻¹)) * (P / Q / 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = x * ((P + P⁻¹) / 2) := by field_simp

/-- Five folds. -/
theorem sqrt_rK_five : 1.573 < √(1 + rK 5 3.92) := by
  have h1 : (0.3751 : ℝ) ≤ Real.exp (-(3.92 / (((5 : ℕ) : ℝ) - 1))) := by
    have e : -(3.92 / (((5 : ℕ) : ℝ) - 1)) = 0.02 - 1 := by norm_num
    have a := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.02 by norm_num)
    have b := Real.exp_one_lt_d9
    rw [e, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    norm_num at a b ⊢
    linarith
  have h2 := rK_lower (K := 5) (by norm_num) (x := 3.92) (by norm_num) (by norm_num) h1
  refine Real.lt_sqrt_of_sq_lt ?_
  norm_num at h2 ⊢
  linarith

/-- Ten folds. -/
theorem sqrt_rK_ten : 2.076 < √(1 + rK 10 9) := by
  have h1 : (0.3678 : ℝ) ≤ Real.exp (-(9 / (((10 : ℕ) : ℝ) - 1))) := by
    have e : -(9 / (((10 : ℕ) : ℝ) - 1)) = -1 := by norm_num
    have b := Real.exp_one_lt_d9
    rw [e, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    norm_num at b ⊢
    linarith
  have h2 := rK_lower (K := 10) (by norm_num) (x := 9) (by norm_num) (by norm_num) h1
  refine Real.lt_sqrt_of_sq_lt ?_
  norm_num at h2 ⊢
  linarith

/-- `r_K(x) → 1` as `x → 0`. -/
theorem rK_tendsto_one (K : ℕ) : Tendsto (rK K) (𝓝[≠] 0) (𝓝 1) := by
  have d := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  rw [Real.cosh_zero] at d
  have c : Tendsto (fun x : ℝ => Real.cosh (((K : ℝ) - 2) / (K - 1) * x)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun x : ℝ => Real.cosh (((K : ℝ) - 2) / (K - 1) * x) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [mul_zero, Real.cosh_zero] at h
  have h := c.div d one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  have hs : Real.sinh x ≠ 0 := fun e => hx' (Real.sinh_eq_zero.1 e)
  show Real.cosh (((K : ℝ) - 2) / (K - 1) * x) / (x⁻¹ • (Real.sinh (0 + x) - Real.sinh 0)) = _
  rw [zero_add, Real.sinh_zero, sub_zero, smul_eq_mul]
  unfold rK
  field_simp

end OpenInterp
#print axioms OpenInterp.sqrt_rK_five
#print axioms OpenInterp.sqrt_rK_ten
#print axioms OpenInterp.rK_tendsto_one
