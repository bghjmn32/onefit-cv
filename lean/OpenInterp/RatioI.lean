import OpenInterp.ChooseI
/-! # The factor for many data points

`ratioS K b s_b → r_K(x) = x cosh((K-2)x/(K-1)) / sinh x` as the fold size `b` grows, whenever `L sinh² s_b → x`; in
particular for `s_b = √(x / L)`. -/
open Finset Filter Topology

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

open CovC

variable {K : ℕ}

/-- The limit written with exponentials. -/
lemma rK_exp (hK : 2 ≤ K) {x : ℝ} (hx : 0 < x) :
    x * Real.exp (x / ((K : ℝ) - 1)) * (Real.exp (2 * (x / ((K : ℝ) - 1))) ^ (K - 2) + 1)
      / (Real.exp (2 * (x / ((K : ℝ) - 1))) ^ (K - 1) - 1) = rK K x := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp (x / ((K : ℝ) - 1)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp (((K : ℝ) - 2) / (K - 1) * x) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact Real.exp_pos _
  have P0 : 0 < P := by rw [hP]; exact Real.exp_pos _
  have e1 : Real.exp (2 * (x / ((K : ℝ) - 1))) ^ (K - 2) = P ^ 2 := by
    rw [hP, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Nat.cast_sub hK]
    congr 1; push_cast; field_simp
  have e2 : Real.exp x = A * P := by
    rw [hA, hP, ← Real.exp_add]; congr 1; field_simp; ring
  have e3 : Real.exp (2 * (x / ((K : ℝ) - 1))) ^ (K - 1) = (A * P) ^ 2 := by
    rw [← e2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ K)]
    congr 1; push_cast; field_simp
  have h1 : 1 < A * P := by rw [← e2]; exact Real.one_lt_exp_iff.2 hx
  have h2 : (A * P) ^ 2 - 1 ≠ 0 := by nlinarith
  have h3 : A * P - (A * P)⁻¹ ≠ 0 := by
    have : (A * P)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  unfold rK
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg, e2, ← hP, ← hA, e1, e3, div_eq_div_iff h2 (by
    intro h; apply h3; linarith)]
  field_simp

/-- **The factor for many data points.** -/
theorem ratioS_tendsto (hK : 2 ≤ K) {x : ℝ} (hx : 0 < x) {s : ℕ → ℝ}
    (hs : Tendsto (fun b : ℕ => Lr K b * Real.sinh (s b) ^ 2) atTop (𝓝 x)) :
    Tendsto (fun b : ℕ => ratioS K b (s b)) atTop (𝓝 (rK K x)) := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1 : Tendsto (fun b : ℕ => (b : ℝ) * Real.sinh (s b) ^ 2) atTop (𝓝 (x / ((K : ℝ) - 1))) := by
    refine (hs.div_const ((K : ℝ) - 1)).congr fun b => ?_
    rw [Prm.Lr_eq hK]; field_simp
  have h2 : Tendsto (fun b : ℕ => (1 + 2 * Real.sinh (s b) ^ 2) ^ b) atTop (𝓝 (Real.exp (2 * (x / ((K : ℝ) - 1))))) := by
    refine Real.tendsto_one_add_pow_exp_of_tendsto ((h1.const_mul 2).congr fun b => ?_)
    ring
  have h3 : Tendsto (fun b : ℕ => (1 + Real.sinh (s b) ^ 2) ^ b) atTop (𝓝 (Real.exp (x / ((K : ℝ) - 1)))) :=
    Real.tendsto_one_add_pow_exp_of_tendsto h1
  have h4 : Tendsto (fun b : ℕ => Real.sinh (s b) ^ 2) atTop (𝓝 0) := by
    refine (h1.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    field_simp
  have h5 : Tendsto (fun b : ℕ => (1 + Real.sinh (s b) ^ 2) ^ b / (1 + Real.sinh (s b) ^ 2)) atTop
      (𝓝 (Real.exp (x / ((K : ℝ) - 1)))) := by
    have h := h3.div (h4.const_add 1) (by norm_num)
    rw [add_zero, div_one] at h
    exact h
  have hne : Real.exp (2 * (x / ((K : ℝ) - 1))) ^ (K - 1) - 1 ≠ 0 := by
    have : 1 < Real.exp (2 * (x / ((K : ℝ) - 1))) ^ (K - 1) :=
      one_lt_pow₀ (Real.one_lt_exp_iff.2 (by positivity)) (by omega)
    linarith
  have h6 := (((hs.mul h5).mul ((h2.pow (K - 2)).add_const 1)).div ((h2.pow (K - 1)).sub_const 1) hne)
  rw [rK_exp hK hx] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have e1 : Real.cosh (2 * s b) = 1 + 2 * Real.sinh (s b) ^ 2 := cosh_two_eq _
  have e2 : Real.cosh (s b) ^ (2 * b - 2) = (1 + Real.sinh (s b) ^ 2) ^ b / (1 + Real.sinh (s b) ^ 2) := by
    have h0 : (1 + Real.sinh (s b) ^ 2) ≠ 0 := by positivity
    rw [eq_div_iff h0, add_comm, ← Real.cosh_sq, ← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  unfold ratioS
  rw [e1, e2, mul_comm (K - 2) b, mul_comm (K - 1) b, pow_mul, pow_mul]
  show Lr K b * Real.sinh (s b) ^ 2 * _ * _ / _ = _
  ring

/-- `L sinh²(√(x/L)) → x`. -/
lemma sqrt_scale (hK : 2 ≤ K) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun b : ℕ => Lr K b * Real.sinh (√(x / Lr K b)) ^ 2) atTop (𝓝 x) := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hL : Tendsto (fun b : ℕ => Lr K b) atTop atTop := by
    simp only [Prm.Lr_eq hK]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hK1
  have t0 : Tendsto (fun b : ℕ => √(x / Lr K b)) atTop (𝓝 0) := by
    have := (hL.const_div_atTop x).sqrt
    rwa [Real.sqrt_zero] at this
  have t1 : Tendsto (fun b : ℕ => √(x / Lr K b)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨t0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with b hb
    exact (Real.sqrt_pos.2 (div_pos hx (Lr_pos hK hb))).ne'
  have d := (Real.hasDerivAt_sinh 0).tendsto_slope_zero.comp t1
  have d2 := (d.pow 2).const_mul x
  rw [Real.cosh_zero, one_pow, mul_one] at d2
  refine d2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have L0 := Lr_pos (K := K) hK hb
  have q := Real.sq_sqrt (div_pos hx L0).le
  have q0 := (Real.sqrt_pos.2 (div_pos hx L0)).ne'
  simp only [Function.comp, zero_add, Real.sinh_zero, sub_zero, smul_eq_mul]
  rw [mul_pow, inv_pow, q]
  field_simp

/-- The factor at the multiplier `s_b = √(x / L)`. -/
theorem ratioS_sqrt_tendsto (hK : 2 ≤ K) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun b : ℕ => ratioS K b (√(x / Lr K b))) atTop (𝓝 (rK K x)) :=
  ratioS_tendsto hK hx (sqrt_scale hK hx)

lemma rK_posC {x : ℝ} (hx : 0 < x) : 0 < rK K x := by
  have h1 := Real.sinh_pos_iff.2 hx
  have h2 := Real.cosh_pos (((K : ℝ) - 2) / (K - 1) * x)
  unfold rK; positivity

end OpenInterp
