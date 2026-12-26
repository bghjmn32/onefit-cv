import BlindFit.Iface
/-! # The numbers `share`, `dBar`, `cBar` -/

open Real

namespace BlindFit.BlkA

theorem convexOn_sinh : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn ?_ ?_
  · rw [Real.deriv_sinh]; exact Real.differentiable_cosh.differentiableOn
  · intro x hx
    rw [interior_Ici] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, Real.deriv_sinh, Real.deriv_cosh]
    exact Real.sinh_nonneg_iff.mpr (le_of_lt hx)

theorem sinh_one_le : Real.sinh 1 ≤ 20 / 17 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  rw [Real.sinh_eq, Real.exp_neg]
  have h3 : (0.36787 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    refine h1.le.trans (by norm_num)
  linarith

/-- On `[0, 1]` the hyperbolic sine lies between `x` and `20 x / 17`. -/
theorem sinh_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sinh x ≤ 20 / 17 * x := by
  have h := convexOn_sinh.2 (Set.mem_Ici.mpr (zero_le_one' ℝ)) (Set.mem_Ici.mpr le_rfl) h0 (sub_nonneg.mpr h1)
    (add_sub_cancel x 1)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.sinh_zero] at h
  nlinarith [mul_le_mul_of_nonneg_left sinh_one_le h0]

section
variable {K b : ℕ}

theorem share_mem (hK : 2 ≤ K) : 1 / 2 ≤ share K ∧ share K ≤ 1 := by
  have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold share
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

theorem dBar_eq (K : ℕ) : dBar K = Real.exp (-share K) * Real.sinh (share K) := by
  unfold dBar
  rw [Real.sinh_eq, show -(2 * share K) = -share K + -share K by ring, Real.exp_add]
  have h : Real.exp (-share K) * Real.exp (share K) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-1 / 2) * h

theorem dBar_ge (hK : 2 ≤ K) : 3 / 10 ≤ dBar K := by
  have h1 := (share_mem hK).1
  have h2 := Real.exp_one_gt_d9
  have h3 : Real.exp (-(2 * share K)) ≤ 0.4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ (Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 2 * share K))
    refine le_trans (by norm_num) h2.le
  unfold dBar
  linarith

theorem cBar_zero (K b : ℕ) : cBar K b 0 = 0 := by simp [cBar]

/-- The ratio of the two parts lies between `17 ρ / 20` and `20 ρ / 17`. -/
theorem cBar_bounds (hK : 2 ≤ K) (hb : 1 ≤ b) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) :
    17 / 20 * ρ * dBar K ≤ cBar K b ρ ∧ cBar K b ρ ≤ 20 / 17 * ρ * dBar K := by
  obtain ⟨v1, v2⟩ := share_mem hK
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set n : ℝ := (K : ℝ) * b with hn
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  have hx0 : 0 ≤ ρ / n := by positivity
  have hx1 : ρ / n ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have e : ((K : ℝ) - 1) * b * (ρ / n) = share K * ρ := by
    rw [hn]; unfold share
    have h2 : (K : ℝ) ≠ 0 := by linarith
    have h3 : (b : ℝ) ≠ 0 := by linarith
    field_simp
  have hL : 0 ≤ ((K : ℝ) - 1) * b := by nlinarith
  have hE := Real.exp_pos (-share K)
  have s1 : ρ / n ≤ Real.sinh (ρ / n) := Real.self_le_sinh_iff.mpr hx0
  have s2 := sinh_le hx0 hx1
  have s3 : share K ≤ Real.sinh (share K) := Real.self_le_sinh_iff.mpr (by linarith)
  have s4 := sinh_le (by linarith : 0 ≤ share K) v2
  have a1 : share K * ρ ≤ ((K : ℝ) - 1) * b * Real.sinh (ρ / n) := by
    rw [← e]; exact mul_le_mul_of_nonneg_left s1 hL
  have a2 : ((K : ℝ) - 1) * b * Real.sinh (ρ / n) ≤ 20 / 17 * (share K * ρ) := by
    rw [← e]; refine (mul_le_mul_of_nonneg_left s2 hL).trans (le_of_eq (by ring))
  have b1 : 17 / 20 * ρ * Real.sinh (share K) ≤ share K * ρ := by
    have h := mul_le_mul_of_nonneg_left s4 h0; linarith
  have b2 : 20 / 17 * (share K * ρ) ≤ 20 / 17 * ρ * Real.sinh (share K) := by
    have h := mul_le_mul_of_nonneg_left s3 h0; linarith
  rw [dBar_eq]
  unfold cBar
  constructor
  · calc 17 / 20 * ρ * (Real.exp (-share K) * Real.sinh (share K))
        = Real.exp (-share K) * (17 / 20 * ρ * Real.sinh (share K)) := by ring
      _ ≤ Real.exp (-share K) * (((K : ℝ) - 1) * b * Real.sinh (ρ / n)) :=
          mul_le_mul_of_nonneg_left (b1.trans a1) hE.le
      _ = _ := by ring
  · calc ((K : ℝ) - 1) * b * (Real.exp (-share K) * Real.sinh (ρ / n))
        = Real.exp (-share K) * (((K : ℝ) - 1) * b * Real.sinh (ρ / n)) := by ring
      _ ≤ Real.exp (-share K) * (20 / 17 * ρ * Real.sinh (share K)) :=
          mul_le_mul_of_nonneg_left (a2.trans b2) hE.le
      _ = _ := by ring

/-- A quotient of two numbers that are close to `cBar` and `dBar`. -/
theorem quotient_near {C D c d δ : ℝ} (hd : 3 / 10 ≤ d) (hc0 : 0 ≤ c) (hcd : c ≤ d) (hδ : δ ≤ 1 / 20) (h1 : |D - d| ≤ δ)
    (h2 : |C - c| ≤ δ) : 1 / 4 ≤ D ∧ |C / D - c / d| ≤ 8 * δ := by
  have hD : 1 / 4 ≤ D := by have := (abs_le.mp h1).1; linarith
  refine ⟨hD, ?_⟩
  have hD0 : 0 < D := by linarith
  have hd0 : 0 < d := by linarith
  have hq0 : 0 ≤ c / d := div_nonneg hc0 hd0.le
  have hq1 : c / d ≤ 1 := (div_le_one hd0).mpr hcd
  have e : C / D - c / d = ((C - c) + c / d * (d - D)) / D := by field_simp; ring
  rw [e, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have h3 : |c / d * (d - D)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hq0, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq1).trans h1
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  calc |(C - c) + c / d * (d - D)| ≤ |C - c| + |c / d * (d - D)| := abs_add_le _ _
    _ ≤ 2 * δ := by linarith
    _ ≤ 8 * δ * D := by nlinarith

end

end BlindFit.BlkA
