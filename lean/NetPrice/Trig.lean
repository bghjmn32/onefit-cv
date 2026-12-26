import NetPrice.Gs
/-! # Integrals of sine and cosine of Gaussian linear forms -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable

lemma integrable_cexp (v : ℝ≥0) (s : ℝ) : Integrable (fun x : ℝ => Complex.exp ((s * x : ℝ) * Complex.I)) (gaussianReal 0 v) := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

lemma integral_cexp (v : ℝ≥0) (s : ℝ) :
    ∫ x : ℝ, Complex.exp ((s * x : ℝ) * Complex.I) ∂gaussianReal 0 v = ((Real.exp (-(v * s ^ 2 / 2)) : ℝ) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) s
  rw [charFun_apply_real] at h
  push_cast at h ⊢
  rw [h]; congr 1; ring

lemma integral_cos_one (v : ℝ≥0) (s : ℝ) : ∫ x, Real.cos (s * x) ∂gaussianReal 0 v = Real.exp (-(v * s ^ 2 / 2)) := by
  have h := Complex.reCLM.integral_comp_comm (integrable_cexp v s)
  rw [integral_cexp] at h
  simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] at h
  exact h

lemma integral_sin_one (v : ℝ≥0) (s : ℝ) : ∫ x, Real.sin (s * x) ∂gaussianReal 0 v = 0 := by
  have h := Complex.imCLM.integral_comp_comm (integrable_cexp v s)
  rw [integral_cexp] at h
  simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h
  exact h

section
variable {ι : Type*} [Fintype ι]

lemma integral_dot_comp (c : ι → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (dot c y) ∂gs ι = ∫ x, f x ∂gaussianReal 0 (Real.toNNReal (dot c c)) := by
  rw [← map_dot_one c, integral_map (measurable_dot c).aemeasurable hf.aestronglyMeasurable]

lemma integral_cos_dot (c : ι → ℝ) (s t : ℝ) :
    ∫ y, Real.cos (s * (t + dot c y)) ∂gs ι = Real.cos (s * t) * Real.exp (-(s ^ 2 * dot c c / 2)) := by
  rw [integral_dot_comp c (f := fun x => Real.cos (s * (t + x))) (by fun_prop)]
  have e : ∀ x, Real.cos (s * (t + x)) = Real.cos (s * t) * Real.cos (s * x) - Real.sin (s * t) * Real.sin (s * x) := by
    intro x; rw [mul_add, Real.cos_add]
  have i1 : Integrable (fun x => Real.cos (s * x)) (gaussianReal 0 (Real.toNNReal (dot c c))) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have i2 : Integrable (fun x => Real.sin (s * x)) (gaussianReal 0 (Real.toNNReal (dot c c))) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_sin_le_one _)
  simp only [e]
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_cos_one,
    integral_sin_one, Real.coe_toNNReal _ (dot_self_nonneg c)]
  rw [mul_zero, sub_zero, mul_comm (dot c c)]

lemma integral_sin_dot (c : ι → ℝ) (s t : ℝ) :
    ∫ y, Real.sin (s * (t + dot c y)) ∂gs ι = Real.sin (s * t) * Real.exp (-(s ^ 2 * dot c c / 2)) := by
  rw [integral_dot_comp c (f := fun x => Real.sin (s * (t + x))) (by fun_prop)]
  have e : ∀ x, Real.sin (s * (t + x)) = Real.sin (s * t) * Real.cos (s * x) + Real.cos (s * t) * Real.sin (s * x) := by
    intro x; rw [mul_add, Real.sin_add]
  have i1 : Integrable (fun x => Real.cos (s * x)) (gaussianReal 0 (Real.toNNReal (dot c c))) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have i2 : Integrable (fun x => Real.sin (s * x)) (gaussianReal 0 (Real.toNNReal (dot c c))) :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_sin_le_one _)
  simp only [e]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_cos_one,
    integral_sin_one, Real.coe_toNNReal _ (dot_self_nonneg c)]
  rw [mul_zero, add_zero, mul_comm (dot c c)]

lemma integral_sin_sin (c c' : ι → ℝ) (s : ℝ) :
    ∫ y, Real.sin (s * dot c y) * Real.sin (s * dot c' y) ∂gs ι
      = Real.exp (-(s ^ 2 * (dot c c + dot c' c') / 2)) * Real.sinh (s ^ 2 * dot c c') := by
  have e : ∀ y, Real.sin (s * dot c y) * Real.sin (s * dot c' y)
      = (Real.cos (s * (0 + dot (fun i => c i + (-1) * c' i) y)) - Real.cos (s * (0 + dot (fun i => c i + 1 * c' i) y))) / 2 := by
    intro y
    rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left]
    rw [show s * (0 + (dot c y + -1 * dot c' y)) = s * dot c y - s * dot c' y by ring,
      show s * (0 + (dot c y + 1 * dot c' y)) = s * dot c y + s * dot c' y by ring, Real.cos_sub, Real.cos_add]
    ring
  have ic : ∀ u : ι → ℝ, Integrable (fun y => Real.cos (s * (0 + dot u y))) (gs ι) := fun u =>
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)
  simp only [e]
  rw [integral_div, integral_sub (ic _) (ic _), integral_cos_dot, integral_cos_dot]
  have d1 : ∀ r : ℝ, dot (fun i => c i + r * c' i) (fun i => c i + r * c' i) = dot c c + 2 * r * dot c c' + r ^ 2 * dot c' c' := by
    intro r
    rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
      dot_comm c' c]; ring
  rw [d1, d1, mul_zero, Real.cos_zero, one_mul, one_mul, Real.sinh_eq, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
  congr 3 <;> ring

end

lemma sinh_second (y h : ℝ) : Real.sinh (y + h) - 2 * Real.sinh y + Real.sinh (y - h) = 2 * Real.sinh y * (Real.cosh h - 1) := by
  rw [Real.sinh_add, Real.sinh_sub]; ring

lemma abs_sinh_le {y : ℝ} (hy : |y| ≤ 1) : |Real.sinh y| ≤ 2 := by
  rw [Real.sinh_eq, abs_div, abs_two, div_le_iff₀ two_pos]
  have h1 : Real.exp y ≤ 3 := (Real.exp_le_exp.2 (le_of_abs_le hy)).trans (by have := Real.exp_one_lt_d9; linarith)
  have h2 : Real.exp (-y) ≤ 3 := by
    have h3 : Real.exp (-y) ≤ Real.exp 1 := Real.exp_le_exp.2 (by have := (abs_le.1 hy).1; linarith)
    have := Real.exp_one_lt_d9; linarith
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos y, Real.exp_pos (-y)]

lemma cosh_sub_one_le {h : ℝ} (hh : |h| ≤ 1) : |Real.cosh h - 1| ≤ h ^ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := h) hh
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -h) (by rwa [abs_neg])
  rw [Real.cosh_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 := by
  have h1 := Real.abs_sub_sin_le x
  rw [abs_sub_comm] at h1
  rcases le_total |x| 2 with h | h
  · refine h1.trans ?_
    have : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ, sq_abs]; ring
    rw [this]; nlinarith [sq_nonneg x, abs_nonneg x]
  · have h2 : |Real.sin x - x| ≤ 1 + |x| := (abs_sub _ _).trans (add_le_add (Real.abs_sin_le_one x) le_rfl)
    refine h2.trans ?_
    rw [← sq_abs]; nlinarith

lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
  have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (-(y - x))
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 := Real.exp_pos (-x)
  rw [h2]; nlinarith

end NetPrice
