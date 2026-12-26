import Mathlib
/-! # Smooth functions of temperate growth -/

open Function
open scoped ContDiff

namespace CVNet

section ode
variable {f : ℝ → ℝ} {q : Polynomial ℝ}

theorem tg_iteratedDeriv_poly (hf : ∀ x, HasDerivAt f (q.eval (f x)) x) (n : ℕ) :
    ∃ p : Polynomial ℝ, iteratedDeriv n f = fun x => p.eval (f x) := by
  induction n with
  | zero => exact ⟨Polynomial.X, by simp [iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p * q, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    rw [Polynomial.eval_mul]
    exact ((p.hasDerivAt (f x)).comp x (hf x)).deriv

theorem tg_temperate_of_ode (hf : ∀ x, HasDerivAt f (q.eval (f x)) x) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    f.HasTemperateGrowth := by
  constructor
  · refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ => ?_
    obtain ⟨p, hp⟩ := tg_iteratedDeriv_poly hf m
    rw [hp]
    exact p.differentiable.comp fun x => (hf x).differentiableAt
  · intro n
    obtain ⟨p, hp⟩ := tg_iteratedDeriv_poly hf n
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      p.continuous.continuousOn
    refine ⟨0, C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp, pow_zero, mul_one]
    exact hC _ (abs_le.mp (hB x))
end ode

theorem tg_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = Real.sinh / Real.cosh := by
    funext x
    exact Real.tanh_eq_sinh_div_cosh x
  rw [e]
  convert h using 1
  simp only [Pi.div_apply]
  field_simp

theorem tg_temperate_tanh : Real.tanh.HasTemperateGrowth := by
  refine tg_temperate_of_ode (q := 1 - Polynomial.X ^ 2) (fun x => ?_) (B := 1) fun x => (Real.abs_tanh_lt_one x).le
  simpa using tg_hasDerivAt_tanh x

theorem tg_temperate_sigmoid : Real.sigmoid.HasTemperateGrowth := by
  refine tg_temperate_of_ode (q := Polynomial.X * (1 - Polynomial.X)) (fun x => ?_) (B := 1) fun x => ?_
  · simpa using Real.hasDerivAt_sigmoid x
  · rw [abs_of_nonneg (Real.sigmoid_nonneg x)]
    exact Real.sigmoid_le_one x

theorem tg_hasDerivAt_softplus (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log (1 + Real.exp x)) (Real.sigmoid x) x := by
  have hp : (1 + Real.exp x) ≠ 0 := by positivity
  have h := ((Real.hasDerivAt_exp x).const_add 1).log hp
  convert h using 1
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

theorem tg_softplus_le (x : ℝ) : ‖Real.log (1 + Real.exp x)‖ ≤ 1 * (1 + ‖x‖) ^ 1 := by
  have h0 : 0 ≤ Real.log (1 + Real.exp x) := Real.log_nonneg (by linarith [Real.exp_pos x])
  rw [Real.norm_of_nonneg h0, Real.norm_eq_abs, one_mul, pow_one]
  have h1 : 1 + Real.exp x ≤ Real.exp 1 * Real.exp |x| := by
    have a1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have a2 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    have a3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  calc Real.log (1 + Real.exp x) ≤ Real.log (Real.exp 1 * Real.exp |x|) :=
        Real.log_le_log (by positivity) h1
    _ = 1 + |x| := by rw [← Real.exp_add, Real.log_exp]

theorem tg_temperate_softplus : (fun x : ℝ => Real.log (1 + Real.exp x)).HasTemperateGrowth := by
  refine HasTemperateGrowth.of_fderiv ?_ (fun x => (tg_hasDerivAt_softplus x).differentiableAt)
    tg_softplus_le
  have e : fderiv ℝ (fun x : ℝ => Real.log (1 + Real.exp x))
      = fun x => Real.sigmoid x • ContinuousLinearMap.id ℝ ℝ := by
    funext x
    rw [(tg_hasDerivAt_softplus x).hasFDerivAt.fderiv]
    ext
    simp
  rw [e]
  exact tg_temperate_sigmoid.fun_smul (HasTemperateGrowth.const _)

section general
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tg_temperate_fderiv {f : E → F} (hf : f.HasTemperateGrowth) : (fderiv ℝ f).HasTemperateGrowth :=
  ⟨(contDiff_infty_iff_fderiv.1 hf.1).2, fun n => by
    simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n + 1)⟩

theorem tg_uniform_bound (f : Bool → E → F) (hf : ∀ y, (f y).HasTemperateGrowth) (N : ℕ) :
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ ∀ (y : Bool) (e : E), ∀ i ≤ N,
      ‖iteratedFDeriv ℝ i (f y) e‖ ≤ C * (1 + ‖e‖) ^ c := by
  choose k C hC h using fun y => (hf y).norm_iteratedFDeriv_le_uniform N
  refine ⟨max 1 (max (C false) (C true)), max (k false) (k true), le_max_left _ _, fun y e i hi =>
    (h y i hi e).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]
  have h2 : C y ≤ max 1 (max (C false) (C true)) := by cases y <;> simp
  have h3 : k y ≤ max (k false) (k true) := by cases y <;> simp
  exact mul_le_mul h2 (pow_le_pow_right₀ h1 h3) (by positivity) ((hC y).trans h2)
end general

theorem tg_temperate_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : f.HasTemperateGrowth) : (gradient f).HasTemperateGrowth := by
  have h := ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).hasTemperateGrowth
  exact h.comp (tg_temperate_fderiv hf)

theorem tg_hasGradientAt_comp {Θ E : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (R : Θ →L[ℝ] E) (θ : Θ)
    (hf : DifferentiableAt ℝ f (R θ)) :
    HasGradientAt (fun θ => f (R θ)) (ContinuousLinearMap.adjoint R (gradient f (R θ))) θ := by
  have h := hf.hasGradientAt.hasFDerivAt.comp θ R.hasFDerivAt
  have e : InnerProductSpace.toDual ℝ Θ (ContinuousLinearMap.adjoint R (gradient f (R θ)))
      = (InnerProductSpace.toDual ℝ E (gradient f (R θ))).comp R := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, e]
  exact h

end CVNet
