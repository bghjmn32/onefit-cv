import BlindFit.Iface
/-! # Block C, part 1: products of two sines of linear forms in independent standard normal numbers -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkC
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean of the cosine under a centred normal law. -/
theorem integral_cos_gaussian (v : NNReal) : ∫ x, Real.cos x ∂gaussianReal 0 v = Real.exp (-((v : ℝ) / 2)) := by
  have h2 := charFun_gaussianReal (μ := 0) (v := v) 1
  rw [charFun_apply_real] at h2
  have e : ∀ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I)
      = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    intro x
    rw [Complex.ofReal_one, one_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hi : Integrable (fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
  have h3 : ∫ x, Real.cos x ∂gaussianReal 0 v
      = (∫ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) ∂gaussianReal 0 v).re := by
    have h := integral_re hi
    simp only [RCLike.re_eq_complex_re] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show Real.cos x = (Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I)).re
    rw [e x]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  have h4 : ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (v : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2
      = ((-((v : ℝ) / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h3, h2, h4, Complex.exp_ofReal_re]

theorem abs_sin_mul_sin_le (a c : ℝ) : |Real.sin a * Real.sin c| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one a) (Real.abs_sin_le_one c) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem ip_self_nonneg (u : ι → κ → ℝ) : 0 ≤ ip u u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The mean of the cosine of a linear form. -/
theorem integral_cos_lin (u : ι → κ → ℝ) :
    ∫ γ, Real.cos (lin u γ) ∂gaussCoord ι κ = Real.exp (-(ip u u / 2)) := by
  have g1 : HasGaussianLaw (fun γ => lin u γ) (gaussCoord ι κ) := (hasGaussianLaw_lin (fun _ : Unit => u)).eval ()
  have hm := g1.map_eq_gaussianReal
  have hv : Var[fun γ => lin u γ; gaussCoord ι κ] = ip u u := variance_lin u
  rw [integral_lin, hv] at hm
  have h1 : ∫ γ, Real.cos (lin u γ) ∂gaussCoord ι κ = ∫ x, Real.cos x ∂gaussianReal 0 (ip u u).toNNReal := by
    rw [← hm, integral_map (measurable_lin u).aemeasurable (by fun_prop)]
  rw [h1, integral_cos_gaussian, Real.coe_toNNReal _ (ip_self_nonneg u)]

/-- The mean of the product of two sines of linear forms with the same variance `v`. -/
theorem integral_sin_mul_sin (u w : ι → κ → ℝ) {v : ℝ} (hu : ip u u = v) (hw : ip w w = v) :
    ∫ γ, Real.sin (lin u γ) * Real.sin (lin w γ) ∂gaussCoord ι κ = Real.exp (-v) * Real.sinh (ip u w) := by
  have hc : ∀ s : ι → κ → ℝ, Integrable (fun γ => Real.cos (lin s γ)) (gaussCoord ι κ) := fun s =>
    Integrable.of_bound ((Real.measurable_cos.comp (measurable_lin s)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have e : ∀ γ, Real.sin (lin u γ) * Real.sin (lin w γ)
      = (Real.cos (lin (u + (-1 : ℝ) • w) γ) - Real.cos (lin (u + w) γ)) / 2 := by
    intro γ
    rw [lin_add, lin_add, lin_smul, neg_one_mul, ← sub_eq_add_neg, Real.cos_sub, Real.cos_add]
    ring
  simp only [e]
  rw [integral_div, integral_sub (hc _) (hc _), integral_cos_lin, integral_cos_lin]
  have e1 : -(ip (u + (-1 : ℝ) • w) (u + (-1 : ℝ) • w) / 2) = -v + ip u w := by
    simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_comm w u, hu, hw]; ring
  have e2 : -(ip (u + w) (u + w) / 2) = -v + -ip u w := by
    simp only [ip_add_left, ip_add_right, ip_comm w u, hu, hw]; ring
  rw [e1, e2, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

/-- Two families of linear forms that are uncorrelated are independent. -/
theorem indep_lin {τ τ' : Type*} [Fintype τ] [Fintype τ'] (u : τ → ι → κ → ℝ) (w : τ' → ι → κ → ℝ)
    (h : ∀ s t, ip (u s) (w t) = 0) :
    IndepFun (fun γ s => lin (u s) γ) (fun γ t => lin (w t) γ) (gaussCoord ι κ) := by
  have hj : HasGaussianLaw (fun γ => ((fun s => lin (u s) γ), (fun t => lin (w t) γ))) (gaussCoord ι κ) := by
    let L : (τ ⊕ τ' → ℝ) →ₗ[ℝ] (τ → ℝ) × (τ' → ℝ) :=
      { toFun := fun x => (fun s => x (.inl s), fun t => x (.inr t))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (hasGaussianLaw_lin (Sum.elim u w)).map_fun L.toContinuousLinearMap
  exact hj.indepFun_of_covariance_eval (X := fun s γ => lin (u s) γ) (Y := fun t γ => lin (w t) γ)
    (fun s t => by have := covariance_lin (u s) (w t); rw [h s t] at this; exact this)

/-- Centred products of two sines are uncorrelated when the two pairs of linear forms are uncorrelated. -/
theorem integral_pair_eq_zero (u₁ u₂ w₁ w₂ : ι → κ → ℝ) (t : ℝ)
    (h11 : ip u₁ w₁ = 0) (h12 : ip u₁ w₂ = 0) (h21 : ip u₂ w₁ = 0) (h22 : ip u₂ w₂ = 0)
    (hu : ∫ γ, Real.sin (lin u₁ γ) * Real.sin (lin u₂ γ) ∂gaussCoord ι κ = t) :
    ∫ γ, (Real.sin (lin u₁ γ) * Real.sin (lin u₂ γ) - t) * (Real.sin (lin w₁ γ) * Real.sin (lin w₂ γ) - t)
      ∂gaussCoord ι κ = 0 := by
  have hi := indep_lin (fun s : Bool => cond s u₁ u₂) (fun s : Bool => cond s w₁ w₂) (by
    intro s t; cases s <;> cases t <;> assumption)
  have hf : Measurable fun z : Bool → ℝ => Real.sin (z true) * Real.sin (z false) - t := by fun_prop
  have m : ∀ a c : ι → κ → ℝ, Measurable fun γ : ι → κ → ℝ => fun s : Bool => lin (cond s a c) γ := fun a c =>
    Measurable.of_eval fun s => measurable_lin _
  have h := hi.integral_fun_comp_mul_comp (f := fun z : Bool → ℝ => Real.sin (z true) * Real.sin (z false) - t)
    (g := fun z : Bool → ℝ => Real.sin (z true) * Real.sin (z false) - t)
    (m u₁ u₂).aemeasurable (m w₁ w₂).aemeasurable hf.aestronglyMeasurable hf.aestronglyMeasurable
  refine Eq.trans h ?_
  have hs : Integrable (fun γ => Real.sin (lin u₁ γ) * Real.sin (lin u₂ γ)) (gaussCoord ι κ) :=
    Integrable.of_bound (((Real.measurable_sin.comp (measurable_lin _)).mul
      (Real.measurable_sin.comp (measurable_lin _))).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun γ => by
        rw [Real.norm_eq_abs]
        exact abs_sin_mul_sin_le _ _)
  have h0 : ∫ γ, (Real.sin (lin u₁ γ) * Real.sin (lin u₂ γ) - t) ∂gaussCoord ι κ = 0 := by
    rw [integral_sub hs (integrable_const t), hu]
    simp
  have h0' : ∫ γ, (Real.sin (lin (cond true u₁ u₂) γ) * Real.sin (lin (cond false u₁ u₂) γ) - t) ∂gaussCoord ι κ = 0 := h0
  rw [h0', zero_mul]

#print axioms integral_sin_mul_sin
#print axioms integral_pair_eq_zero

end BlindFit.BlkC
