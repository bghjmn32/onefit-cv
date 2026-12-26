import CVNet.ParameterGroups
/-! # A sum of losses weighted with the coordinates of a second parameter group

`clockLoss ℓ (θ, s) = ∑ q, s q * ℓ q θ`. If `s` is the indicator of `q₀`, the part of the gradient that belongs to `θ` is the gradient of `ℓ q₀`, and the same holds for the curvature along directions in which `s` does
not move (`group₁_gradient_clockLoss`, `group₁_hess_clockLoss`). -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

/-! ## The loss selected by the clock -/

section parts
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

theorem group₁_joinGroups (p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) : group₁ (joinGroups p) = p.1 := by
  ext i
  exact joinGroups_inl p i

theorem group₂_joinGroups (p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) : group₂ (joinGroups p) = p.2 := by
  ext i
  exact joinGroups_inr p i

theorem group₁_extend₁ (a : EuclideanSpace ℝ ι₁) : group₁ (extend₁ (ι₂ := ι₂) a) = a := by
  ext i
  rfl

theorem group₁_extend₂ (a : EuclideanSpace ℝ ι₂) : group₁ (extend₂ (ι₁ := ι₁) a) = 0 := by
  ext i
  rfl

theorem inner_extend₁ (a : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : inner ℝ (extend₁ a) v = (inner ℝ a (group₁ v) : ℝ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  have h1 : ∑ i : ι₂, (inner ℝ (extend₁ a (.inr i)) (v (.inr i)) : ℝ) = 0 := sum_eq_zero fun i _ => by
    show (inner ℝ (0 : ℝ) (v (.inr i)) : ℝ) = 0
    exact inner_zero_left _
  rw [h1, add_zero]
  rfl

theorem inner_extend₂ (a : EuclideanSpace ℝ ι₂) (v : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : inner ℝ (extend₂ a) v = (inner ℝ a (group₂ v) : ℝ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  have h1 : ∑ i : ι₁, (inner ℝ (extend₂ a (.inl i)) (v (.inl i)) : ℝ) = 0 := sum_eq_zero fun i _ => by
    show (inner ℝ (0 : ℝ) (v (.inl i)) : ℝ) = 0
    exact inner_zero_left _
  rw [h1, zero_add]
  rfl

end parts

section loss
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {ℓ : κ → EuclideanSpace ℝ ι → ℝ} {ϑ : EuclideanSpace ℝ (ι ⊕ κ)}

/-- The losses `ℓ q`, weighted with the clock. -/
noncomputable def clockLoss (ℓ : κ → EuclideanSpace ℝ ι → ℝ) (ϑ : EuclideanSpace ℝ (ι ⊕ κ)) : ℝ := ∑ q, group₂ ϑ q * ℓ q (group₁ ϑ)

theorem inner_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) : inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

theorem gradient_clockLoss (hℓ : ∀ q, Differentiable ℝ (ℓ q)) (ϑ : EuclideanSpace ℝ (ι ⊕ κ)) :
    gradient (clockLoss ℓ) ϑ = extend₁ (∑ q, group₂ ϑ q • gradient (ℓ q) (group₁ ϑ)) + extend₂ (WithLp.toLp 2 fun q => ℓ q (group₁ ϑ)) := by
  let L : κ → (EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ) := fun q => group₂ ϑ q • (fderiv ℝ (ℓ q) (group₁ ϑ)).comp group₁
    + ℓ q (group₁ ϑ) • (EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp group₂
  have h1 : HasFDerivAt (clockLoss ℓ) (∑ q, L q) ϑ := by
    refine HasFDerivAt.fun_sum fun q _ => ?_
    have h2 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => group₂ ϑ q) ((EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp group₂) ϑ :=
      ((EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp group₂).hasFDerivAt
    have h3 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => ℓ q (group₁ ϑ)) ((fderiv ℝ (ℓ q) (group₁ ϑ)).comp group₁) ϑ := (hℓ q _).hasFDerivAt.comp ϑ group₁.hasFDerivAt
    exact h2.fun_mul h3
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, h1.fderiv, inner_add_left, inner_extend₁, inner_extend₂, sum_inner, PiLp.inner_apply]
  have h4 : (∑ q, L q) v = ∑ q, (group₂ ϑ q * fderiv ℝ (ℓ q) (group₁ ϑ) (group₁ v) + ℓ q (group₁ ϑ) * group₂ v q) :=
    map_sum (ContinuousLinearMap.apply ℝ ℝ v) L univ
  rw [h4, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun q _ => ?_
    rw [real_inner_smul_left, inner_gradient]
  · refine sum_congr rfl fun q _ => ?_
    exact mul_comm _ _

/-- The trainable part of the gradient of the weighted loss. -/
theorem group₁_gradient_clockLoss (hℓ : ∀ q, Differentiable ℝ (ℓ q)) (ϑ : EuclideanSpace ℝ (ι ⊕ κ)) :
    group₁ (gradient (clockLoss ℓ) ϑ) = ∑ q, group₂ ϑ q • gradient (ℓ q) (group₁ ϑ) := by
  rw [gradient_clockLoss hℓ, map_add, group₁_extend₁, group₁_extend₂, add_zero]

theorem clockLoss_smooth (hℓ : ∀ q, ContDiff ℝ ∞ (ℓ q)) : ContDiff ℝ ∞ (clockLoss ℓ) := by
  refine ContDiff.sum fun q _ => ?_
  have h1 : ContDiff ℝ ∞ fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => group₂ ϑ q := by
    show ContDiff ℝ ∞ ⇑((EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp (group₂ : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ))
    exact ContinuousLinearMap.contDiff _
  have h3 : ContDiff ℝ ∞ ⇑(group₁ : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ ι) := ContinuousLinearMap.contDiff _
  have h2 : ContDiff ℝ ∞ fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => ℓ q (group₁ ϑ) := (hℓ q).comp h3
  exact h1.mul h2

theorem contDiff_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp (contDiff_infty_iff_fderiv.1 hf).2

/-- The trainable part of the curvature of the weighted loss, along a direction in which the clock does not move. -/
theorem group₁_hess_clockLoss (hℓ : ∀ q, ContDiff ℝ ∞ (ℓ q)) (ϑ d : EuclideanSpace ℝ (ι ⊕ κ)) (hd : group₂ d = 0) :
    group₁ (fderiv ℝ (gradient (clockLoss ℓ)) ϑ d) = ∑ q, group₂ ϑ q • fderiv ℝ (gradient (ℓ q)) (group₁ ϑ) (group₁ d) := by
  have hdiff : ∀ q, Differentiable ℝ (ℓ q) := fun q => (hℓ q).differentiable (by simp)
  have h1 : DifferentiableAt ℝ (gradient (clockLoss ℓ)) ϑ := (contDiff_gradient (clockLoss_smooth hℓ)).differentiable (by simp) ϑ
  have h3 : HasFDerivAt (fun ϑ => group₁ (gradient (clockLoss ℓ) ϑ)) (group₁.comp (fderiv ℝ (gradient (clockLoss ℓ)) ϑ)) ϑ := group₁.hasFDerivAt.comp ϑ h1.hasFDerivAt
  have h2 : (fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => group₁ (gradient (clockLoss ℓ) ϑ)) = fun ϑ => ∑ q, group₂ ϑ q • gradient (ℓ q) (group₁ ϑ) :=
    funext fun ϑ => group₁_gradient_clockLoss hdiff ϑ
  have h4 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => ∑ q, group₂ ϑ q • gradient (ℓ q) (group₁ ϑ))
      (∑ q, (group₂ ϑ q • (fderiv ℝ (gradient (ℓ q)) (group₁ ϑ)).comp group₁
        + ((EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp group₂).smulRight (gradient (ℓ q) (group₁ ϑ)))) ϑ := by
    refine HasFDerivAt.fun_sum fun q _ => ?_
    have h5 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => group₂ ϑ q) ((EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp group₂) ϑ :=
      ((EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp group₂).hasFDerivAt
    have h6 : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (ι ⊕ κ) => gradient (ℓ q) (group₁ ϑ)) ((fderiv ℝ (gradient (ℓ q)) (group₁ ϑ)).comp group₁) ϑ :=
      ((contDiff_gradient (hℓ q)).differentiable (by simp) _).hasFDerivAt.comp ϑ group₁.hasFDerivAt
    exact h5.fun_smul h6
  rw [h2] at h3
  have h7 := congrArg (fun L => L d) (h3.unique h4)
  refine h7.trans ?_
  refine (map_sum (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) d) (fun q => group₂ ϑ q • (fderiv ℝ (gradient (ℓ q)) (group₁ ϑ)).comp group₁
    + ((EuclideanSpace.proj q : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp group₂).smulRight (gradient (ℓ q) (group₁ ϑ))) univ).trans (sum_congr rfl fun q _ => ?_)
  show group₂ ϑ q • fderiv ℝ (gradient (ℓ q)) (group₁ ϑ) (group₁ d) + (group₂ d q) • gradient (ℓ q) (group₁ ϑ) = _
  rw [hd]
  show _ + (0 : ℝ) • _ = _
  rw [zero_smul, add_zero]

end loss

end CVNet
