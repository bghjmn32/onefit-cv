import CVNet.GradientClipping
/-! # Parameter groups

`Optimizer.groups`: two parameter groups, each with its own smooth optimizer, form a smooth optimizer (`SmoothFamily.groups`). This covers different learning rates for backbone and head, and
one optimizer for the weight matrices together with another one for biases and gains. More than two groups are obtained by repeating the construction. -/

open Finset Function
open scoped ContDiff

namespace CVNet

/-! ## Parameter groups -/

section groups
variable {Θ Θ' : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ']

/-- A linear map applied to every entry of the register. -/
noncomputable def Reg.map {T : ℕ} (L : Θ →L[ℝ] Θ') : Reg T Θ →L[ℝ] Reg T Θ' := ∑ s ∈ range (T + 1), (Reg.put s).comp (L.comp (Reg.slot s))

theorem Reg.slot_map {T : ℕ} (L : Θ →L[ℝ] Θ') (r : Reg T Θ) {s : ℕ} (hs : s ≤ T) : Reg.slot s (Reg.map L r) = L (Reg.slot s r) := by
  have h0 : Reg.map L r = ∑ s ∈ range (T + 1), Reg.put s (L (Reg.slot s r)) :=
    map_sum (ContinuousLinearMap.apply ℝ (Reg T Θ') r) (fun s => (Reg.put s).comp (L.comp (Reg.slot s))) (range (T + 1))
  rw [h0, map_sum, sum_eq_single s]
  · rw [Reg.slot_put s (by omega), ite_eq_left rfl]
  · intro τ hτ hne
    rw [Reg.slot_put s (by have := mem_range.1 hτ; omega), ite_eq_right (Ne.symm hne)]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The coordinates of the first group. -/
noncomputable def group₁ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ] EuclideanSpace ℝ ι₁ :=
  LinearMap.toContinuousLinearMap { toFun := fun g => WithLp.toLp 2 fun i => g (.inl i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The coordinates of the second group. -/
noncomputable def group₂ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ] EuclideanSpace ℝ ι₂ :=
  LinearMap.toContinuousLinearMap { toFun := fun g => WithLp.toLp 2 fun i => g (.inr i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- A vector of the first group, extended by zero. -/
noncomputable def extend₁ : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (Sum.elim (fun i => p i) fun _ => 0)
      map_add' := fun p q => by ext i; rcases i with i | i <;> simp
      map_smul' := fun a p => by ext i; rcases i with i | i <;> simp }

/-- A vector of the second group, extended by zero. -/
noncomputable def extend₂ : EuclideanSpace ℝ ι₂ →L[ℝ] EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (Sum.elim (fun _ => 0) fun i => p i)
      map_add' := fun p q => by ext i; rcases i with i | i <;> simp
      map_smul' := fun a p => by ext i; rcases i with i | i <;> simp }

/-- The vector with the given parts. -/
noncomputable def joinGroups : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ →L[ℝ] EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  extend₁.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂)) + extend₂.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι₁) (EuclideanSpace ℝ ι₂))

theorem group₁_apply (g : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (i : ι₁) : group₁ g i = g (.inl i) := rfl

theorem group₂_apply (g : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (i : ι₂) : group₂ g i = g (.inr i) := rfl

theorem joinGroups_inl (p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) (i : ι₁) : joinGroups p (.inl i) = p.1 i :=
  show p.1 i + 0 = p.1 i from add_zero _

theorem joinGroups_inr (p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) (i : ι₂) : joinGroups p (.inr i) = p.2 i :=
  show 0 + p.2 i = p.2 i from zero_add _

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

/-- **Two parameter groups.** The coordinates in `ι₁` are trained by `O₁`, those in `ι₂` by `O₂`; each optimizer sees the gradient of its own group. -/
noncomputable def Optimizer.groups (O₁ : Optimizer (EuclideanSpace ℝ ι₁) V₁) (O₂ : Optimizer (EuclideanSpace ℝ ι₂) V₂) : Optimizer (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (V₁ × V₂) where
  start θ₀ := (O₁.start (group₁ θ₀), O₂.start (group₂ θ₀))
  step t s g := (O₁.step t s.1 (group₁ g), O₂.step t s.2 (group₂ g))
  param := joinGroups.comp ((O₁.param.comp (ContinuousLinearMap.fst ℝ V₁ V₂)).prod (O₂.param.comp (ContinuousLinearMap.snd ℝ V₁ V₂)))

theorem Optimizer.groups_regState (O₁ : Optimizer (EuclideanSpace ℝ ι₁) V₁) (O₂ : Optimizer (EuclideanSpace ℝ ι₂) V₂) {T : ℕ} (r : Reg T (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) {t : ℕ} (ht : t ≤ T) :
    (O₁.groups O₂).regState r t = (O₁.regState (Reg.map group₁ r) t, O₂.regState (Reg.map group₂ r) t) := by
  induction t with
  | zero =>
    rw [Optimizer.regState_zero, Optimizer.regState_zero, Optimizer.regState_zero, Reg.slot_map _ _ (Nat.zero_le _), Reg.slot_map _ _ (Nat.zero_le _)]
    rfl
  | succ t ih =>
    rw [Optimizer.regState_succ, Optimizer.regState_succ, Optimizer.regState_succ, ih (Nat.le_of_succ_le ht), Reg.slot_map _ _ ht, Reg.slot_map _ _ ht]
    rfl

/-- **Parameter groups keep the class of smooth optimizers.** -/
theorem SmoothFamily.groups {H₁ H₂ : Type*} {T : ℕ} {O₁ : H₁ → Optimizer (EuclideanSpace ℝ ι₁) V₁} {O₂ : H₂ → Optimizer (EuclideanSpace ℝ ι₂) V₂} (h₁ : SmoothFamily T O₁) (h₂ : SmoothFamily T O₂) :
    SmoothFamily T fun h : H₁ × H₂ => (O₁ h.1).groups (O₂ h.2) where
  param_bdd := by
    obtain ⟨C₁, hC₁⟩ := h₁.param_bdd
    obtain ⟨C₂, hC₂⟩ := h₂.param_bdd
    refine ⟨‖(joinGroups : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ →L[ℝ] EuclideanSpace ℝ (ι₁ ⊕ ι₂))‖ * max C₁ C₂, fun h => ?_⟩
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left ((norm_nonneg _).trans (hC₁ h.1))) fun s => ?_
    refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
    · refine ((O₁ h.1).param.le_opNorm s.1).trans ?_
      exact mul_le_mul ((hC₁ h.1).trans (le_max_left _ _)) (norm_fst_le s) (norm_nonneg _) (le_max_of_le_left ((norm_nonneg _).trans (hC₁ h.1)))
    · refine ((O₂ h.2).param.le_opNorm s.2).trans ?_
      exact mul_le_mul ((hC₂ h.2).trans (le_max_right _ _)) (norm_snd_le s) (norm_nonneg _) (le_max_of_le_left ((norm_nonneg _).trans (hC₁ h.1)))
  state_temp t ht := by
    have e : (fun (h : H₁ × H₂) (r : Reg T (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) => ((O₁ h.1).groups (O₂ h.2)).regState r t)
        = fun h r => ((O₁ h.1).regState (Reg.map group₁ r) t, (O₂ h.2).regState (Reg.map group₂ r) t) := funext fun h => funext fun r => (O₁ h.1).groups_regState (O₂ h.2) r ht
    rw [e]
    exact (((h₁.state_temp t ht).reindex (Prod.fst : H₁ × H₂ → H₁)).comp (UTemp.of_temperate (Reg.map (T := T) (group₁ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ] EuclideanSpace ℝ ι₁)).hasTemperateGrowth)).prodMk
      (((h₂.state_temp t ht).reindex (Prod.snd : H₁ × H₂ → H₂)).comp (UTemp.of_temperate (Reg.map (T := T) (group₂ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ] EuclideanSpace ℝ ι₂)).hasTemperateGrowth))
  step_diff h t ht r := by
    have d₁ := h₁.step_diff h.1 t ht (Reg.map group₁ r)
    have d₂ := h₂.step_diff h.2 t ht (Reg.map group₂ r)
    rw [Reg.slot_map _ _ ht] at d₁ d₂
    rw [(O₁ h.1).groups_regState (O₂ h.2) r ht.le]
    have e₁ : DifferentiableAt ℝ (fun p : (V₁ × V₂) × EuclideanSpace ℝ (ι₁ ⊕ ι₂) => (p.1.1, group₁ p.2))
        (((O₁ h.1).regState (Reg.map group₁ r) t, (O₂ h.2).regState (Reg.map group₂ r) t), Reg.slot (t + 1) r) :=
      (((ContinuousLinearMap.fst ℝ V₁ V₂).comp (ContinuousLinearMap.fst ℝ (V₁ × V₂) (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))).prod
        (group₁.comp (ContinuousLinearMap.snd ℝ (V₁ × V₂) (EuclideanSpace ℝ (ι₁ ⊕ ι₂))))).differentiableAt
    have e₂ : DifferentiableAt ℝ (fun p : (V₁ × V₂) × EuclideanSpace ℝ (ι₁ ⊕ ι₂) => (p.1.2, group₂ p.2))
        (((O₁ h.1).regState (Reg.map group₁ r) t, (O₂ h.2).regState (Reg.map group₂ r) t), Reg.slot (t + 1) r) :=
      (((ContinuousLinearMap.snd ℝ V₁ V₂).comp (ContinuousLinearMap.fst ℝ (V₁ × V₂) (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))).prod
        (group₂.comp (ContinuousLinearMap.snd ℝ (V₁ × V₂) (EuclideanSpace ℝ (ι₁ ⊕ ι₂))))).differentiableAt
    refine DifferentiableAt.prodMk ?_ ?_
    · show DifferentiableAt ℝ ((fun p : V₁ × EuclideanSpace ℝ ι₁ => (O₁ h.1).step t p.1 p.2) ∘ fun p : (V₁ × V₂) × EuclideanSpace ℝ (ι₁ ⊕ ι₂) => (p.1.1, group₁ p.2)) _
      exact DifferentiableAt.comp _ d₁ e₁
    · show DifferentiableAt ℝ ((fun p : V₂ × EuclideanSpace ℝ ι₂ => (O₂ h.2).step t p.1 p.2) ∘ fun p : (V₁ × V₂) × EuclideanSpace ℝ (ι₁ ⊕ ι₂) => (p.1.2, group₂ p.2)) _
      exact DifferentiableAt.comp _ d₂ e₂

end groups

end CVNet
