import CVNet.TrainingNoise
import CVNet.ClockLoss
/-! # Training with noise in the loss is training with a clock

The reduction of training with noise in the loss (`NoisySetup`) to training with a fixed loss and a second parameter group, the clock (`NoisySetup.ext`): `NoisySetup.ext_state`, `ext_phi`, `ext_tangent`, `ext_table` say
that states, scores, tangents and the table of readings are the same in both descriptions, entry by entry and with no error term. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

/-! ## Registers with given entries -/

section reg
variable {Θ V : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The register with initial parameters `θ₀` and gradients `g 0, …, g (T - 1)`. -/
noncomputable def Reg.ofSeq {T : ℕ} (θ₀ : Θ) (g : ℕ → Θ) : Reg T Θ := Reg.put 0 θ₀ + ∑ τ ∈ range T, Reg.put (τ + 1) (g τ)

theorem Reg.slot_zero_ofSeq {T : ℕ} (θ₀ : Θ) (g : ℕ → Θ) : Reg.slot 0 (Reg.ofSeq (T := T) θ₀ g) = θ₀ := by
  unfold Reg.ofSeq
  rw [map_add, map_sum, Reg.slot_put 0 (Nat.succ_pos T), ite_eq_left rfl, sum_eq_zero, add_zero]
  intro τ hτ
  rw [Reg.slot_put 0 (by have := mem_range.1 hτ; omega), ite_eq_right (by omega)]

theorem Reg.slot_succ_ofSeq {T : ℕ} (θ₀ : Θ) (g : ℕ → Θ) {t : ℕ} (ht : t < T) : Reg.slot (t + 1) (Reg.ofSeq (T := T) θ₀ g) = g t := by
  unfold Reg.ofSeq
  rw [map_add, map_sum, Reg.slot_put (t + 1) (Nat.succ_pos T), ite_eq_right (by omega), zero_add, sum_eq_single t]
  · rw [Reg.slot_put (t + 1) (by omega), ite_eq_left rfl]
  · intro τ hτ hne
    rw [Reg.slot_put (t + 1) (by have := mem_range.1 hτ; omega), ite_eq_right (by omega)]
  · intro h
    exact absurd (mem_range.2 ht) h

theorem Optimizer.regState_ofSeq (O : Optimizer Θ V) {T : ℕ} (θ₀ : Θ) (g : ℕ → Θ) {t : ℕ} (ht : t ≤ T) : O.regState (Reg.ofSeq (T := T) θ₀ g) t = O.unroll θ₀ g t := by
  unfold Optimizer.regState
  rw [Reg.slot_zero_ofSeq]
  exact O.unroll_congr _ fun τ hτ => Reg.slot_succ_ofSeq θ₀ g (lt_of_lt_of_le hτ ht)

end reg

namespace NoisySetup

section ext
variable {Z V ι : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ} (U : NoisySetup Z (EuclideanSpace ℝ ι) V K b) (T : ℕ)

/-- The same training with a second parameter group, the clock; the loss is `∑ (clock coordinate (k, t)) * loss k t`. -/
noncomputable def ext : TrainSetup Z (EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))) (V × Clock K T) K b where
  loss z := clockLoss fun q => U.loss q.1 q.2 z
  score z ϑ := U.score z (group₁ ϑ)
  opt := U.opt.groups (clock K T)
  init k := joinGroups (U.init k, tick K T k 0)
  batch := U.batch

/-- What the reduction needs of the training losses and of the optimizer. -/
structure Smooth : Prop where
  loss_smooth : ∀ k, ∀ t < T, ∀ z, ContDiff ℝ ∞ (U.loss k t z)
  score_smooth : ∀ z, ContDiff ℝ ∞ (U.score z)
  step_diff : ∀ t < T, ∀ r : Reg T (EuclideanSpace ℝ ι), DifferentiableAt ℝ (fun p : V × EuclideanSpace ℝ ι => U.opt.step t p.1 p.2) (U.opt.regState r t, Reg.slot (t + 1) r)

variable {U T} (hU : U.Smooth T)

include hU in
theorem ext_batchGrad (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {t : ℕ} (ht : t < T) (θ : EuclideanSpace ℝ ι) :
    group₁ ((U.ext T).batchGrad x k D t (joinGroups (θ, tick K T k t))) = U.batchGrad x k D t θ := by
  unfold TrainSetup.batchGrad batchGrad
  rw [map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  refine (group₁_gradient_clockLoss (ℓ := fun q : Fin K × Fin T => U.loss q.1 q.2 (x p)) (fun q => (hU.loss_smooth q.1 q.2 q.2.isLt (x p)).differentiable (by simp)) _).trans ?_
  rw [group₂_joinGroups, group₁_joinGroups]
  exact sum_tick k ht fun q => gradient (U.loss q.1 q.2 (x p)) θ

include hU in
/-- **Same training run**, next to the clock. -/
theorem ext_state (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) : (U.ext T).state x k D t = (U.state x k D t, tick K T k t) := by
  induction t with
  | zero =>
    show (U.opt.start (group₁ (joinGroups (U.init k, tick K T k 0))), group₂ (joinGroups (U.init k, tick K T k 0))) = _
    rw [group₁_joinGroups, group₂_joinGroups]
    rfl
  | succ t ih =>
    have h1 := ih (Nat.le_of_succ_le ht)
    rw [TrainSetup.state_succ]
    unfold TrainSetup.theta
    rw [h1]
    show (U.opt.step t (U.state x k D t) (group₁ ((U.ext T).batchGrad x k D t (joinGroups (U.opt.param (U.state x k D t), tick K T k t)))), advance K T (tick K T k t)) = _
    rw [ext_batchGrad hU x k D ht, advance_tick]
    rfl

include hU in
theorem ext_theta (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) : (U.ext T).theta x k D t = joinGroups (U.theta x k D t, tick K T k t) := by
  unfold TrainSetup.theta
  rw [ext_state hU x k D ht]
  rfl

include hU in
/-- **Same scores.** -/
theorem ext_phi : (U.ext T).phi T = U.phi T := by
  funext x k D ζ
  show U.score ζ (group₁ ((U.ext T).theta x k D T)) = _
  rw [ext_theta hU x k D le_rfl, group₁_joinGroups]
  rfl

include hU in
theorem ext_batchTan (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) {t : ℕ} (ht : t < T) (d : EuclideanSpace ℝ ι) :
    group₁ ((U.ext T).batchTan x k R j t (joinGroups (d, 0))) = U.batchTan x k R j t d := by
  unfold TrainSetup.batchTan batchTan
  rw [map_smul, map_add, map_sum, ext_theta hU x k ∅ ht.le]
  congr 2
  · by_cases hj : j ∈ U.batch k t
    · have h1 : j ∈ (U.ext T).batch k t := hj
      rw [ite_eq_left h1, ite_eq_left hj]
      refine (group₁_gradient_clockLoss (ℓ := fun q : Fin K × Fin T => U.loss q.1 q.2 (x j)) (fun q => (hU.loss_smooth q.1 q.2 q.2.isLt (x j)).differentiable (by simp)) _).trans ?_
      rw [group₂_joinGroups, group₁_joinGroups]
      exact sum_tick k ht fun q => gradient (U.loss q.1 q.2 (x j)) (U.theta x k ∅ t)
    · have h1 : j ∉ (U.ext T).batch k t := hj
      rw [ite_eq_right h1, ite_eq_right hj, map_zero]
  · refine sum_congr rfl fun p _ => ?_
    refine (group₁_hess_clockLoss (ℓ := fun q : Fin K × Fin T => U.loss q.1 q.2 (x p)) (fun q => hU.loss_smooth q.1 q.2 q.2.isLt (x p)) _ _ (group₂_joinGroups (d, 0))).trans ?_
    rw [group₂_joinGroups, group₁_joinGroups, group₁_joinGroups]
    exact sum_tick k ht fun q => fderiv ℝ (gradient (U.loss q.1 q.2 (x p))) (U.theta x k ∅ t) d

include hU in
theorem step_diff_run (x : Pt K b → Z) (k : Fin K) {t : ℕ} (ht : t < T) :
    DifferentiableAt ℝ (fun p : V × EuclideanSpace ℝ ι => U.opt.step t p.1 p.2) (U.state x k ∅ t, U.batchGrad x k ∅ t (U.theta x k ∅ t)) := by
  have h1 := hU.step_diff t ht (Reg.ofSeq (U.init k) fun τ => U.batchGrad x k ∅ τ (U.theta x k ∅ τ))
  rwa [Optimizer.regState_ofSeq _ _ _ ht.le, Reg.slot_succ_ofSeq _ _ ht, ← state_eq_unroll] at h1

include hU in
/-- **Same tangent**; the clock does not depend on the data. -/
theorem ext_tangent (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) {t : ℕ} (ht : t ≤ T) : (U.ext T).tangent x k R j t = (U.tangent x k R j t, 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (Nat.le_of_succ_le ht)
    have hs := ext_state hU x k ∅ (Nat.le_of_succ_le ht)
    have hθ := ext_theta hU x k ∅ (Nat.le_of_succ_le ht)
    set g := (U.ext T).batchGrad x k ∅ t ((U.ext T).theta x k ∅ t) with hg
    have hg1 : group₁ g = U.batchGrad x k ∅ t (U.theta x k ∅ t) := by rw [hg, hθ, ext_batchGrad hU x k ∅ ht]
    have hstep := step_diff_run hU x k ht
    rw [← hg1] at hstep
    rw [TrainSetup.tangent_succ, hs, h1, ← hg]
    refine (fderiv_groups_clock U.opt t (tick K T k t) hstep (U.tangent x k R j t) 0 ((U.ext T).batchTan x k R j t (joinGroups (U.opt.param (U.tangent x k R j t), 0)))).trans ?_
    rw [ext_batchTan hU x k R j ht, hg1, map_zero]
    rfl

include hU in
/-- **Same table of readings.** -/
theorem ext_table : (U.ext T).table T = U.table T := by
  funext x a i j
  unfold TrainSetup.table table
  by_cases hij : i.1 = j.1
  · rw [ite_eq_left hij, ite_eq_left hij]
  · rw [ite_eq_right hij, ite_eq_right hij, ext_tangent hU x i.1 _ j le_rfl, ext_theta hU x i.1 ∅ le_rfl, inner_gradient, inner_gradient]
    set θ := joinGroups (U.theta x i.1 ∅ T, tick K T i.1 T) with hθ
    have h1 : HasFDerivAt ((U.ext T).score (x i)) ((fderiv ℝ (U.score (x i)) (group₁ θ)).comp group₁) θ :=
      ((hU.score_smooth (x i)).differentiable (by simp) (group₁ θ)).hasFDerivAt.comp θ group₁.hasFDerivAt
    have h2 : group₁ θ = U.theta x i.1 ∅ T := group₁_joinGroups _
    rw [h1.fderiv]
    refine Eq.trans ?_ (congrArg (fderiv ℝ (U.score (x i)) (U.theta x i.1 ∅ T))
      (group₁_joinGroups (U.opt.param (U.tangent x i.1 (univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1) j T), (0 : Clock K T))))
    rw [← h2]
    rfl

end ext

end NoisySetup

end CVNet
