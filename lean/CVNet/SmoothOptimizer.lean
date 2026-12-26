import CVNet.TemperateFamilies
import CVNet.SgdBatches
/-! # `K`-fold training with an arbitrary smooth optimizer: definitions, and the reduction to a linear history method

* `Optimizer`: internal state, one update from the state and the average gradient of a batch, parameters read from the state. AdamW, SGD with momentum, RMSProp are of
  this form.
* `TrainSetup`: loss and score of one sample as functions of the parameters, the optimizer, the initial parameters of the folds, the batches.
  `TrainSetup.state` is training; `TrainSetup.tangent` is the derivative of training, propagated through the optimizer's own update; `TrainSetup.table` is the table of
  readings obtained from it.
* The reduction. Write the average batch gradients of the steps `0, …, T-1` into a register, one slot per step, next to a slot that holds the initial parameters.
  Along training the register only receives one new entry per step, so it is a *linear* history method (`LSpec`) whose gradient map at step `t` is
  `r ↦ ∇loss (param (state t r))`, the state being a fixed smooth function of the register. In `OptimizerRegister`, `spec_state`, `spec_phi`, `spec_tangent`, `spec_dfold` prove that deletion
  retraining, scores, tangents and the table of readings are the same objects in both descriptions, entry by entry, with no error term. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

/-! ## Optimizers -/

section optimizer
variable {Θ V : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A first-order optimizer on the parameter space `Θ` with internal state in `V`.
* `start θ₀`: the state before the first step, built from the initial parameters;
* `step t s g`: the state after step `t`, when the state is `s` and the average gradient of the batch of step `t` is `g`;
* `param s`: the parameters contained in the state `s`. -/
structure Optimizer (Θ V : Type*) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  start : Θ → V
  step : ℕ → V → Θ → V
  param : V →L[ℝ] Θ

/-- The state after `t` steps, as a function of the initial parameters `θ₀` and of the gradients `g 0, g 1, …` fed to the optimizer. -/
def Optimizer.unroll (O : Optimizer Θ V) (θ₀ : Θ) (g : ℕ → Θ) : ℕ → V
  | 0 => O.start θ₀
  | t + 1 => O.step t (O.unroll θ₀ g t) (g t)

theorem Optimizer.unroll_congr (O : Optimizer Θ V) (θ₀ : Θ) {g g' : ℕ → Θ} {t : ℕ} (h : ∀ τ < t, g τ = g' τ) :
    O.unroll θ₀ g t = O.unroll θ₀ g' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show O.step t (O.unroll θ₀ g t) (g t) = O.step t (O.unroll θ₀ g' t) (g' t)
    rw [ih fun τ hτ => h τ (hτ.trans (Nat.lt_succ_self t)), h t (Nat.lt_succ_self t)]

/-- The register `(θ₀, g₀, …, g_{T-1})`: initial parameters and the average gradients of the `T` steps, with the Euclidean norm. -/
abbrev Reg (T : ℕ) (Θ : Type*) := PiLp 2 fun _ : Fin (T + 1) => Θ

/-- Entry `t` of the register: `slot 0` are the initial parameters, `slot (t + 1)` is the gradient of step `t`. -/
noncomputable def Reg.slot {T : ℕ} (t : ℕ) : Reg T Θ →L[ℝ] Θ :=
  if h : t < T + 1 then PiLp.proj 2 (fun _ : Fin (T + 1) => Θ) ⟨t, h⟩ else 0

/-- The register whose only nonzero entry is entry `t`. -/
noncomputable def Reg.put {T : ℕ} (t : ℕ) : Θ →L[ℝ] Reg T Θ :=
  if h : t < T + 1 then
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (T + 1) => Θ).symm : (Fin (T + 1) → Θ) →L[ℝ] Reg T Θ).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin (T + 1) => Θ) ⟨t, h⟩)
  else 0

theorem Reg.slot_put {T : ℕ} (s : ℕ) {t : ℕ} (ht : t < T + 1) (g : Θ) : Reg.slot s (Reg.put (T := T) t g) = if s = t then g else 0 := by
  unfold Reg.slot Reg.put
  rw [dite_eq_left ht]
  by_cases hs : s < T + 1
  · rw [dite_eq_left hs]
    by_cases hst : s = t
    · subst hst
      simp
    · rw [ite_eq_right hst]
      have h1 : (⟨s, hs⟩ : Fin (T + 1)) ≠ ⟨t, ht⟩ := fun h => hst (by simpa using h)
      simp [h1]
  · rw [dite_eq_right hs, ite_eq_right (by omega)]
    rfl

theorem Reg.put_of_lt {T t : ℕ} (ht : T < t) : (Reg.put t : Θ →L[ℝ] Reg T Θ) = 0 := by
  unfold Reg.put
  rw [dite_eq_right (by omega)]

/-- The state after `t` steps as a function of the register. -/
noncomputable def Optimizer.regState (O : Optimizer Θ V) {T : ℕ} (r : Reg T Θ) (t : ℕ) : V :=
  O.unroll (Reg.slot 0 r) (fun τ => Reg.slot (τ + 1) r) t

theorem Optimizer.regState_zero (O : Optimizer Θ V) {T : ℕ} (r : Reg T Θ) : O.regState r 0 = O.start (Reg.slot 0 r) := rfl

theorem Optimizer.regState_succ (O : Optimizer Θ V) {T : ℕ} (r : Reg T Θ) (t : ℕ) :
    O.regState r (t + 1) = O.step t (O.regState r t) (Reg.slot (t + 1) r) := rfl

end optimizer

/-! ## Training, its derivative, and the table of readings -/

/-- `K`-fold training of a model with parameters in `Θ` by an optimizer: training loss and evaluation score of a single sample as functions of the parameters, the optimizer, the
initial parameters `init k` of fold `k`, and the batches `batch k t` (sets of sample positions fixed before the data are seen). -/
structure TrainSetup (Z Θ V : Type*) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] (K b : ℕ) where
  loss : Z → Θ → ℝ
  score : Z → Θ → ℝ
  opt : Optimizer Θ V
  init : Fin K → Θ
  batch : Fin K → ℕ → Finset (Pt K b)

namespace TrainSetup

section defs
variable {Z Θ V : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ}
  (U : TrainSetup Z Θ V K b)

/-- The gradient fed to the optimizer at step `t` in fold `k` with the points `D` deleted: the sum of the gradients of the remaining training points of the batch, divided by
the batch size. For `D = ∅` it is the gradient of the average training loss of the batch (`batchGrad_eq_gradient`). -/
noncomputable def batchGrad (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) (θ : Θ) : Θ :=
  ((U.batch k t).card : ℝ)⁻¹ • ∑ p ∈ GDSpec.trainPts k D with p ∈ U.batch k t, gradient (U.loss (x p)) θ

/-- **Training.** The state of the optimizer after `t` steps, fold `k`, points `D` deleted from the training set. -/
noncomputable def state (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) : ℕ → V
  | 0 => U.opt.start (U.init k)
  | t + 1 => U.opt.step t (state x k D t) (U.batchGrad x k D t (U.opt.param (state x k D t)))

/-- The parameters after `t` steps. -/
noncomputable def theta (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : Θ := U.opt.param (U.state x k D t)

/-- The score, at the point `ζ`, of the model trained for `T` steps on the training set of fold `k` without `D`. -/
noncomputable def phi (T : ℕ) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (ζ : Z) : ℝ := U.score ζ (U.theta x k D T)

/-- The derivative of the gradient fed at step `t` with respect to the weight of the training point `j`, when the parameters move in the direction `ϑ`:
the gradient of `j` itself if `j` is in the batch, plus the Hessians of the training points of the batch outside `R`, applied to `ϑ`. -/
noncomputable def batchTan (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) (ϑ : Θ) : Θ :=
  ((U.batch k t).card : ℝ)⁻¹ • ((if j ∈ U.batch k t then gradient (U.loss (x j)) (U.theta x k ∅ t) else 0)
    + ∑ p ∈ GDSpec.trainPts k R with p ∈ U.batch k t, fderiv ℝ (gradient (U.loss (x p))) (U.theta x k ∅ t) ϑ)

/-- **The derivative of training** with respect to the weight of the training point `j`, propagated along the saved run through the optimizer's own update:
`ṡ₀ = 0`, `ṡ_{t+1} = D(step t)(s_t, ĝ_t)[ṡ_t, ġ_t]`. The points `R` are left out of the curvature terms. -/
noncomputable def tangent (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) : ℕ → V
  | 0 => 0
  | t + 1 => fderiv ℝ (fun p : V × Θ => U.opt.step t p.1 p.2) (U.state x k ∅ t, U.batchGrad x k ∅ t (U.theta x k ∅ t))
      (tangent x k R j t, U.batchTan x k R j t (U.opt.param (tangent x k R j t)))

/-- **The table read from one training run.** Entry `(i, j)`, `j` in another fold than `i`: the gradient of the score of sample `i` at the trained parameters of the fold of `i`,
paired with the parameter part of the tangent of `j`. The points left out of the curvature are the sampled source points `a l` of the fold `l` of `j`. -/
noncomputable def table (T : ℕ) : ReadTab Z K b := fun x a i j =>
  if i.1 = j.1 then 0 else
    inner ℝ (gradient (U.score (x i)) (U.theta x i.1 ∅ T))
      (U.opt.param (U.tangent x i.1 (univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1) j T))

theorem state_zero (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) : U.state x k D 0 = U.opt.start (U.init k) := rfl

theorem state_succ (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    U.state x k D (t + 1) = U.opt.step t (U.state x k D t) (U.batchGrad x k D t (U.theta x k D t)) := rfl

theorem tangent_succ (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    U.tangent x k R j (t + 1) = fderiv ℝ (fun p : V × Θ => U.opt.step t p.1 p.2) (U.state x k ∅ t, U.batchGrad x k ∅ t (U.theta x k ∅ t))
      (U.tangent x k R j t, U.batchTan x k R j t (U.opt.param (U.tangent x k R j t))) := rfl

/-- The state is the unrolled optimizer fed with the gradients of the run. -/
theorem state_eq_unroll (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    U.state x k D t = U.opt.unroll (U.init k) (fun τ => U.batchGrad x k D τ (U.theta x k D τ)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state_succ, ih]
    show _ = U.opt.step t _ _
    rfl

/-- With nothing deleted and a batch of training points, the gradient fed to the optimizer is the gradient of the average training loss of the batch. -/
theorem batchGrad_eq_gradient (hd : ∀ z, Differentiable ℝ (U.loss z)) (x : Pt K b → Z) (k : Fin K) (t : ℕ)
    (hB : U.batch k t ⊆ GDSpec.trainPts k ∅) (θ : Θ) :
    U.batchGrad x k ∅ t θ = gradient (fun θ => ((U.batch k t).card : ℝ)⁻¹ * ∑ p ∈ U.batch k t, U.loss (x p) θ) θ := by
  unfold batchGrad
  rw [filter_trainPts_of_subset hB, gradient_avg _ _ fun p _ => (hd (x p) θ).hasGradientAt]

end defs

/-! ## The register form -/

section spec
variable {Z Θ V : Type*} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ}

/-- What the register form needs: losses and scores are smooth in the parameters and measurable, the state is a smooth function of the register, and each update is differentiable at
the states and gradients that can occur. -/
structure Regular (U : TrainSetup Z Θ V K b) (T : ℕ) : Prop where
  loss_smooth : ∀ z, ContDiff ℝ ∞ (U.loss z)
  score_smooth : ∀ z, ContDiff ℝ ∞ (U.score z)
  meas_grad : Measurable (uncurry fun z => gradient (U.loss z))
  meas_score : Measurable (uncurry U.score)
  state_smooth : ∀ t ≤ T, ContDiff ℝ ∞ fun r : Reg T Θ => U.opt.regState r t
  step_diff : ∀ t < T, ∀ r : Reg T Θ, DifferentiableAt ℝ (fun p : V × Θ => U.opt.step t p.1 p.2) (U.opt.regState r t, Reg.slot (t + 1) r)

variable (U : TrainSetup Z Θ V K b) {T : ℕ}

/-- Training written on the register: a linear history method whose state is the register. -/
noncomputable def spec (h : U.Regular T) : LSpec Z (Reg T Θ) (Reg T Θ) K b where
  read _ := ContinuousLinearMap.id ℝ (Reg T Θ)
  grad t z r := -Reg.put (t + 1) (gradient (U.loss z) (U.opt.param (U.opt.regState r t)))
  score z r := U.score z (U.opt.param (U.opt.regState r T))
  init k := Reg.put 0 (U.init k)
  α t τ := if τ = t then 1 else 0
  β t τ := if τ = t then 1 else 0
  γ t τ := if τ = t then 1 else 0
  wt k t p := if p ∈ U.batch k t then ((K : ℝ) - 1) * b / (U.batch k t).card else 0
  meas_read _ := measurable_const
  meas_grad t := by
    by_cases ht : t < T
    · have h1 : Measurable fun q : Z × Reg T Θ => (q.1, U.opt.param (U.opt.regState q.2 t)) :=
        measurable_fst.prodMk ((U.opt.param.continuous.comp (h.state_smooth t ht.le).continuous).measurable.comp measurable_snd)
      exact ((-Reg.put (T := T) (Θ := Θ) (t + 1)).continuous.measurable.comp (h.meas_grad.comp h1))
    · have h1 : (Reg.put (t + 1) : Θ →L[ℝ] Reg T Θ) = 0 := Reg.put_of_lt (by omega)
      have h2 : (uncurry fun (z : Z) (r : Reg T Θ) => -Reg.put (T := T) (t + 1) (gradient (U.loss z) (U.opt.param (U.opt.regState r t)))) = fun _ => 0 := by
        funext q
        simp [uncurry, h1]
      rw [h2]
      exact measurable_const
  meas_score := h.meas_score.comp (measurable_fst.prodMk
    ((U.opt.param.continuous.comp (h.state_smooth T le_rfl).continuous).measurable.comp measurable_snd))

end spec

end TrainSetup

/-! ## Smooth families of optimizers -/

/-- **A smooth family of optimizers** `O h`, `h : H` (the index holds the hyperparameters), over `T` steps. As functions of the initial parameters and of the `T` gradients fed to the
optimizer, the states are smooth and their derivatives grow at most polynomially, with constants that do not depend on `h`; each update is differentiable at every state and gradient
that can occur; the read-out of the parameters is bounded. -/
structure SmoothFamily {H Θ V : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℕ) (O : H → Optimizer Θ V) : Prop where
  param_bdd : ∃ C, ∀ h, ‖(O h).param‖ ≤ C
  state_temp : ∀ t ≤ T, UTemp fun (h : H) (r : Reg T Θ) => (O h).regState r t
  step_diff : ∀ h, ∀ t < T, ∀ r : Reg T Θ, DifferentiableAt ℝ (fun p : V × Θ => (O h).step t p.1 p.2) ((O h).regState r t, Reg.slot (t + 1) r)

/-- If the start map and every update are smooth with derivatives of polynomial growth on the whole space, uniformly over the family, the family is smooth. -/
theorem SmoothFamily.of_step {H Θ V : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℕ} {O : H → Optimizer Θ V}
    (hp : ∃ C, ∀ h, ‖(O h).param‖ ≤ C) (h0 : UTemp fun h => (O h).start) (h1 : ∀ t < T, UTemp fun h (p : V × Θ) => (O h).step t p.1 p.2) : SmoothFamily T O where
  param_bdd := hp
  state_temp t ht := by
    induction t with
    | zero => exact h0.comp (f := fun (_ : H) (r : Reg T Θ) => Reg.slot 0 r) (UTemp.of_temperate (Reg.slot (T := T) (Θ := Θ) 0).hasTemperateGrowth)
    | succ t ih =>
      exact (h1 t ht).comp (f := fun (h : H) (r : Reg T Θ) => ((O h).regState r t, Reg.slot (t + 1) r))
        ((ih (Nat.le_of_succ_le ht)).prodMk (UTemp.of_temperate (Reg.slot (T := T) (Θ := Θ) (t + 1)).hasTemperateGrowth))
  step_diff h t ht r := ((h1 t ht).1 h).differentiable (by simp) _

end CVNet
