import CVNet.ParameterGroups
import CVNet.OptimizerBars
/-! # Noise in the training loss: dropout and random augmentation

`NoisySetup`: `K`-fold training in which the training loss of a sample may depend on the fold and on the step. Dropout and random augmentation have this form: a sample carries its own noise, one draw for every
fold and every step, `loss k t z` is the loss of `z` under the draw of fold `k` and step `t`, and `score` is computed without noise. The noise is part of the sample, so it is independent between samples and is
the same in the training run and in the deletion runs.

The definitions `state`, `tangent`, `table` are those of `TrainSetup`, with `loss k t` in place of `loss`. The reduction to `smooth_optimizer_bars` adds a second parameter group, a clock with one coordinate for
every pair (fold, step): it starts at the indicator of `(k, 0)`, is advanced by one step at every update, and multiplies the losses (`clockLoss` in `ClockLoss`). `NoiseReduction` proves that states, tangents and
tables are the same objects in both descriptions; `NoisyTrainingBars` states the interval theorem.

* `NoisySetup`: training, its derivative and the table of readings, with noise in the loss;
* `Clock`, `tick`, `advance`, `clock`: the clock and its update, an optimizer that ignores its gradient. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

/-! ## Training with noise -/

/-- `K`-fold training with noise in the training loss. `loss k t z θ` is the training loss of the sample `z` in fold `k` at step `t`; the evaluation score has no noise. -/
structure NoisySetup (Z Θ V : Type*) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] (K b : ℕ) where
  loss : Fin K → ℕ → Z → Θ → ℝ
  score : Z → Θ → ℝ
  opt : Optimizer Θ V
  init : Fin K → Θ
  batch : Fin K → ℕ → Finset (Pt K b)

namespace NoisySetup

section defs
variable {Z Θ V : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ} (U : NoisySetup Z Θ V K b)

/-- The gradient fed to the optimizer at step `t` in fold `k` with the points `D` deleted: the gradients of the losses of this fold and step, summed over the remaining training points of the batch and divided
by the batch size. -/
noncomputable def batchGrad (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) (θ : Θ) : Θ :=
  ((U.batch k t).card : ℝ)⁻¹ • ∑ p ∈ GDSpec.trainPts k D with p ∈ U.batch k t, gradient (U.loss k t (x p)) θ

/-- **Training.** The state of the optimizer after `t` steps, fold `k`, points `D` deleted from the training set. -/
noncomputable def state (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) : ℕ → V
  | 0 => U.opt.start (U.init k)
  | t + 1 => U.opt.step t (state x k D t) (U.batchGrad x k D t (U.opt.param (state x k D t)))

/-- The parameters after `t` steps. -/
noncomputable def theta (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : Θ := U.opt.param (U.state x k D t)

/-- The score, at the point `ζ`, of the model trained for `T` steps on the training set of fold `k` without `D`. -/
noncomputable def phi (T : ℕ) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (ζ : Z) : ℝ := U.score ζ (U.theta x k D T)

/-- The derivative of the gradient fed at step `t` with respect to the weight of the training point `j`, when the parameters move in the direction `ϑ`; the points `R` are left out of the curvature. -/
noncomputable def batchTan (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) (ϑ : Θ) : Θ :=
  ((U.batch k t).card : ℝ)⁻¹ • ((if j ∈ U.batch k t then gradient (U.loss k t (x j)) (U.theta x k ∅ t) else 0)
    + ∑ p ∈ GDSpec.trainPts k R with p ∈ U.batch k t, fderiv ℝ (gradient (U.loss k t (x p))) (U.theta x k ∅ t) ϑ)

/-- **The derivative of training** with respect to the weight of the training point `j`, propagated along the saved run through the optimizer's own update. -/
noncomputable def tangent (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) : ℕ → V
  | 0 => 0
  | t + 1 => fderiv ℝ (fun p : V × Θ => U.opt.step t p.1 p.2) (U.state x k ∅ t, U.batchGrad x k ∅ t (U.theta x k ∅ t))
      (tangent x k R j t, U.batchTan x k R j t (U.opt.param (tangent x k R j t)))

/-- **The table read from one training run.** -/
noncomputable def table (T : ℕ) : ReadTab Z K b := fun x a i j =>
  if i.1 = j.1 then 0 else
    inner ℝ (gradient (U.score (x i)) (U.theta x i.1 ∅ T))
      (U.opt.param (U.tangent x i.1 (univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1) j T))

/-- The state is the unrolled optimizer fed with the gradients of the run. -/
theorem state_eq_unroll (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    U.state x k D t = U.opt.unroll (U.init k) (fun τ => U.batchGrad x k D τ (U.theta x k D τ)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show U.opt.step t (U.state x k D t) (U.batchGrad x k D t (U.theta x k D t)) = _
    rw [ih]
    show _ = U.opt.step t _ _
    rw [← ih]

/-- With nothing deleted and a batch of training points, the gradient fed to the optimizer at step `t` is the gradient of the average training loss of the batch, computed with the noise of this fold and step. -/
theorem batchGrad_eq_gradient (x : Pt K b → Z) (k : Fin K) (t : ℕ) (hd : ∀ z, Differentiable ℝ (U.loss k t z)) (hB : U.batch k t ⊆ GDSpec.trainPts k ∅) (θ : Θ) :
    U.batchGrad x k ∅ t θ = gradient (fun θ => ((U.batch k t).card : ℝ)⁻¹ * ∑ p ∈ U.batch k t, U.loss k t (x p) θ) θ :=
  TrainSetup.batchGrad_eq_gradient (Z := Z) (V := V) { loss := U.loss k t, score := U.score, opt := U.opt, init := U.init, batch := U.batch } hd x k t hB θ

end defs

end NoisySetup

/-! ## The clock -/

section clock
variable (K T : ℕ)

/-- One coordinate for every pair (fold, step). -/
abbrev Clock := EuclideanSpace ℝ (Fin K × Fin T)

/-- The indicator of the pair `(k, t)`; it is zero for `t ≥ T`. -/
noncomputable def tick (k : Fin K) (t : ℕ) : Clock K T := WithLp.toLp 2 fun q => if q.1 = k ∧ (q.2 : ℕ) = t then 1 else 0

/-- Advance the clock by one step. -/
noncomputable def advance : Clock K T →L[ℝ] Clock K T :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => WithLp.toLp 2 fun q => if (q.2 : ℕ) = 0 then 0 else s (q.1, ⟨(q.2 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩)
      map_add' := fun s s' => by ext q; by_cases h : (q.2 : ℕ) = 0 <;> simp [h]
      map_smul' := fun a s => by ext q; by_cases h : (q.2 : ℕ) = 0 <;> simp [h] }

variable {K T}

theorem advance_tick (k : Fin K) (t : ℕ) : advance K T (tick K T k t) = tick K T k (t + 1) := by
  ext q
  show (if (q.2 : ℕ) = 0 then (0 : ℝ) else if q.1 = k ∧ (q.2 : ℕ) - 1 = t then 1 else 0) = if q.1 = k ∧ (q.2 : ℕ) = t + 1 then 1 else 0
  by_cases h : (q.2 : ℕ) = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    have h1 : (q.2 : ℕ) - 1 = t ↔ (q.2 : ℕ) = t + 1 := by omega
    simp only [h1]

theorem sum_tick {E : Type*} [AddCommGroup E] [Module ℝ E] (k : Fin K) {t : ℕ} (ht : t < T) (f : Fin K × Fin T → E) : ∑ q, tick K T k t q • f q = f (k, ⟨t, ht⟩) := by
  rw [sum_eq_single (k, ⟨t, ht⟩)]
  · show (if k = k ∧ t = t then (1 : ℝ) else 0) • _ = _
    rw [ite_eq_left ⟨rfl, rfl⟩, one_smul]
  · intro q _ hq
    show (if q.1 = k ∧ (q.2 : ℕ) = t then (1 : ℝ) else 0) • _ = _
    rw [ite_eq_right fun h => hq (Prod.ext h.1 (Fin.ext h.2)), zero_smul]
  · intro h
    exact absurd (mem_univ _) h

theorem norm_tick_le (k : Fin K) (t : ℕ) : ‖tick K T k t‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.2 ?_
  have h1 : ∀ q : Fin K × Fin T, ‖tick K T k t q‖ ^ 2 = if q.1 = k ∧ (q.2 : ℕ) = t then (1 : ℝ) else 0 := fun q => by
    show ‖(if q.1 = k ∧ (q.2 : ℕ) = t then (1 : ℝ) else 0)‖ ^ 2 = _
    split_ifs <;> simp
  simp only [h1]
  rw [sum_boole]
  have h2 : #{q : Fin K × Fin T | q.1 = k ∧ (q.2 : ℕ) = t} ≤ 1 := card_le_one.2 fun a ha c hc => by
    have h3 := (mem_filter.1 ha).2
    have h4 := (mem_filter.1 hc).2
    exact Prod.ext (h3.1.trans h4.1.symm) (Fin.ext (h3.2.trans h4.2.symm))
  exact_mod_cast h2

variable (K T)

/-- The clock as an optimizer that ignores its gradient. -/
noncomputable def clock : Optimizer (Clock K T) (Clock K T) where
  start s := s
  step _ s _ := advance K T s
  param := ContinuousLinearMap.id ℝ (Clock K T)

theorem clock_smooth : SmoothFamily T fun _ : Unit => clock K T :=
  SmoothFamily.of_step ⟨‖ContinuousLinearMap.id ℝ (Clock K T)‖, fun _ => le_rfl⟩ UTemp.id' fun _ _ =>
    UTemp.of_temperate (f := fun p : Clock K T × Clock K T => advance K T p.1) ((advance K T).comp (ContinuousLinearMap.fst ℝ (Clock K T) (Clock K T))).hasTemperateGrowth

end clock

/-! ## The derivative of an update next to the clock -/

/-- Derivative of an update of two parameter groups, the second of which is linear and ignores the gradient. -/
theorem fderiv_pair_step {V S G G' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {f : V × G' → V} (A : S →L[ℝ] S) (L : G →L[ℝ] G') {v : V} (s : S) {g : G} (hf : DifferentiableAt ℝ f (v, L g)) (dv : V) (ds : S) (dg : G) :
    fderiv ℝ (fun p : (V × S) × G => (f (p.1.1, L p.2), A p.1.2)) ((v, s), g) ((dv, ds), dg) = (fderiv ℝ f (v, L g) (dv, L dg), A ds) := by
  let L₁ : (V × S) × G →L[ℝ] V × G' := ((ContinuousLinearMap.fst ℝ V S).comp (ContinuousLinearMap.fst ℝ (V × S) G)).prod (L.comp (ContinuousLinearMap.snd ℝ (V × S) G))
  let L₂ : (V × S) × G →L[ℝ] S := A.comp ((ContinuousLinearMap.snd ℝ V S).comp (ContinuousLinearMap.fst ℝ (V × S) G))
  have h1 : HasFDerivAt (fun p : (V × S) × G => f (L₁ p)) ((fderiv ℝ f (v, L g)).comp L₁) ((v, s), g) :=
    HasFDerivAt.comp (g := f) (f := fun p => L₁ p) ((v, s), g) hf.hasFDerivAt L₁.hasFDerivAt
  have h2 : HasFDerivAt (fun p : (V × S) × G => (f (p.1.1, L p.2), A p.1.2)) (((fderiv ℝ f (v, L g)).comp L₁).prod L₂) ((v, s), g) := h1.prodMk L₂.hasFDerivAt
  rw [h2.fderiv]
  rfl

/-- Derivative of one update of the optimizer `O` next to the clock. -/
theorem fderiv_groups_clock {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {K T : ℕ} (O : Optimizer (EuclideanSpace ℝ ι) V) (t : ℕ) {v : V} (s : Clock K T)
    {g : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))} (hf : DifferentiableAt ℝ (fun p : V × EuclideanSpace ℝ ι => O.step t p.1 p.2) (v, group₁ g)) (dv : V) (ds : Clock K T)
    (dg : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))) :
    fderiv ℝ (fun p : (V × Clock K T) × EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) => (O.groups (clock K T)).step t p.1 p.2) ((v, s), g) ((dv, ds), dg)
      = (fderiv ℝ (fun p : V × EuclideanSpace ℝ ι => O.step t p.1 p.2) (v, group₁ g) (dv, group₁ dg), advance K T ds) :=
  fderiv_pair_step (V := V) (S := Clock K T) (G := EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))) (G' := EuclideanSpace ℝ ι) (f := fun p : V × EuclideanSpace ℝ ι => O.step t p.1 p.2)
    (advance K T) (group₁ (ι₁ := ι) (ι₂ := Fin K × Fin T)) s hf dv ds dg

end CVNet
