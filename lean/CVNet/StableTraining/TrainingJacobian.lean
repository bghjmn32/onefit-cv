import CVNet.StableTraining.FoldRuns
/-! # The transition operators are Jacobians of the training map

A check on the definitions used in `GDSpec.StableAt`: `stepLin` is the derivative of one training
step at the current parameters, and `transition e t` is the derivative of the map that sends the
parameters at time `e` to the parameters at time `t`. So the envelope condition speaks about the
sensitivity of the actual training run. -/

open Finset ContinuousLinearMap

namespace CVNet.GDSpec

variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- one training step without momentum, as a map of the parameters -/
noncomputable def stepMap (S : GDSpec Z Θ E K b) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b))
    (t : ℕ) (ϑ : Θ) : Θ := S.keep t • ϑ - S.lr t • S.gsum x k B t ϑ

/-- parameters at time `t` as a function of the parameters at time `e` -/
noncomputable def flow (S : GDSpec Z Θ E K b) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b))
    (e : ℕ) : ℕ → Θ → Θ
  | 0 => id
  | t + 1 => if e ≤ t then S.stepMap x k B t ∘ flow S x k B e t else id

variable {S : GDSpec Z Θ E K b} {A : ℝ} (hS : S.PlainGD A) (x : Pt K b → Z) (k : Fin K)
  (B : Finset (Pt K b))
include hS

theorem par_succ_eq_stepMap (t : ℕ) : S.par x k B (t + 1) = S.stepMap x k B t (S.par x k B t) :=
  StableTraining.par_succ hS x k B t

theorem flow_par {e t : ℕ} (h : e ≤ t) : S.flow x k B e t (S.par x k B e) = S.par x k B t := by
  induction t with
  | zero => rw [Nat.le_zero.1 h]; rfl
  | succ t ih =>
    show (if e ≤ t then S.stepMap x k B t ∘ S.flow x k B e t else id) _ = _
    by_cases h1 : e ≤ t
    · rw [ite_eq_left h1, Function.comp_apply, ih h1, par_succ_eq_stepMap hS]
    · rw [ite_eq_right h1, show e = t + 1 by omega]; rfl

/-- `stepLin` is the derivative of one training step -/
theorem hasFDerivAt_stepMap (t : ℕ) :
    HasFDerivAt (S.stepMap x k B t) (S.stepLin x k B t) (S.par x k B t) := by
  have h1 : ∀ s ∈ trainPts k B, HasFDerivAt
      (fun ϑ => S.wt k t s • (adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) ϑ)))
      (S.wt k t s • ((adjoint (S.read (x s))) ∘L
        (fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t))) ∘L (S.read (x s))))
      (S.par x k B t) := fun s _ => by
    have h2 : HasFDerivAt (S.grad (x s)) (fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t)))
        (S.read (x s) (S.par x k B t)) :=
      ((hS.grad_smooth (x s)).differentiable (by norm_num) _).hasFDerivAt
    exact (((adjoint (S.read (x s))).hasFDerivAt.comp _
      (h2.comp _ (S.read (x s)).hasFDerivAt)).const_smul _)
  have h3 := ((HasFDerivAt.fun_sum h1).const_smul (((K : ℝ) - 1) * b)⁻¹).const_smul (S.lr t)
  have h4 := ((hasFDerivAt_id (𝕜 := ℝ) (S.par x k B t)).const_smul (S.keep t)).sub h3
  unfold stepLin
  rw [mul_smul]
  exact h4

/-- `transition e t` is the derivative, at the current run, of the parameters at time `t` with
respect to the parameters at time `e` -/
theorem hasFDerivAt_flow {e t : ℕ} (h : e ≤ t) :
    HasFDerivAt (S.flow x k B e t) (S.transition x k B e t) (S.par x k B e) := by
  induction t with
  | zero => exact hasFDerivAt_id _
  | succ t ih =>
    show HasFDerivAt (if e ≤ t then S.stepMap x k B t ∘ S.flow x k B e t else id)
      (if e ≤ t then (S.stepLin x k B t) ∘L (S.transition x k B e t)
        else ContinuousLinearMap.id ℝ Θ) _
    by_cases h1 : e ≤ t
    · rw [ite_eq_left h1, ite_eq_left h1]
      refine HasFDerivAt.comp _ ?_ (ih h1)
      rw [flow_par hS x k B h1]
      exact hasFDerivAt_stepMap hS x k B t
    · rw [ite_eq_right h1, ite_eq_right h1]
      exact hasFDerivAt_id _

end CVNet.GDSpec
