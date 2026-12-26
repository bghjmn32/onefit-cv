import CVNet.StableTraining.StableRun
import CVNet.StableTraining.OperatorMeasurable
/-! # Runs and transitions: measurability, and which samples they read

The run that leaves out `B`, and the linearised transition along it, read the training points outside
`B` only, and are measurable functions of the data. -/

open MeasureTheory Finset

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem measurable_par (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) : Measurable fun x : Pt K b → Z => S.par x k B t :=
  (S.measurable_run k B t).fst

/-- The run without `B` does not read a point of the test fold or of `B`. -/
theorem par_update (x : Pt K b → Z) {k : Fin K} {B : Finset (Pt K b)} {j : Pt K b} (hj : j.1 = k ∨ j ∈ B) (z : Z) (t : ℕ) :
    S.par (Function.update x j z) k B t = S.par x k B t := by
  unfold par
  rw [S.run_congr (B' := B) (fun _ _ => Iff.rfl) (x' := x)]
  intro p hp hpB
  refine Function.update_of_ne ?_ _ _
  rintro rfl
  exact hj.elim hp hpB

theorem ne_of_mem_trainPts {k : Fin K} {B : Finset (Pt K b)} {j s : Pt K b} (hj : j.1 = k ∨ j ∈ B)
    (hs : s ∈ trainPts k B) : s ≠ j := by
  simp only [trainPts, mem_filter, mem_univ, true_and] at hs
  rintro rfl
  exact hj.elim hs.1 hs.2

theorem stepLin_update (x : Pt K b → Z) {k : Fin K} {B : Finset (Pt K b)} {j : Pt K b} (hj : j.1 = k ∨ j ∈ B) (z : Z) (t : ℕ) :
    S.stepLin (Function.update x j z) k B t = S.stepLin x k B t := by
  unfold stepLin
  rw [S.par_update x hj z t]
  congr 2
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Function.update_of_ne (ne_of_mem_trainPts hj hs)]

theorem transition_update (x : Pt K b → Z) {k : Fin K} {B : Finset (Pt K b)} {j : Pt K b} (hj : j.1 = k ∨ j ∈ B) (z : Z) (e t : ℕ) :
    S.transition (Function.update x j z) k B e t = S.transition x k B e t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [transition, S.stepLin_update x hj z t, ih]

theorem opMeasurable_stepLin (hd : ∀ z, Differentiable ℝ (S.grad z)) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    OpMeasurable fun x : Pt K b → Z => S.stepLin x k B t := by
  unfold stepLin
  refine (OpMeasurable.const _).sub (OpMeasurable.const_smul (OpMeasurable.sum _ fun s _ => OpMeasurable.const_smul ?_ _) _)
  have hr : OpMeasurable fun x : Pt K b → Z => S.read (x s) := opMeasurable_read S.meas_read (measurable_pi_apply s)
  exact hr.adjoint.comp ((opMeasurable_fderiv S.meas_grad hd (measurable_pi_apply s) (hr.apply (S.measurable_par k B t))).comp hr)

theorem opMeasurable_transition (hd : ∀ z, Differentiable ℝ (S.grad z)) (k : Fin K) (B : Finset (Pt K b)) (e t : ℕ) :
    OpMeasurable fun x : Pt K b → Z => S.transition x k B e t := by
  induction t with
  | zero => exact OpMeasurable.const _
  | succ t ih =>
    by_cases h : e ≤ t
    · simp only [transition, h, ite_true]
      exact (S.opMeasurable_stepLin hd k B t).comp ih
    · simp only [transition, h, ite_false]
      exact OpMeasurable.const _

/-- The direction `Φ(t, e)† X_s† ε` in which a deleted point `j` is read by the training point `s`. -/
noncomputable def crossDir (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (s : Pt K b) (e t : ℕ) (ε : E) : Θ :=
  ContinuousLinearMap.adjoint (S.transition x k B e t) (ContinuousLinearMap.adjoint (S.read (x s)) ε)

theorem measurable_crossDir (hd : ∀ z, Differentiable ℝ (S.grad z)) (k : Fin K) (B : Finset (Pt K b)) (s : Pt K b) (e t : ℕ) (ε : E) :
    Measurable fun x : Pt K b → Z => S.crossDir x k B s e t ε := by
  have hr : OpMeasurable fun x : Pt K b → Z => S.read (x s) := opMeasurable_read S.meas_read (measurable_pi_apply s)
  exact (S.opMeasurable_transition hd k B e t).adjoint.apply (hr.adjoint ε)

theorem crossDir_update (x : Pt K b → Z) {k : Fin K} {B : Finset (Pt K b)} {j s : Pt K b} (hj : j ∈ B) (hs : s ∈ trainPts k B)
    (z : Z) (e t : ℕ) (ε : E) : S.crossDir (Function.update x j z) k B s e t ε = S.crossDir x k B s e t ε := by
  unfold crossDir
  rw [S.transition_update x (Or.inr hj) z e t, Function.update_of_ne (ne_of_mem_trainPts (Or.inr hj) hs)]

theorem norm_crossDir_le (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (s : Pt K b) (e t : ℕ) (ε : E) :
    ‖S.crossDir x k B s e t ε‖ ≤ ‖S.transition x k B e t‖ * (‖S.read (x s)‖ * ‖ε‖) := by
  unfold crossDir
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map]

end GDSpec

/-- The norm of an operator is at most the sum of the norms of its values on an orthonormal basis. -/
theorem opNorm_le_sum_basis {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ V) (T : V →L[ℝ] W) : ‖T‖ ≤ ∑ i, ‖T (B i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have e : T v = ∑ i, (inner ℝ (B i) v : ℝ) • T (B i) := by
    conv_lhs => rw [← B.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, OrthonormalBasis.repr_apply_apply]
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [B.norm_eq_one, one_mul]

end
end CVNet
