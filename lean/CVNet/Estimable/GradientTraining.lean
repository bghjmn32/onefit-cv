import CVNet.Estimable.Variance
import CVNet.Dom
/-! # Full-batch gradient training is a symmetric learner

`GDSpec` is the class of training rules of the library: gradient steps with momentum, weight decay and a table of step
sizes. If every training point has weight one at every step (full batch) and all folds start from the same initial
value, then the `K`-fold procedure, retraining after deletions included, is the one of a symmetric learner
(`GDSpec.toCV_eq_kfold`). The exact identities for the trace and for the variance estimate therefore hold for it as they
stand (`GDSpec.integral_trace_fullBatch`, `GDSpec.integral_Vhat_sub_s2_fullBatch`); they need a bounded evaluation loss
and nothing else. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
namespace GDSpec

variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ} (S : GDSpec Z Θ E K b)

/-- The training trajectory (parameters, momentum) from `θ₀` on the multiset `D` of training points, every point with
weight one. -/
noncomputable def runOn (θ₀ : Θ) (D : Multiset Z) : ℕ → Θ × Θ
  | 0 => (θ₀, 0)
  | t + 1 =>
    let θ := (runOn θ₀ D t).1
    let g := (((K : ℝ) - 1) * b)⁻¹ •
      (D.map fun z => (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z θ))).sum
    let m := S.mom t • (runOn θ₀ D t).2 + g
    (S.keep t • θ - S.lr t • m - S.ext t • g, m)

/-- With weights one, the trajectory of fold `k` depends only on the multiset of its training points. -/
theorem run_eq_runOn (hw : ∀ k t s, S.wt k t s = 1) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    S.run x k B t = S.runOn (S.init k) ((trainPts k B).val.map x) t := by
  have hg : ∀ (t : ℕ) (θ : Θ), S.gsum x k B t θ = (((K : ℝ) - 1) * b)⁻¹ •
      (((trainPts k B).val.map x).map fun z => (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z θ))).sum := by
    intro t θ
    unfold gsum
    rw [Multiset.map_map]
    simp only [hw, one_smul]
    rfl
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, runOn, ih, hg]

theorem measurable_gradTerm {α : Type*} [MeasurableSpace α] {z : α → Z} {θ : α → Θ} (hz : Measurable z)
    (hθ : Measurable θ) :
    Measurable fun a => (ContinuousLinearMap.adjoint (S.read (z a))) (S.grad (z a) (S.read (z a) (θ a))) := by
  have h1 : Measurable fun a => S.read (z a) (θ a) := by
    have h := S.measurable_read_uncurry.comp (hz.prodMk hθ)
    exact h
  have h2 : Measurable fun a => S.grad (z a) (S.read (z a) (θ a)) := by
    have h := S.meas_grad.comp (hz.prodMk h1)
    exact h
  have h3 := S.measurable_adjoint_uncurry.comp (hz.prodMk h2)
  exact h3

theorem measurable_gradSum {s : ℕ} {θ : (Fin s → Z) → Θ} (hθ : Measurable θ) :
    Measurable fun y : Fin s → Z => ((univ.val.map y).map fun z =>
      (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z (θ y)))).sum := by
  have h := Finset.measurable_fun_sum (univ : Finset (Fin s)) fun i _ =>
    S.measurable_gradTerm (measurable_pi_apply (X := fun _ : Fin s => Z) i) hθ
  have e : ∀ y : Fin s → Z, ((univ.val.map y).map fun z =>
      (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z (θ y)))).sum
      = ∑ i, (ContinuousLinearMap.adjoint (S.read (y i))) (S.grad (y i) (S.read (y i) (θ y))) := fun y => by
    rw [Multiset.map_map]; rfl
  simp only [e]
  exact h

theorem measurable_runOn (θ₀ : Θ) (s t : ℕ) :
    Measurable fun y : Fin s → Z => S.runOn θ₀ (univ.val.map y) t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have key : ∀ θ m g : (Fin s → Z) → Θ, Measurable θ → Measurable m → Measurable g →
        Measurable fun y => ((S.keep t • θ y - S.lr t • (S.mom t • m y + g y) - S.ext t • g y,
          S.mom t • m y + g y) : Θ × Θ) := by
      intro θ m g hθ hm hg
      have hm' : Measurable fun y => S.mom t • m y + g y := (hm.const_smul (S.mom t)).add hg
      exact (((hθ.const_smul (S.keep t)).sub (hm'.const_smul (S.lr t))).sub (hg.const_smul (S.ext t))).prodMk hm'
    exact key (fun y => (S.runOn θ₀ (univ.val.map y) t).1) (fun y => (S.runOn θ₀ (univ.val.map y) t).2) _ ih.fst ih.snd
      ((S.measurable_gradSum (θ := fun y => (S.runOn θ₀ (univ.val.map y) t).1) ih.fst).const_smul (((K : ℝ) - 1) * b)⁻¹)

/-- The learner given by a training rule: train from `θ₀` for `T` steps on the given points, all with weight one, and
evaluate. -/
noncomputable def learner (θ₀ : Θ) (T : ℕ) {M : ℝ} (hM : ∀ z e, |S.score z e| ≤ M) : Learner Z where
  loss D z := S.score z (S.read z (S.runOn θ₀ D T).1)
  meas s := by
    have h1 : Measurable fun q : (Fin s → Z) × Z => (S.runOn θ₀ (univ.val.map q.1) T).1 :=
      ((S.measurable_runOn θ₀ s T).comp measurable_fst).fst
    have h2 := S.measurable_read_uncurry.comp (measurable_snd.prodMk h1)
    have h3 := S.meas_score.comp (measurable_snd.prodMk h2)
    exact h3
  bdd _ := ⟨M, fun _ _ z => hM z _⟩

/-- **Full-batch training from one initial value is a symmetric learner**, for every set of deleted points. -/
theorem toCV_eq_kfold {θ₀ : Θ} (hi : ∀ k, S.init k = θ₀) (hw : ∀ k t s, S.wt k t s = 1) (T : ℕ) {M : ℝ}
    (hM : ∀ z e, |S.score z e| ≤ M) : S.toCV T = (S.learner θ₀ T hM).kfold K b := by
  have h : (S.toCV T).φ = ((S.learner θ₀ T hM).kfold K b).φ := by
    funext x k B ζ
    show S.score ζ (S.read ζ (S.run x k B T).1) = S.score ζ (S.read ζ (S.runOn θ₀ ((trainPts k B).val.map x) T).1)
    rw [S.run_eq_runOn hw, hi]
  revert h
  generalize S.toCV T = A
  generalize (S.learner θ₀ T hM).kfold K b = A'
  intro h
  cases A; cases A'; cases h; rfl

section Identities
variable (P : Measure Z) [IsProbabilityMeasure P]

/-- **The trace of the deletion table, for full-batch gradient training.** Its expectation is `L = (K-1) b` times the
covariance of two centred held-out losses: the one of `(k,i')` under the model of fold `k` retrained without `(l,j)`,
and the one of `(l,j')` under the model of fold `l` retrained without `(k,i)`. There is no remainder. -/
theorem integral_trace_fullBatch (hb : 2 ≤ b) {θ₀ : Θ} (hi₀ : ∀ k, S.init k = θ₀) (hw : ∀ k t s, S.wt k t s = 1)
    (T : ℕ) {M : ℝ} (hM : ∀ z e, |S.score z e| ≤ M) {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i)
    (hj : j' ≠ j) :
    ∫ x, Qform (center ((S.toCV T).delTable x)) ∂sampleLaw K b P = ((K : ℝ) - 1) * b *
      ∫ x, (S.toCV T).J P x (k, i') {(l, j)} * (S.toCV T).J P x (l, j') {(k, i)} ∂sampleLaw K b P := by
  rw [S.toCV_eq_kfold hi₀ hw T hM]
  exact (S.learner θ₀ T hM).integral_trace P hb hkl hi hj

/-- **The exact bias of the variance estimate, for full-batch gradient training**: `L` times the change of the cross-fold
covariance when each of the two training sets loses one point. -/
theorem integral_Vhat_sub_s2_fullBatch (hK : 2 ≤ K) (hb : 2 ≤ b) {θ₀ : Θ} (hi₀ : ∀ k, S.init k = θ₀)
    (hw : ∀ k t s, S.wt k t s = 1) (T : ℕ) {M : ℝ} (hM : ∀ z e, |S.score z e| ≤ M) {k l : Fin K} (hkl : k ≠ l)
    {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) :
    ∫ x, (S.toCV T).Vhat x ∂sampleLaw K b P - (S.toCV T).s2 P = ((K : ℝ) - 1) * b *
      (∫ x, (S.toCV T).J P x (k, i') {(l, j)} * (S.toCV T).J P x (l, j') {(k, i)} ∂sampleLaw K b P
        - ∫ x, (S.toCV T).J P x (k, i') ∅ * (S.toCV T).J P x (l, j') ∅ ∂sampleLaw K b P) := by
  rw [S.toCV_eq_kfold hi₀ hw T hM]
  exact (S.learner θ₀ T hM).integral_Vhat_sub_s2 P hK hb hkl hi hj

end Identities

end GDSpec
end CVNet
