import CVNet.Traj.StackNorm
/-! # Measurability and upper bounds for the readout norm -/

open MeasureTheory Finset

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K b : ℕ}

omit [MeasurableSpace Z] in
theorem feat_stackNorm_le (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) {B : ℝ}
    (h : ∀ ϑ : Θ, ‖ϑ‖ ≤ 1 → √(∑ s, ‖read (x s) ϑ‖ ^ 2) ≤ B) : stackNorm read x ≤ B := by
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)⟩ ?_
  rintro _ ⟨ϑ, hϑ, rfl⟩
  exact h ϑ (by simpa using hϑ)

theorem feat_measurable_stackNorm [FiniteDimensional ℝ Θ] (read : Z → Θ →L[ℝ] E)
    (hr : ∀ ϑ : Θ, Measurable fun z => ‖read z ϑ‖) :
    Measurable fun x : Pt K b → Z => stackNorm read x := by
  have : ProperSpace Θ := FiniteDimensional.proper_real Θ
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Metric.closedBall (0 : Θ) 1)
  have hcount : Countable D := hDc.to_subtype
  have key : ∀ x : Pt K b → Z, stackNorm read x =
      ⨆ ϑ : D, √(∑ s, ‖read (x s) ((ϑ : Metric.closedBall (0 : Θ) 1) : Θ)‖ ^ 2) := by
    intro x
    rw [stackNorm, sSup_image']
    exact (hDd.ciSup' (f := fun ϑ : Metric.closedBall (0 : Θ) 1 => √(∑ s, ‖read (x s) (ϑ : Θ)‖ ^ 2))
      ((continuous_stack read x).comp continuous_subtypeVal)).symm
  simp only [key]
  refine Measurable.iSup fun ϑ => ?_
  refine Real.continuous_sqrt.measurable.comp ?_
  refine Finset.measurable_sum _ fun s _ => ?_
  exact ((hr _).comp (measurable_pi_apply s)).pow_const 2

end

end CVNet
