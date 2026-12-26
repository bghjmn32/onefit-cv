import CVNet.Base
/-! # The operator norm of the data matrix controls all readouts -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet

section
variable {Z Θ E : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K b : ℕ}

theorem continuous_stack (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) :
    Continuous fun ϑ : Θ => √(∑ s, ‖read (x s) ϑ‖ ^ 2) := by
  fun_prop

theorem stackNorm_nonneg (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) : 0 ≤ stackNorm read x := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ϑ, _, rfl⟩
  exact Real.sqrt_nonneg _

theorem stack_le [FiniteDimensional ℝ Θ] (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) (ϑ : Θ) :
    √(∑ s, ‖read (x s) ϑ‖ ^ 2) ≤ stackNorm read x * ‖ϑ‖ := by
  have : ProperSpace Θ := FiniteDimensional.proper_real Θ
  have hbd : BddAbove ((fun ϑ : Θ => √(∑ s, ‖read (x s) ϑ‖ ^ 2)) '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall (0 : Θ) 1).image (continuous_stack read x)).bddAbove
  by_cases h0 : ϑ = 0
  · simp [h0]
  have hn : 0 < ‖ϑ‖ := norm_pos_iff.2 h0
  have hmem : ‖ϑ‖⁻¹ • ϑ ∈ Metric.closedBall (0 : Θ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hle : √(∑ s, ‖read (x s) (‖ϑ‖⁻¹ • ϑ)‖ ^ 2) ≤ stackNorm read x :=
    le_csSup hbd (Set.mem_image_of_mem _ hmem)
  have hsc : √(∑ s, ‖read (x s) (‖ϑ‖⁻¹ • ϑ)‖ ^ 2) = ‖ϑ‖⁻¹ * √(∑ s, ‖read (x s) ϑ‖ ^ 2) := by
    have : ∑ s, ‖read (x s) (‖ϑ‖⁻¹ • ϑ)‖ ^ 2 = (‖ϑ‖⁻¹) ^ 2 * ∑ s, ‖read (x s) ϑ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, norm_smul, norm_inv, norm_norm, mul_pow]
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsc] at hle
  calc √(∑ s, ‖read (x s) ϑ‖ ^ 2) = (‖ϑ‖⁻¹ * √(∑ s, ‖read (x s) ϑ‖ ^ 2)) * ‖ϑ‖ := by
        field_simp
    _ ≤ stackNorm read x * ‖ϑ‖ := mul_le_mul_of_nonneg_right hle hn.le

end

end CVNet
