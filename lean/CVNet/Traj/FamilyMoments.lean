import CVNet.Base
/-! # Moments of even order for a family of directions -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet

section Fam
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lintegral_sum_sq_pow_le {F : Type*} [Fintype F] (P : Measure Z) (read : Z → Θ →L[ℝ] E)
    {m : ℕ} (hm : 1 ≤ m) {D : ℝ} (hD : 0 ≤ D)
    (hint : ∀ ϑ : Θ, Integrable (fun z => ‖read z ϑ‖ ^ (2 * m)) P)
    (hmom : ∀ ϑ : Θ, ∫ z, ‖read z ϑ‖ ^ (2 * m) ∂P ≤ D * ‖ϑ‖ ^ (2 * m)) (ϑ : F → Θ) :
    ∫⁻ z, ENNReal.ofReal ((∑ f, ‖read z (ϑ f)‖ ^ 2) ^ m) ∂P
      ≤ ENNReal.ofReal (D * (∑ f, ‖ϑ f‖ ^ 2) ^ m) := by
  set S : ℝ := ∑ f, ‖ϑ f‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun f _ => by positivity
  rcases hS0.eq_or_lt with h0 | hpos
  · have hz : ∀ f, ϑ f = 0 := by
      intro f
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => by positivity)).1 (hS ▸ h0.symm) f
        (Finset.mem_univ f)
      simpa using this
    have : ∀ z, ENNReal.ofReal ((∑ f, ‖read z (ϑ f)‖ ^ 2) ^ m) = 0 := by
      intro z
      have hm0 : m ≠ 0 := by omega
      simp [hz, hm0]
    simp [this]
  set w : F → ℝ := fun f => ‖ϑ f‖ ^ 2 / S with hw
  set u : Z → F → ℝ := fun z f => ‖read z (ϑ f)‖ ^ 2 / ‖ϑ f‖ ^ 2 with hu
  have hw0 : ∀ f, 0 ≤ w f := fun f => by positivity
  have hw1 : ∑ f, w f = 1 := by
    rw [hw, ← Finset.sum_div, ← hS]; exact div_self hpos.ne'
  have hu0 : ∀ z f, 0 ≤ u z f := fun z f => by positivity
  have hdec : ∀ z, ∑ f, ‖read z (ϑ f)‖ ^ 2 = S * ∑ f, w f * u z f := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ϑ f = 0
    · simp [hw, hu, hf]
    · have : ‖ϑ f‖ ≠ 0 := norm_ne_zero_iff.2 hf
      simp only [hw, hu]
      field_simp
  have hpt : ∀ z, (∑ f, ‖read z (ϑ f)‖ ^ 2) ^ m ≤ S ^ m * ∑ f, w f * u z f ^ m := by
    intro z
    rw [hdec z, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (Real.pow_arith_mean_le_arith_mean_pow univ w (u z) (fun f _ => hw0 f) hw1
        (fun f _ => hu0 z f) m) (by positivity)
  have hum : ∀ z f, u z f ^ m = ‖read z (ϑ f)‖ ^ (2 * m) / ‖ϑ f‖ ^ (2 * m) := by
    intro z f
    simp only [hu]
    rw [div_pow, ← pow_mul, ← pow_mul]
  have hui : ∀ f, Integrable (fun z => u z f ^ m) P := by
    intro f
    simp_rw [hum]
    exact (hint (ϑ f)).div_const _
  have huI : ∀ f, ∫ z, u z f ^ m ∂P ≤ D := by
    intro f
    simp_rw [hum]
    rw [integral_div]
    by_cases hf : ϑ f = 0
    · have hm0 : m ≠ 0 := by omega
      simp [hf, hm0, hD]
    · have : 0 < ‖ϑ f‖ ^ (2 * m) := pow_pos (norm_pos_iff.2 hf) _
      rw [div_le_iff₀ this]
      exact hmom (ϑ f)
  have hI : Integrable (fun z => S ^ m * ∑ f, w f * u z f ^ m) P :=
    (integrable_finsetSum _ fun f _ => (hui f).const_mul _).const_mul _
  calc ∫⁻ z, ENNReal.ofReal ((∑ f, ‖read z (ϑ f)‖ ^ 2) ^ m) ∂P
      ≤ ∫⁻ z, ENNReal.ofReal (S ^ m * ∑ f, w f * u z f ^ m) ∂P :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (∫ z, S ^ m * ∑ f, w f * u z f ^ m ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hI]
        exact ae_of_all _ fun z => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun f _ => mul_nonneg (hw0 f) (pow_nonneg (hu0 z f) _))
    _ ≤ ENNReal.ofReal (D * S ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul, integral_finsetSum _ fun f _ => (hui f).const_mul _, mul_comm D]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ f, ∫ z, w f * u z f ^ m ∂P = ∑ f, w f * ∫ z, u z f ^ m ∂P := by
              simp_rw [integral_const_mul]
          _ ≤ ∑ f, w f * D := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (huI f) (hw0 f)
          _ = D := by rw [← Finset.sum_mul, hw1, one_mul]

end Fam

end CVNet
