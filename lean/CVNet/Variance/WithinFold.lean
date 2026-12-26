import CVNet.Variance.SampleVariance
/-! # Within-fold sample variance against conditional variance -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
  {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

theorem integral_Dfold_sub (hK : 2 ≤ K) (hb : 2 ≤ b) (k : Fin K) :
    ∫ x, |A.Dfold x k - A.condVar P x k ∅| ∂sampleLaw K b P
      ≤ K * (16 * M ^ 4 + 1 + 4 * M ^ 2) / √((K : ℝ) * b) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set s : ℝ := √((K : ℝ) * b) with hs
  have hs2 : s ^ 2 = (K : ℝ) * b := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs1 : 1 ≤ s := by nlinarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have bS1 : BM fun x => ∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅) :=
    BM.sum _ fun i _ => ((A.bm_J P hM (k, i) ∅).pow 2).sub (A.bm_condVar P hM k ∅)
  have bS2 : BM fun x => (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / b :=
    ((BM.sum _ fun i _ => A.bm_J P hM (k, i) ∅).pow 2).div_const _
  have bcV := A.bm_condVar P hM k ∅
  have hcV : ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P ≤ M ^ 2 := by
    have h : ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P ≤ ∫ _x, M ^ 2 ∂sampleLaw K b P :=
      integral_mono bcV.integrable (BM.const _).integrable fun x => (A.condVar_le P hM x k ∅).2
    simpa using h
  have hS1 : ∫ x, |∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)| ∂sampleLaw K b P
      ≤ (16 * M ^ 4 + 1) * s / 2 := by
    refine (integral_abs_le_of_sq bS1 (s := 1 / s) (by positivity)).trans ?_
    have h1 := A.integral_sq_sum_Jsq P hM k
    have h2 : 1 / s * ∫ x, (∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)) ^ 2 ∂sampleLaw K b P
        ≤ 16 * M ^ 4 * s := by
      calc _ ≤ 1 / s * (b * (16 * M ^ 4)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 / s * (s ^ 2 * (16 * M ^ 4)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            rw [hs2]; nlinarith
        _ = 16 * M ^ 4 * s := by field_simp
    have h3 : 1 / (1 / s) = s := by field_simp
    rw [h3]
    linarith
  have hS2 : ∫ x, (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / b ∂sampleLaw K b P ≤ M ^ 2 := by
    rw [integral_div, A.integral_foldSum_sq P hM k, mul_div_cancel_left₀ _ (by positivity : (b : ℝ) ≠ 0)]
    exact hcV
  have hpt : ∀ x, |A.Dfold x k - A.condVar P x k ∅|
      ≤ (|∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)|
          + (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / b + A.condVar P x k ∅) / ((b : ℝ) - 1) := by
    intro x
    rw [A.Dfold_sub P hb x k, abs_div, abs_of_pos hb1]
    refine div_le_div_of_nonneg_right ?_ hb1.le
    have h2 : 0 ≤ (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / b := by positivity
    have h3 := (A.condVar_le P hM x k ∅).1
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h3]
    refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
    rw [abs_of_nonneg h2]
  have h1 := integral_mono (μ := sampleLaw K b P) ((A.bm_Dfold hM k).sub bcV).abs.integrable
    (((bS1.abs.add bS2).add bcV).div_const ((b : ℝ) - 1)).integrable hpt
  rw [integral_div, integral_add (bS1.abs.add bS2).integrable bcV.integrable,
    integral_add bS1.abs.integrable bS2.integrable] at h1
  refine h1.trans ?_
  have h2 : (∫ x, |∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)| ∂sampleLaw K b P
      + ∫ x, (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / b ∂sampleLaw K b P + ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P)
      ≤ (16 * M ^ 4 + 1 + 4 * M ^ 2) * s / 2 := by
    nlinarith [sq_nonneg M, mul_le_mul_of_nonneg_left hs1 (sq_nonneg M)]
  rw [div_le_div_iff₀ hb1 hs0]
  have hc : (0 : ℝ) ≤ 16 * M ^ 4 + 1 + 4 * M ^ 2 := by positivity
  calc _ ≤ (16 * M ^ 4 + 1 + 4 * M ^ 2) * s / 2 * s := mul_le_mul_of_nonneg_right h2 hs0.le
    _ = (16 * M ^ 4 + 1 + 4 * M ^ 2) * (K * (b / 2)) := by
        rw [show (16 * M ^ 4 + 1 + 4 * M ^ 2) * s / 2 * s = (16 * M ^ 4 + 1 + 4 * M ^ 2) * s ^ 2 / 2 by ring, hs2]
        ring
    _ ≤ (16 * M ^ 4 + 1 + 4 * M ^ 2) * (K * ((b : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) hc
        linarith
    _ = _ := by ring

end CVArray
end CVNet
