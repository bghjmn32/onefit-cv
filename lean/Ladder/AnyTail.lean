import Ladder.AnyNoLabels
/-! # A finite-sample guarantee for every learner

The disagreement bound with Chebyshev's inequality: for every `n` and every learner with square-integrable losses, the probability that
cross-validation misses the average risk of the `K` trained models by `t` or more is at most `(D + (K-1)/2 · disagreement)/(n t²)`.

* `KFold.tail_le`: the general form;
* `tail_zero_one`: misclassification loss, the disagreement being the probability that two fold models predict differently. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder

/-- **Finite samples, every learner.** -/
theorem KFold.tail_le {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : KFold Z Ω K b) (P : Measure Z) (ν : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hA : A.SqInt P ν) (hK : 2 ≤ K) (hb : 1 ≤ b) {t : ℝ} (ht : 0 < t) :
    ((dataLaw K b P).prod ν).real {q | t ≤ |A.Rhat q.1 q.2 - A.Rbar P q.1 q.2|}
      ≤ (A.D P ν + ((K : ℝ) - 1) / 2 * A.meanGap P ν) / ((K : ℝ) * b * t ^ 2) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hn : 0 < (K : ℝ) * b := mul_pos hK0 hb0
  have h2 : MemLp (fun q : (Pt K b → Z) × Ω => A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) 2 ((dataLaw K b P).prod ν) := by
    have e : (fun q : (Pt K b → Z) × Ω => A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) = fun q => ((K : ℝ) * b)⁻¹ * ∑ p, A.J P q.1 q.2 p := by
      funext q; rw [A.Rhat_sub_Rbar hb, div_eq_inv_mul]
    rw [e]
    exact (memLp_finsetSum _ fun p _ => A.memLp_J hA p).const_mul _
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := (dataLaw K b P).prod ν)
    (f := fun q : (Pt K b → Z) × Ω => (A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) ^ 2) (ae_of_all _ fun q => sq_nonneg _) h2.integrable_sq (t ^ 2)
  have e2 : {q : (Pt K b → Z) × Ω | t ^ 2 ≤ (A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) ^ 2} = {q | t ≤ |A.Rhat q.1 q.2 - A.Rbar P q.1 q.2|} := by
    ext q
    show t ^ 2 ≤ (A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) ^ 2 ↔ t ≤ |A.Rhat q.1 q.2 - A.Rbar P q.1 q.2|
    rw [← sq_abs (A.Rhat q.1 q.2 - A.Rbar P q.1 q.2)]
    exact pow_le_pow_iff_left₀ ht.le (abs_nonneg _) two_ne_zero
  rw [e2] at h3
  have h4 : A.s2 P ν = ((K : ℝ) * b) * ∫ q, (A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) ^ 2 ∂(dataLaw K b P).prod ν := rfl
  have h5 := A.s2_le hA hK hb
  rw [le_div_iff₀ (by positivity)]
  calc _ = ((K : ℝ) * b) * (t ^ 2 * ((dataLaw K b P).prod ν).real {q | t ≤ |A.Rhat q.1 q.2 - A.Rbar P q.1 q.2|}) := by ring
    _ ≤ ((K : ℝ) * b) * ∫ q, (A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) ^ 2 ∂(dataLaw K b P).prod ν := mul_le_mul_of_nonneg_left h3 hn.le
    _ ≤ _ := h4 ▸ h5

/-- **Finite samples, misclassification loss, every classifier**: only the within-fold variance and the probability that two fold models
predict differently enter. -/
theorem tail_zero_one {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {K b : ℕ}
    [Countable 𝒴] [MeasurableSingletonClass 𝒴] [DecidableEq 𝒴]
    (pred : Fin K → (Pt K b → 𝒳 × 𝒴) → Ω → 𝒳 → 𝒴)
    (meas : ∀ k, Measurable fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) => pred k q.1 q.2.1 q.2.2)
    (blind : ∀ (k : Fin K) (x x' : Pt K b → 𝒳 × 𝒴) (ω : Ω), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) → pred k x ω = pred k x' ω)
    (P : Measure (𝒳 × 𝒴)) (ν : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hK : 2 ≤ K) (hb : 1 ≤ b) {t : ℝ} (ht : 0 < t) :
    ((dataLaw K b P).prod ν).real {q | t ≤ |(zeroOne pred meas blind).toKFold.Rhat q.1 q.2 - (zeroOne pred meas blind).toKFold.Rbar P q.1 q.2|}
      ≤ ((zeroOne pred meas blind).toKFold.D P ν + ((K : ℝ) - 1) / 2 * pairMean (disagree pred P ν)) / ((K : ℝ) * b * t ^ 2) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ((zeroOne pred meas blind).toKFold.tail_le P ν (zeroOne_sqInt pred meas blind P ν) hK hb ht).trans ?_
  refine div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by linarith))) (by positivity)
  rw [KFold.meanGap_eq]
  exact pairMean_mono hK fun k l _ => zeroOne_gap_le pred meas blind P ν k l
end Ladder
