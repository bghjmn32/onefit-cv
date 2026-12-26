import Ladder.NetReading
/-! # The width of the interval that uses the disagreement of the final models

* `gapVar_le_worst`, `gapVar_le_gap`, `le_gapVar`: `d ≤ gapVar c a d K ≤ min ((1+c) d, d + (K-1)/2 · a)`;
* `lintegral_sqrt_le`: the mean of a square root is at most the square root of the mean;
* `mean_gapVar_le`: `E gapVar ≤ D + min (c D) ((K-1)/2 · E a)`;
* `mean_width_le`: the mean width is at most `√(1 + min c ((K-1)/2 · E a / D))` times the textbook width `2z√(D/n)`, for every sample
  size and every number of fresh points. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Ladder

lemma gapVar_le_worst (c a d : ℝ) (K : ℕ) : gapVar c a d K ≤ (1 + c) * d := by
  unfold gapVar; linarith [min_le_left (c * d) (((K : ℝ) - 1) / 2 * a)]

lemma gapVar_le_gap (c a d : ℝ) (K : ℕ) : gapVar c a d K ≤ d + ((K : ℝ) - 1) / 2 * a := by
  unfold gapVar; linarith [min_le_right (c * d) (((K : ℝ) - 1) / 2 * a)]

lemma le_gapVar {c a d : ℝ} {K : ℕ} (hK : 2 ≤ K) (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 ≤ d) : d ≤ gapVar c a d K := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h : 0 ≤ min (c * d) (((K : ℝ) - 1) / 2 * a) := le_min (mul_nonneg hc hd) (mul_nonneg (by linarith) ha)
  unfold gapVar; linarith

/-- The mean of a square root is at most the square root of the mean. -/
lemma lintegral_sqrt_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {Y : X → ℝ} (hY : Integrable Y μ)
    (h0 : ∀ x, 0 ≤ Y x) {v : ℝ} (hv : ∫ x, Y x ∂μ ≤ v) : ∫⁻ x, ENNReal.ofReal (√(Y x)) ∂μ ≤ ENNReal.ofReal (√v) := by
  have hm : AEStronglyMeasurable (fun x => √(Y x)) μ := Real.continuous_sqrt.comp_aestronglyMeasurable hY.aestronglyMeasurable
  have hL : MemLp (fun x => √(Y x)) 2 μ := (memLp_two_iff_integrable_sq hm).2 (by
    refine hY.congr (Filter.Eventually.of_forall fun x => ?_)
    exact (Real.sq_sqrt (h0 x)).symm)
  have h1 := sq_integral_le hL
  have h2 : ∫ x, √(Y x) ^ 2 ∂μ = ∫ x, Y x ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun x => Real.sq_sqrt (h0 x))
  rw [h2] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal (hL.integrable one_le_two) (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (h1.trans hv))

section mean
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : ℕ} {c : ℝ} {a d : X → ℝ}

lemma integrable_gapVar (ha : Integrable a μ) (hd : Integrable d μ) : Integrable (fun x => gapVar c (a x) (d x) K) μ :=
  hd.add ((hd.const_mul c).inf (ha.const_mul _))

lemma mean_gapVar_le (ha : Integrable a μ) (hd : Integrable d μ) :
    ∫ x, gapVar c (a x) (d x) K ∂μ ≤ ∫ x, d x ∂μ + min (c * ∫ x, d x ∂μ) (((K : ℝ) - 1) / 2 * ∫ x, a x ∂μ) := by
  have i1 : Integrable (fun x => min (c * d x) (((K : ℝ) - 1) / 2 * a x)) μ := (hd.const_mul c).inf (ha.const_mul _)
  have e : ∫ x, gapVar c (a x) (d x) K ∂μ = ∫ x, d x ∂μ + ∫ x, min (c * d x) (((K : ℝ) - 1) / 2 * a x) ∂μ := integral_add hd i1
  rw [e]
  refine add_le_add le_rfl (le_min ?_ ?_)
  · rw [← integral_const_mul]; exact integral_mono i1 (hd.const_mul c) fun x => min_le_left _ _
  · rw [← integral_const_mul]; exact integral_mono i1 (ha.const_mul _) fun x => min_le_right _ _

/-- **Mean width.** `E 2z√(V/n) ≤ √(1 + min c ((K-1)/2 · E a / D)) · 2z√(D/n)` where `D = E d > 0`. -/
theorem mean_width_le (hK : 2 ≤ K) (hc : 0 ≤ c) (ha : Integrable a μ) (ha0 : ∀ x, 0 ≤ a x) (hd : Integrable d μ) (hd0 : ∀ x, 0 ≤ d x)
    {D : ℝ} (hD : ∫ x, d x ∂μ = D) (hD0 : 0 < D) {n z : ℝ} (hn : 0 < n) (hz : 0 ≤ z) :
    ∫⁻ x, ENNReal.ofReal (2 * (z * √(gapVar c (a x) (d x) K / n))) ∂μ
      ≤ ENNReal.ofReal (√(1 + min c (((K : ℝ) - 1) / 2 * (∫ x, a x ∂μ) / D)) * (2 * z * √(D / n))) := by
  have h1 := mean_gapVar_le (K := K) (c := c) ha hd
  rw [hD] at h1
  have e1 : D + min (c * D) (((K : ℝ) - 1) / 2 * ∫ x, a x ∂μ) = (1 + min c (((K : ℝ) - 1) / 2 * (∫ x, a x ∂μ) / D)) * D := by
    rw [add_mul, one_mul, min_mul_of_nonneg _ _ hD0.le, div_mul_cancel₀ _ hD0.ne']
  rw [e1] at h1
  have h2 : ∫ x, gapVar c (a x) (d x) K / n ∂μ ≤ (1 + min c (((K : ℝ) - 1) / 2 * (∫ x, a x ∂μ) / D)) * (D / n) := by
    rw [integral_div, div_le_iff₀ hn]
    refine h1.trans (le_of_eq ?_); field_simp
  have h3 := lintegral_sqrt_le ((integrable_gapVar (K := K) (c := c) ha hd).div_const n)
    (fun x => div_nonneg ((hd0 x).trans (le_gapVar hK hc (ha0 x) (hd0 x))) hn.le) h2
  have e2 : ∀ x, ENNReal.ofReal (2 * (z * √(gapVar c (a x) (d x) K / n)))
      = ENNReal.ofReal (2 * z) * ENNReal.ofReal (√(gapVar c (a x) (d x) K / n)) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  simp only [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul' _ (by positivity)]
  congr 1; ring
end mean
end Ladder
