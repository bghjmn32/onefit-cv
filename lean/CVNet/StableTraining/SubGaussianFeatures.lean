import CVNet.DataMoments.OperatorMoments
import CVNet.StableTraining.ReadingTails
/-! # Sub-Gaussian features: directional tails and the operator norm of the data matrix

For features that are sub-Gaussian in every direction, in dimension at most proportional to the
sample size, the readings `⟨x, a⟩` have sub-Gaussian tails, and the data matrix has operator norm of
order `√n` outside an event of probability `O(n⁻⁸)`. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CVNet
variable {d K b : ℕ}

/-- Directional tails of sub-Gaussian features. -/
theorem SubG.subGaussianReading {C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (Smp d)} [IsProbabilityMeasure P] (hP : SubG C₁ P) :
    SubGaussianReading (feat_dot d) P (max 2 (C₁ ^ 2)) := by
  intro a u hu
  set Cx := max 2 (C₁ ^ 2) with hCx
  have hC2 : 2 ≤ Cx := le_max_left _ _
  have hCx0 : 0 < Cx := by linarith
  have hmono : 2 * Real.exp (-(u ^ 2 / C₁ ^ 2)) ≤ Cx * Real.exp (-(u ^ 2 / Cx)) := by
    refine mul_le_mul hC2 (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le hCx0.le
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (le_max_right _ _)
  rcases eq_or_ne a 0 with ha | ha
  · have h0 : {z : Smp d | u * ‖a‖ < ‖feat_dot d z a‖} = ∅ := by
      ext z; simp [ha]
    rw [h0, measureReal_empty]
    positivity
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  set v := ‖a‖⁻¹ • a with hv
  have hv1 : ‖v‖ ≤ 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
  obtain ⟨hi, hle⟩ := feat_exp_int hP v hv1
  have hsub : {z : Smp d | u * ‖a‖ < ‖feat_dot d z a‖}
      ⊆ {z | Real.exp (u ^ 2 / C₁ ^ 2) ≤ Real.exp ((inner ℝ z.1 v) ^ 2 / C₁ ^ 2)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, feat_dot_apply, Real.norm_eq_abs] at hz ⊢
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have h1 : |(inner ℝ z.1 v : ℝ)| = ‖a‖⁻¹ * |(inner ℝ z.1 a : ℝ)| := by
      rw [hv, inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 hna)]
    have h2 : u ≤ |(inner ℝ z.1 v : ℝ)| := by
      rw [h1, le_inv_mul_iff₀ hna]; linarith
    rw [← sq_abs (inner ℝ z.1 v)]
    exact pow_le_pow_left₀ hu h2 2
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun z : Smp d => Real.exp ((inner ℝ z.1 v) ^ 2 / C₁ ^ 2)) (ae_of_all _ fun z => (Real.exp_pos _).le) hi
    (Real.exp (u ^ 2 / C₁ ^ 2))
  refine le_trans ?_ hmono
  refine (measureReal_mono hsub).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hmk.trans hle

/-- Bound on the operator norm of the data matrix that holds outside an event of probability `8! / n⁸`. -/
noncomputable def stackConst (C₀ C₁ : ℝ) : ℝ := 2 * C₁ * √(2 * C₀ + 2)

/-- **The data matrix of sub-Gaussian features in dimension `d ≤ C₀ n` has operator norm at most
`2 C₁ √(2 C₀ + 2) √n`** outside an event of probability at most `8! / n⁸`. -/
theorem SubG.prob_stack_gt_le {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) {P : Measure (Smp d)} [IsProbabilityMeasure P] (hP : SubG C₁ P)
    (hn : 0 < (K : ℝ) * b) (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) :
    (sampleLaw K b P).real {x | ¬ ∀ v : EuclideanSpace ℝ (Fin d),
        ∑ p, ‖feat_dot d (x p) v‖ ^ 2 ≤ stackConst C₀ C₁ ^ 2 * ((K : ℝ) * b) * ‖v‖ ^ 2}
      ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  set n : ℝ := (K : ℝ) * b with hnd
  obtain ⟨hi, hle⟩ := feat_op_exp (K := K) (b := b) hP
  have hr : stackConst C₀ C₁ ^ 2 = 4 * C₁ ^ 2 * (2 * C₀ + 2) := by
    unfold stackConst
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hsub : {x : Pt K b → Smp d | ¬ ∀ v : EuclideanSpace ℝ (Fin d),
        ∑ p, ‖feat_dot d (x p) v‖ ^ 2 ≤ stackConst C₀ C₁ ^ 2 * n * ‖v‖ ^ 2}
      ⊆ {x | Real.exp ((2 * C₀ + 2) * n) ≤ Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨v, hv⟩ := hx
    refine Real.exp_le_exp.2 ?_
    have h1 : ∑ p, ‖feat_dot d (x p) v‖ ^ 2 ≤ feat_op x ^ 2 * ‖v‖ ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (stack_le (feat_dot d) x v) 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow] at h
    have h2 : stackConst C₀ C₁ ^ 2 * n * ‖v‖ ^ 2 < feat_op x ^ 2 * ‖v‖ ^ 2 := hv.trans_le h1
    have h3 : stackConst C₀ C₁ ^ 2 * n < feat_op x ^ 2 := lt_of_mul_lt_mul_right h2 (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    rw [hr] at h3
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw K b P)
    (f := fun x : Pt K b → Smp d => Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))) (ae_of_all _ fun x => (Real.exp_pos _).le) hi
    (Real.exp ((2 * C₀ + 2) * n))
  refine (measureReal_mono hsub).trans ?_
  have h4 : Real.exp ((2 * C₀ + 2) * n) * (sampleLaw K b P).real
      {x | Real.exp ((2 * C₀ + 2) * n) ≤ Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))} ≤ Real.exp ((2 * C₀ + 1) * n) :=
    hmk.trans (hle.trans (feat_const_le hd))
  have h5 : Real.exp ((2 * C₀ + 2) * n) = Real.exp ((2 * C₀ + 1) * n) * Real.exp n := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h5, mul_assoc] at h4
  have h6 : Real.exp n * (sampleLaw K b P).real
      {x | Real.exp ((2 * C₀ + 1) * n) * Real.exp n ≤ Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))} ≤ 1 := by
    have h7 := Real.exp_pos ((2 * C₀ + 1) * n)
    refine le_of_mul_le_mul_left ?_ h7
    rw [mul_one]; exact h4
  rw [h5]
  have h8 := Real.pow_div_factorial_le_exp n hn.le 8
  rw [le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h8
  set q := (sampleLaw K b P).real
    {x : Pt K b → Smp d | Real.exp ((2 * C₀ + 1) * n) * Real.exp n ≤ Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))} with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  calc q * n ^ 8 ≤ q * (Real.exp n * (Nat.factorial 8 : ℝ)) := mul_le_mul_of_nonneg_left h8 hq0
    _ = (Real.exp n * q) * (Nat.factorial 8 : ℝ) := by ring
    _ ≤ 1 * (Nat.factorial 8 : ℝ) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := one_mul _

end CVNet
