import CVNet.DataMoments.EpsilonNet
/-! # Moments of the operator norm of the data matrix -/

open MeasureTheory Finset
open scoped ENNReal

namespace CVNet
variable {d K b : ℕ}

theorem feat_exp_sum {C₁ : ℝ} {P : Measure (Smp d)} [IsProbabilityMeasure P] (hP : SubG C₁ P)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ 1) :
    Integrable (fun x : Pt K b → Smp d => Real.exp ((∑ s, (inner ℝ (x s).1 u) ^ 2) / C₁ ^ 2)) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Smp d, Real.exp ((∑ s, (inner ℝ (x s).1 u) ^ 2) / C₁ ^ 2) ∂sampleLaw K b P ≤ 2 ^ (K * b) := by
  obtain ⟨hi, hle⟩ := feat_exp_int hP u hu
  have he : (fun x : Pt K b → Smp d => Real.exp ((∑ s, (inner ℝ (x s).1 u) ^ 2) / C₁ ^ 2)) =
      fun x => ∏ s, Real.exp ((inner ℝ (x s).1 u) ^ 2 / C₁ ^ 2) := by
    funext x
    rw [Finset.sum_div, Real.exp_sum]
  rw [he]
  refine ⟨?_, ?_⟩
  · exact Integrable.fintype_prod (f := fun (_ : Pt K b) (z : Smp d) => Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2))
      (μ := fun _ => P) fun _ => hi
  · have h := integral_fintype_prod_eq_pow (ι := Pt K b) (μ := P)
      (fun z : Smp d => Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2))
    have hc : Fintype.card (Pt K b) = K * b := by simp [Pt]
    rw [hc] at h
    unfold sampleLaw
    rw [h]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hle _

theorem feat_op_exp {C₁ : ℝ} {P : Measure (Smp d)} [IsProbabilityMeasure P] (hP : SubG C₁ P) :
    Integrable (fun x : Pt K b → Smp d => Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Smp d, Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) ∂sampleLaw K b P ≤ 5 ^ d * 2 ^ (K * b) := by
  obtain ⟨N, hNc, hN2, hN⟩ := feat_exists_net d
  have hu : ∀ c ∈ N, ‖(2 : ℝ)⁻¹ • c‖ ≤ 1 := by
    intro c hc
    have := hN2 c hc
    rw [norm_smul, norm_inv, Real.norm_two]
    linarith
  have hpt : ∀ x : Pt K b → Smp d, Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) ≤
      ∑ c ∈ N, Real.exp ((∑ s, (inner ℝ (x s).1 ((2 : ℝ)⁻¹ • c)) ^ 2) / C₁ ^ 2) := by
    intro x
    obtain ⟨c, hc, hle⟩ := feat_op_le_net N hN x
    have h1 : feat_op x ^ 2 ≤ 4 * ∑ s, (inner ℝ (x s).1 ((2 : ℝ)⁻¹ • c)) ^ 2 := by
      have h2 : feat_op x ^ 2 ≤ ∑ s, ‖feat_dot d (x s) c‖ ^ 2 := by
        have := pow_le_pow_left₀ (feat_op_nonneg x) hle 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
      refine h2.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [feat_dot_apply, inner_smul_right, Real.norm_eq_abs, sq_abs]
      ring
    have h3 : feat_op x ^ 2 / (4 * C₁ ^ 2) ≤ (∑ s, (inner ℝ (x s).1 ((2 : ℝ)⁻¹ • c)) ^ 2) / C₁ ^ 2 := by
      calc feat_op x ^ 2 / (4 * C₁ ^ 2) ≤ (4 * ∑ s, (inner ℝ (x s).1 ((2 : ℝ)⁻¹ • c)) ^ 2) / (4 * C₁ ^ 2) := by
            gcongr
        _ = _ := by rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
    refine (Real.exp_le_exp.2 h3).trans ?_
    exact Finset.single_le_sum
      (f := fun c => Real.exp ((∑ s, (inner ℝ (x s).1 ((2 : ℝ)⁻¹ • c)) ^ 2) / C₁ ^ 2))
      (fun _ _ => (Real.exp_pos _).le) hc
  have hI := fun c (hc : c ∈ N) => feat_exp_sum (K := K) (b := b) hP ((2 : ℝ)⁻¹ • c) (hu c hc)
  have hS : Integrable (fun x : Pt K b → Smp d =>
      ∑ c ∈ N, Real.exp ((∑ s, (inner ℝ (x s).1 ((2 : ℝ)⁻¹ • c)) ^ 2) / C₁ ^ 2)) (sampleLaw K b P) :=
    integrable_finsetSum _ fun c hc => (hI c hc).1
  have hm : Measurable fun x : Pt K b → Smp d => Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) :=
    Real.measurable_exp.comp ((feat_op_measurable.pow_const 2).div_const _)
  have hint : Integrable (fun x : Pt K b → Smp d => Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))) (sampleLaw K b P) := by
    refine hS.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt x
  refine ⟨hint, (integral_mono hint hS hpt).trans ?_⟩
  rw [integral_finsetSum _ fun c hc => (hI c hc).1]
  calc _ ≤ ∑ _c ∈ N, (2 : ℝ) ^ (K * b) := Finset.sum_le_sum fun c hc => (hI c hc).2
    _ = (N.card : ℝ) * 2 ^ (K * b) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 ^ d * 2 ^ (K * b) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hNc

theorem feat_const_le {C₀ : ℝ} (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) :
    (5 : ℝ) ^ d * 2 ^ (K * b) ≤ Real.exp ((2 * C₀ + 1) * ((K : ℝ) * b)) := by
  have h1 := Real.exp_one_gt_d9
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  calc (5 : ℝ) ^ d * 2 ^ (K * b) ≤ Real.exp 2 ^ d * Real.exp 1 ^ (K * b) := by gcongr
    _ = Real.exp (2 * d + (K : ℝ) * b) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem feat_pow_le_shift {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (q : ℕ) :
    y ^ q ≤ 2 ^ q * (a ^ q + q.factorial * Real.exp (y - a)) := by
  have hE : 0 ≤ (q.factorial : ℝ) * Real.exp (y - a) := by positivity
  have hA : 0 ≤ a ^ q := by positivity
  rcases le_total y (2 * a) with h | h
  · calc y ^ q ≤ (2 * a) ^ q := pow_le_pow_left₀ hy h q
      _ = 2 ^ q * a ^ q := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h1 : 0 ≤ y - a := by linarith
    have h2 : y ≤ 2 * (y - a) := by linarith
    calc y ^ q ≤ (2 * (y - a)) ^ q := pow_le_pow_left₀ hy h2 q
      _ = 2 ^ q * (y - a) ^ q := mul_pow _ _ _
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := feat_pow_le_exp h1 q
        linarith

theorem feat_op_moment {C₀ C₁ : ℝ} (_hC₀ : 0 < C₀) (q : ℕ) {P : Measure (Smp d)} [IsProbabilityMeasure P]
    (hP : SubG C₁ P) (hn : 1 ≤ (K : ℝ) * b) (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) :
    Integrable (fun x : Pt K b → Smp d => (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Smp d, (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q ∂sampleLaw K b P ≤
        2 ^ q * (1 + q.factorial) * ((2 * C₀ + 1) * ((K : ℝ) * b)) ^ q := by
  set a : ℝ := (2 * C₀ + 1) * ((K : ℝ) * b) with ha
  have ha1 : 1 ≤ a := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨hi, hle⟩ := feat_op_exp (K := K) (b := b) hP
  have hpt : ∀ x : Pt K b → Smp d, (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q ≤
      2 ^ q * (a ^ q + q.factorial * (Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) * Real.exp (-a))) := by
    intro x
    have := feat_pow_le_shift (y := feat_op x ^ 2 / (4 * C₁ ^ 2)) (by positivity) ha0 q
    rwa [sub_eq_add_neg, Real.exp_add] at this
  have hI1 : Integrable (fun x : Pt K b → Smp d =>
      (q.factorial : ℝ) * (Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) * Real.exp (-a))) (sampleLaw K b P) :=
    (hi.mul_const _).const_mul _
  have hI2 : Integrable (fun x : Pt K b → Smp d => 2 ^ q * (a ^ q +
      (q.factorial : ℝ) * (Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) * Real.exp (-a)))) (sampleLaw K b P) :=
    ((integrable_const _).add hI1).const_mul _
  have hm : Measurable fun x : Pt K b → Smp d => (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q :=
    ((feat_op_measurable.pow_const 2).div_const _).pow_const q
  have hint : Integrable (fun x : Pt K b → Smp d => (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q) (sampleLaw K b P) := by
    refine hI2.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  refine ⟨hint, (integral_mono hint hI2 hpt).trans ?_⟩
  have he : (∫ x : Pt K b → Smp d, Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) ∂sampleLaw K b P) * Real.exp (-a) ≤ 1 := by
    calc _ ≤ Real.exp a * Real.exp (-a) :=
          mul_le_mul_of_nonneg_right (hle.trans (feat_const_le hd)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have haq : 1 ≤ a ^ q := one_le_pow₀ ha1
  rw [integral_const_mul, integral_add (integrable_const _) hI1, integral_const_mul, integral_mul_const,
    integral_const, probReal_univ, one_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hf : (0 : ℝ) ≤ q.factorial := by positivity
  calc a ^ q + (q.factorial : ℝ) * ((∫ x : Pt K b → Smp d, Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2)) ∂sampleLaw K b P)
        * Real.exp (-a)) ≤ a ^ q + q.factorial * 1 := by gcongr
    _ ≤ (1 + q.factorial) * a ^ q := by nlinarith

end CVNet
