import CVNet.DataMoments.Readout
/-! # Moments of the readout in a fixed direction -/

open MeasureTheory Finset
open scoped ENNReal

namespace CVNet
variable {d m H : ℕ}

theorem feat_unit_bound {C₁ : ℝ} (hC₁ : 0 < C₁) (q : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ϑ : Par d m H)
    (hϑ : ‖ϑ‖ ≤ 1) :
    ‖rdL d m H x ϑ‖ ^ q ≤ 1 + ((m : ℝ) + 1) ^ q *
      (∑ i, (C₁ ^ 2) ^ q * (q.factorial * Real.exp ((inner ℝ x (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) + 1) := by
  refine (feat_pow_le_one_add (norm_nonneg _) q).trans ?_
  have hs : ‖ϑ.snd‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((feat_snd_le ϑ).trans hϑ)
  have h1 : (‖rdL d m H x ϑ‖ ^ 2) ^ q ≤ (∑ i, (inner ℝ x (feat_row ϑ i)) ^ 2 + 1) ^ q := by
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ q
    rw [feat_norm_rdL_sq]
    linarith
  have h2 := feat_sum_add_one_pow_le (fun i : Fin m => (inner ℝ x (feat_row ϑ i)) ^ 2) (fun i => sq_nonneg _) q
  have h3 : ∑ i, ((inner ℝ x (feat_row ϑ i)) ^ 2) ^ q ≤
      ∑ i, (C₁ ^ 2) ^ q * (q.factorial * Real.exp ((inner ℝ x (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) :=
    Finset.sum_le_sum fun i _ => feat_sq_pow_le hC₁ _ q
  have h4 : ((m : ℝ) + 1) ^ q * (∑ i, ((inner ℝ x (feat_row ϑ i)) ^ 2) ^ q + 1) ≤ ((m : ℝ) + 1) ^ q *
      (∑ i, (C₁ ^ 2) ^ q * (q.factorial * Real.exp ((inner ℝ x (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem feat_measurable_norm_rdL (ϑ : Par d m H) : Measurable fun z : Smp d => ‖rdL d m H z.1 ϑ‖ := by
  have h : (fun z : Smp d => ‖rdL d m H z.1 ϑ‖) =
      fun z : Smp d => √(∑ i, (inner ℝ z.1 (feat_row ϑ i)) ^ 2 + ‖ϑ.snd‖ ^ 2) := by
    funext z
    rw [← feat_norm_rdL_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h]
  refine Real.continuous_sqrt.measurable.comp (Measurable.add_const ?_ _)
  exact Finset.measurable_sum _ fun i _ => (feat_meas_inner _).pow_const 2

theorem feat_unit_moment {C₁ : ℝ} (hC₁ : 0 < C₁) (q : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P]
    (hP : SubG C₁ P) (ϑ : Par d m H) (hϑ : ‖ϑ‖ ≤ 1) :
    Integrable (fun z : Smp d => ‖rdL d m H z.1 ϑ‖ ^ q) P ∧ ∫ z, ‖rdL d m H z.1 ϑ‖ ^ q ∂P ≤
      1 + ((m : ℝ) + 1) ^ q * (m * ((C₁ ^ 2) ^ q * (q.factorial * 2)) + 1) := by
  have he := fun i => feat_exp_int hP (feat_row ϑ i) ((feat_row_le ϑ i).trans hϑ)
  have hI1 : Integrable (fun z : Smp d => ∑ i, (C₁ ^ 2) ^ q *
      (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2))) P :=
    integrable_finsetSum _ fun i _ => ((he i).1.const_mul _).const_mul _
  have hI2 : Integrable (fun z : Smp d => ∑ i, (C₁ ^ 2) ^ q *
      (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) + 1) P :=
    hI1.add (integrable_const (1 : ℝ))
  have hI3 : Integrable (fun z : Smp d => ((m : ℝ) + 1) ^ q * (∑ i, (C₁ ^ 2) ^ q *
      (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) + 1)) P :=
    hI2.const_mul (((m : ℝ) + 1) ^ q)
  have hI4 : Integrable (fun z : Smp d => 1 + ((m : ℝ) + 1) ^ q * (∑ i, (C₁ ^ 2) ^ q *
      (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) + 1)) P :=
    (integrable_const (1 : ℝ)).add hI3
  have hb : ∀ z : Smp d, ‖rdL d m H z.1 ϑ‖ ^ q ≤ 1 + ((m : ℝ) + 1) ^ q *
      (∑ i, (C₁ ^ 2) ^ q * (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) + 1) :=
    fun z => feat_unit_bound hC₁ q z.1 ϑ hϑ
  have hInt : Integrable (fun z : Smp d => ‖rdL d m H z.1 ϑ‖ ^ q) P := by
    refine hI4.mono' ((feat_measurable_norm_rdL ϑ).pow_const q).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb z
  refine ⟨hInt, (integral_mono hInt hI4 hb).trans ?_⟩
  have e1 : ∫ z : Smp d, (∑ i, (C₁ ^ 2) ^ q *
      (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2))) ∂P ≤
        m * ((C₁ ^ 2) ^ q * (q.factorial * 2)) := by
    rw [integral_finsetSum _ fun i _ => ((he i).1.const_mul _).const_mul _]
    calc _ ≤ ∑ _i : Fin m, (C₁ ^ 2) ^ q * (q.factorial * 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_const_mul, integral_const_mul]
          have := (he i).2
          gcongr
      _ = _ := by simp
  have e2 : ∫ z : Smp d, (1 + ((m : ℝ) + 1) ^ q *
      (∑ i, (C₁ ^ 2) ^ q * (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2)) + 1)) ∂P =
      1 + ((m : ℝ) + 1) ^ q * (∫ z : Smp d, (∑ i, (C₁ ^ 2) ^ q *
        (q.factorial * Real.exp ((inner ℝ z.1 (feat_row ϑ i)) ^ 2 / C₁ ^ 2))) ∂P + 1) := by
    rw [integral_add (integrable_const _) hI3, integral_const_mul, integral_add hI1 (integrable_const _)]
    simp
  refine le_of_eq_of_le e2 ?_
  gcongr

theorem feat_subG_dir (m H : ℕ) (C₁ : ℝ) (hC₁ : 0 < C₁) (q : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ ϑ : Par d m H,
      Integrable (fun z : Smp d => ‖rdL d m H z.1 ϑ‖ ^ q) P ∧ ∫ z, ‖rdL d m H z.1 ϑ‖ ^ q ∂P ≤ C * ‖ϑ‖ ^ q := by
  refine ⟨1 + ((m : ℝ) + 1) ^ q * (m * ((C₁ ^ 2) ^ q * (q.factorial * 2)) + 1), ?_, ?_⟩
  · have : 0 ≤ ((m : ℝ) + 1) ^ q * (m * ((C₁ ^ 2) ^ q * (q.factorial * 2)) + 1) := by positivity
    linarith
  intro d P _ hP ϑ
  by_cases h0 : ϑ = 0
  · subst h0
    simp only [map_zero, norm_zero]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    have h1 : (0 : ℝ) ≤ 0 ^ q := by positivity
    have : 0 ≤ ((m : ℝ) + 1) ^ q * (m * ((C₁ ^ 2) ^ q * (q.factorial * 2)) + 1) := by positivity
    nlinarith
  have hn : 0 < ‖ϑ‖ := norm_pos_iff.2 h0
  have hu : ‖(‖ϑ‖⁻¹ • ϑ)‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨hi, hm⟩ := feat_unit_moment hC₁ q P hP (‖ϑ‖⁻¹ • ϑ) hu
  have hsc : ∀ z : Smp d, ‖rdL d m H z.1 ϑ‖ ^ q = ‖ϑ‖ ^ q * ‖rdL d m H z.1 (‖ϑ‖⁻¹ • ϑ)‖ ^ q := by
    intro z
    rw [← mul_pow, map_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  simp only [hsc]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end CVNet
