import CVNet.DataMoments.OperatorMoments
/-! # The operator norm of the data matrix controls the readout norm -/

open MeasureTheory Finset
open scoped ENNReal

namespace CVNet
variable {d m H K b : ℕ}

theorem feat_sum_inner_le (x : Pt K b → Smp d) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ s, (inner ℝ (x s).1 u) ^ 2 ≤ feat_op x ^ 2 * ‖u‖ ^ 2 := by
  have h := stack_le (feat_dot d) x u
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow] at h2
  simpa only [feat_dot_apply, Real.norm_eq_abs, sq_abs, feat_op] using h2

theorem feat_stack_sq_le (x : Pt K b → Smp d) :
    stackNorm (fun z : Smp d => rdL d m H z.1) x ^ 2 ≤ feat_op x ^ 2 + (K : ℝ) * b := by
  have hn : 0 ≤ (K : ℝ) * b := by positivity
  have h0 : 0 ≤ feat_op x ^ 2 + (K : ℝ) * b := by positivity
  have hle : stackNorm (fun z : Smp d => rdL d m H z.1) x ≤ √(feat_op x ^ 2 + (K : ℝ) * b) := by
    refine feat_stackNorm_le _ _ fun ϑ hϑ => Real.sqrt_le_sqrt ?_
    have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
    calc ∑ s, ‖rdL d m H (x s).1 ϑ‖ ^ 2
        = ∑ s, (∑ i, (inner ℝ (x s).1 (feat_row ϑ i)) ^ 2 + ‖ϑ.snd‖ ^ 2) :=
          Finset.sum_congr rfl fun s _ => feat_norm_rdL_sq _ _
      _ = ∑ i, ∑ s, (inner ℝ (x s).1 (feat_row ϑ i)) ^ 2 + (K : ℝ) * b * ‖ϑ.snd‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
      _ ≤ ∑ i, feat_op x ^ 2 * ‖feat_row ϑ i‖ ^ 2 + (K : ℝ) * b * ‖ϑ.snd‖ ^ 2 := by
          gcongr with i
          exact feat_sum_inner_le x _
      _ = feat_op x ^ 2 * ∑ i, ‖feat_row ϑ i‖ ^ 2 + (K : ℝ) * b * ‖ϑ.snd‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (feat_op x ^ 2 + (K : ℝ) * b) * (∑ i, ‖feat_row ϑ i‖ ^ 2 + ‖ϑ.snd‖ ^ 2) := by
          have e1 : 0 ≤ ∑ i, ‖feat_row ϑ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have e2 : 0 ≤ ‖ϑ.snd‖ ^ 2 := sq_nonneg _
          have e3 : 0 ≤ feat_op x ^ 2 := sq_nonneg _
          nlinarith [mul_nonneg e3 e2, mul_nonneg hn e1]
      _ = (feat_op x ^ 2 + (K : ℝ) * b) * ‖ϑ‖ ^ 2 := by rw [feat_norm_sq]
      _ ≤ feat_op x ^ 2 + (K : ℝ) * b :=
          mul_le_of_le_one_right h0 (pow_le_one₀ (norm_nonneg _) hϑ)
  calc _ ≤ √(feat_op x ^ 2 + (K : ℝ) * b) ^ 2 := pow_le_pow_left₀ (stackNorm_nonneg _ _) hle 2
    _ = _ := Real.sq_sqrt h0

theorem feat_stack_pow_le {C₁ : ℝ} (hC₁ : 0 < C₁) (hn : 1 ≤ (K : ℝ) * b) (q : ℕ) (x : Pt K b → Smp d) :
    stackNorm (fun z : Smp d => rdL d m H z.1) x ^ q ≤ √((K : ℝ) * b) ^ q *
      (1 + 2 ^ q * ((4 * C₁ ^ 2) ^ q * ((((K : ℝ) * b) ^ q)⁻¹ * (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q) + 1)) := by
  set n : ℝ := (K : ℝ) * b with hndef
  set S := stackNorm (fun z : Smp d => rdL d m H z.1) x with hS
  have hS0 : 0 ≤ S := stackNorm_nonneg _ _
  have hn0 : 0 < n := by linarith
  have hr : 0 < √n := Real.sqrt_pos.2 hn0
  have hsq : S ^ 2 ≤ feat_op x ^ 2 + n := feat_stack_sq_le x
  have h1 : S ^ q = √n ^ q * (S / √n) ^ q := by
    rw [← mul_pow, mul_div_cancel₀ _ hr.ne']
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (feat_pow_le_one_add (by positivity) q).trans ?_
  have h2 : (S / √n) ^ 2 ≤ feat_op x ^ 2 / n + 1 := by
    rw [div_pow, Real.sq_sqrt hn0.le, div_add_one hn0.ne']
    gcongr
  have hY : 0 ≤ feat_op x ^ 2 / n := by positivity
  have h3 : (feat_op x ^ 2 / n + 1) ^ q ≤ 2 ^ q * ((feat_op x ^ 2 / n) ^ q + 1) := by
    have := feat_sum_add_one_pow_le (m := 1) (fun _ => feat_op x ^ 2 / n) (fun _ => hY) q
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one] at this
    norm_num at this
    exact this
  have h4 : (feat_op x ^ 2 / n) ^ q = (4 * C₁ ^ 2) ^ q * ((n ^ q)⁻¹ * (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q) := by
    rw [← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [← h4]
  have h5 := pow_le_pow_left₀ (sq_nonneg _) h2 q
  linarith

theorem feat_measurable_stack : Measurable fun x : Pt K b → Smp d => stackNorm (fun z : Smp d => rdL d m H z.1) x :=
  feat_measurable_stackNorm _ fun ϑ => by
    have h : (fun z : Smp d => ‖rdL d m H z.1 ϑ‖) =
        fun z : Smp d => √(∑ i, (inner ℝ z.1 (feat_row ϑ i)) ^ 2 + ‖ϑ.snd‖ ^ 2) := by
      funext z
      rw [← feat_norm_rdL_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [h]
    refine Real.continuous_sqrt.measurable.comp (Measurable.add_const ?_ _)
    exact Finset.measurable_sum _ fun i _ => (feat_meas_inner _).pow_const 2

theorem feat_subG_op (m H : ℕ) (C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (q : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (K b d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P], 1 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      SubG C₁ P →
        Integrable (fun x : Pt K b → Smp d => stackNorm (fun z : Smp d => rdL d m H z.1) x ^ q) (sampleLaw K b P) ∧
        ∫ x, stackNorm (fun z : Smp d => rdL d m H z.1) x ^ q ∂sampleLaw K b P ≤ C * √((K : ℝ) * b) ^ q := by
  refine ⟨1 + 2 ^ q * ((4 * C₁ ^ 2) ^ q * (2 ^ q * (1 + q.factorial) * (2 * C₀ + 1) ^ q) + 1), ?_, ?_⟩
  · have : 0 ≤ (2 : ℝ) ^ q * ((4 * C₁ ^ 2) ^ q * (2 ^ q * (1 + q.factorial) * (2 * C₀ + 1) ^ q) + 1) := by positivity
    linarith
  intro K b d P _ hK hb hd hP
  have hn : 1 ≤ (K : ℝ) * b := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hn0 : 0 < (K : ℝ) * b := by linarith
  obtain ⟨hi, hle⟩ := feat_op_moment (K := K) (b := b) hC₀ q hP hn hd
  have hpt := fun x : Pt K b → Smp d => feat_stack_pow_le (m := m) (H := H) hC₁ hn q x
  have hI1 : Integrable (fun x : Pt K b → Smp d => (4 * C₁ ^ 2) ^ q * ((((K : ℝ) * b) ^ q)⁻¹ *
      (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q)) (sampleLaw K b P) := (hi.const_mul _).const_mul _
  have hI2 : Integrable (fun x : Pt K b → Smp d => 2 ^ q * ((4 * C₁ ^ 2) ^ q * ((((K : ℝ) * b) ^ q)⁻¹ *
      (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q) + 1)) (sampleLaw K b P) := (hI1.add (integrable_const _)).const_mul _
  have hI3 : Integrable (fun x : Pt K b → Smp d => √((K : ℝ) * b) ^ q * (1 + 2 ^ q * ((4 * C₁ ^ 2) ^ q *
      ((((K : ℝ) * b) ^ q)⁻¹ * (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q) + 1))) (sampleLaw K b P) :=
    ((integrable_const _).add hI2).const_mul _
  have hint : Integrable (fun x : Pt K b → Smp d => stackNorm (fun z : Smp d => rdL d m H z.1) x ^ q)
      (sampleLaw K b P) := by
    refine hI3.mono' (feat_measurable_stack.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]
    exact hpt x
  refine ⟨hint, (integral_mono hint hI3 hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) hI2, integral_const_mul,
    integral_add hI1 (integrable_const _), integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul, mul_comm (√((K : ℝ) * b) ^ q)]
  have hkey : (((K : ℝ) * b) ^ q)⁻¹ * ∫ x : Pt K b → Smp d, (feat_op x ^ 2 / (4 * C₁ ^ 2)) ^ q ∂sampleLaw K b P ≤
      2 ^ q * (1 + q.factorial) * (2 * C₀ + 1) ^ q := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine hle.trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  gcongr

end CVNet
