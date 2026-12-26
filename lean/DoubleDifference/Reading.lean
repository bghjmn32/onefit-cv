import DoubleDifference.Unseen
/-! # The double difference

Two families of square integrable functions, `J` on the test rows `I` and `J'` on the test rows `I'`. A product `J i * J' j` has mean
zero as soon as `i ≠ j` and one of the two rows is a common test row, and it has mean `γ` at a common test row. Then the mean product
of the two sums is read from the losses at the test rows alone: the unknown shifts `s`, `s'` cancel. -/

open MeasureTheory ProbabilityTheory Finset

namespace DoubleDifference

section Algebra
variable {ι : Type*}

/-- The sum of products of centred values. -/
lemma sum_centred (A : Finset ι) (hA : (A.card : ℝ) ≠ 0) (f g : ι → ℝ) :
    ∑ i ∈ A, (f i - (∑ j ∈ A, f j) / A.card) * (g i - (∑ j ∈ A, g j) / A.card)
      = ∑ i ∈ A, f i * g i - (∑ i ∈ A, f i) * (∑ i ∈ A, g i) / A.card := by
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ j ∈ A, f j := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ j ∈ A, g j := ⟨_, rfl⟩
  rw [← hF, ← hG]
  have e : ∀ i, (f i - F / A.card) * (g i - G / A.card) = f i * g i - G / A.card * f i - F / A.card * g i + F / A.card * (G / A.card) :=
    fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hF, ← hG]
  field_simp; ring

lemma mean_shift (A : Finset ι) (hA : (A.card : ℝ) ≠ 0) {f d : ι → ℝ} {s : ℝ} (h : ∀ i ∈ A, f i = d i + s) :
    (∑ i ∈ A, f i) / A.card = (∑ i ∈ A, d i) / A.card + s := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp

end Algebra

section Five
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integral of a combination of five functions. -/
lemma integral_five {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (h₅ : Integrable f₅ μ) (a b c d e : ℝ) :
    Integrable (fun ω => a * f₁ ω + b * f₂ ω + c * f₃ ω + d * f₄ ω + e * f₅ ω) μ ∧
    ∫ ω, (a * f₁ ω + b * f₂ ω + c * f₃ ω + d * f₄ ω + e * f₅ ω) ∂μ
      = a * ∫ ω, f₁ ω ∂μ + b * ∫ ω, f₂ ω ∂μ + c * ∫ ω, f₃ ω ∂μ + d * ∫ ω, f₄ ω ∂μ + e * ∫ ω, f₅ ω ∂μ := by
  have q1 : Integrable (fun ω => a * f₁ ω + b * f₂ ω) μ := (h₁.const_mul a).add (h₂.const_mul b)
  have q2 : Integrable (fun ω => a * f₁ ω + b * f₂ ω + c * f₃ ω) μ := q1.add (h₃.const_mul c)
  have q3 : Integrable (fun ω => a * f₁ ω + b * f₂ ω + c * f₃ ω + d * f₄ ω) μ := q2.add (h₄.const_mul d)
  refine ⟨q3.add (h₅.const_mul e), ?_⟩
  rw [integral_add q3 (h₅.const_mul e), integral_add q2 (h₄.const_mul d), integral_add q1 (h₃.const_mul c),
    integral_add (h₁.const_mul a) (h₂.const_mul b)]
  simp only [integral_const_mul]

end Five

/-- The reading of the covariance of two mean errors: test rows `I` with losses `e`, test rows `I'` with losses `e'`. -/
noncomputable def reading {ι : Type*} [DecidableEq ι] (I I' : Finset ι) (e e' : ι → ℝ) : ℝ :=
  ((∑ i ∈ I, e i) / I.card - (∑ i ∈ I ∩ I', e i) / (I ∩ I').card)
      * ((∑ i ∈ I', e' i) / I'.card - (∑ i ∈ I ∩ I', e' i) / (I ∩ I').card)
    + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card)
      * ((∑ i ∈ I ∩ I', (e i - (∑ j ∈ I ∩ I', e j) / (I ∩ I').card) * (e' i - (∑ j ∈ I ∩ I', e' j) / (I ∩ I').card))
          / ((I ∩ I').card - 1))

section Core
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι] {I I' : Finset ι} {J J' e e' : ι → Ω → ℝ}
  {s s' : Ω → ℝ} {γ : ℝ}

/-- The reading in terms of the deviations. -/
lemma reading_eq (hA : 2 ≤ (I ∩ I').card) {d d' f f' : ι → ℝ} {t t' : ℝ} (h : ∀ i ∈ I, f i = d i + t) (h' : ∀ i ∈ I', f' i = d' i + t') :
    reading I I' f f'
      = (1 / (I.card * I'.card)) * ((∑ i ∈ I, d i) * ∑ i ∈ I', d' i)
        + (-(1 / (I.card * (I ∩ I').card))) * ((∑ i ∈ I, d i) * ∑ i ∈ I ∩ I', d' i)
        + (-(1 / ((I ∩ I').card * I'.card))) * ((∑ i ∈ I ∩ I', d i) * ∑ i ∈ I', d' i)
        + (1 / ((I ∩ I').card : ℝ) ^ 2 - (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) / ((I ∩ I').card * ((I ∩ I').card - 1)))
            * ((∑ i ∈ I ∩ I', d i) * ∑ i ∈ I ∩ I', d' i)
        + ((1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) / ((I ∩ I').card - 1)) * ∑ i ∈ I ∩ I', d i * d' i := by
  have c0 : ((I ∩ I').card : ℝ) ≠ 0 := by exact_mod_cast (show (I ∩ I').card ≠ 0 by omega)
  have c1 : ((I ∩ I').card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (I ∩ I').card := by exact_mod_cast hA
    linarith
  have cI : (I.card : ℝ) ≠ 0 := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := I')); exact_mod_cast (show I.card ≠ 0 by omega)
  have cI' : (I'.card : ℝ) ≠ 0 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := I')); exact_mod_cast (show I'.card ≠ 0 by omega)
  have hl : ∀ i ∈ I ∩ I', f i = d i + t := fun i hi => h i (Finset.mem_inter.1 hi).1
  have hr : ∀ i ∈ I ∩ I', f' i = d' i + t' := fun i hi => h' i (Finset.mem_inter.1 hi).2
  have e : ∑ i ∈ I ∩ I', (f i - (∑ j ∈ I ∩ I', f j) / (I ∩ I').card) * (f' i - (∑ j ∈ I ∩ I', f' j) / (I ∩ I').card)
      = ∑ i ∈ I ∩ I', d i * d' i - (∑ i ∈ I ∩ I', d i) * (∑ i ∈ I ∩ I', d' i) / (I ∩ I').card := by
    rw [← sum_centred _ c0, mean_shift _ c0 hl, mean_shift _ c0 hr]
    exact Finset.sum_congr rfl fun i hi => by rw [hl i hi, hr i hi]; ring
  unfold reading
  rw [e, mean_shift _ cI h, mean_shift _ cI' h', mean_shift _ c0 hl, mean_shift _ c0 hr]
  field_simp
  ring

/-- **The double difference.** -/
theorem reading_mean (hA : 2 ≤ (I ∩ I').card) (hJ : ∀ i ∈ I, MemLp (J i) 2 μ) (hJ' : ∀ i ∈ I', MemLp (J' i) 2 μ)
    (hl : ∀ i ∈ I ∩ I', ∀ j ∈ I', j ≠ i → ∫ ω, J i ω * J' j ω ∂μ = 0) (hr : ∀ i ∈ I, ∀ j ∈ I ∩ I', i ≠ j → ∫ ω, J i ω * J' j ω ∂μ = 0)
    (hd : ∀ i ∈ I ∩ I', ∫ ω, J i ω * J' i ω ∂μ = γ) (he : ∀ i ∈ I, ∀ ω, e i ω = J i ω + s ω) (he' : ∀ i ∈ I', ∀ ω, e' i ω = J' i ω + s' ω) :
    Integrable (fun ω => reading I I' (fun i => e i ω) fun i => e' i ω) μ ∧
    ∫ ω, reading I I' (fun i => e i ω) (fun i => e' i ω) ∂μ = (∫ ω, (∑ i ∈ I, J i ω) * ∑ i ∈ I', J' i ω ∂μ) / (I.card * I'.card) := by
  have c0 : ((I ∩ I').card : ℝ) ≠ 0 := by exact_mod_cast (show (I ∩ I').card ≠ 0 by omega)
  have c1 : ((I ∩ I').card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (I ∩ I').card := by exact_mod_cast hA
    linarith
  have cI : (I.card : ℝ) ≠ 0 := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := I')); exact_mod_cast (show I.card ≠ 0 by omega)
  have cI' : (I'.card : ℝ) ≠ 0 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := I')); exact_mod_cast (show I'.card ≠ 0 by omega)
  have hAJ : ∀ i ∈ I ∩ I', MemLp (J i) 2 μ := fun i hi => hJ i (Finset.mem_inter.1 hi).1
  have hAJ' : ∀ i ∈ I ∩ I', MemLp (J' i) 2 μ := fun i hi => hJ' i (Finset.mem_inter.1 hi).2
  have row : ∀ i ∈ I ∩ I', ∑ j ∈ I', ∫ ω, J i ω * J' j ω ∂μ = γ := fun i hi => by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_inter.1 hi).2 fun j hj hji => hl i hi j hj hji, hd i hi]
  have col : ∀ j ∈ I ∩ I', ∑ i ∈ I, ∫ ω, J i ω * J' j ω ∂μ = γ := fun j hj => by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_inter.1 hj).1 fun i hi hij => hr i hi j hj hij, hd j hj]
  have rowA : ∀ i ∈ I ∩ I', ∑ j ∈ I ∩ I', ∫ ω, J i ω * J' j ω ∂μ = γ := fun i hi => by
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => hl i hi j (Finset.mem_inter.1 hj).2 hji, hd i hi]
  have v2 : ∫ ω, (∑ i ∈ I, J i ω) * ∑ i ∈ I ∩ I', J' i ω ∂μ = (I ∩ I').card * γ := by
    rw [Ladder.integral_sum_mul_sum I (I ∩ I') hJ hAJ', Finset.sum_comm, Finset.sum_congr rfl col, Finset.sum_const, nsmul_eq_mul]
  have v3 : ∫ ω, (∑ i ∈ I ∩ I', J i ω) * ∑ i ∈ I', J' i ω ∂μ = (I ∩ I').card * γ := by
    rw [Ladder.integral_sum_mul_sum (I ∩ I') I' hAJ hJ', Finset.sum_congr rfl row, Finset.sum_const, nsmul_eq_mul]
  have v4 : ∫ ω, (∑ i ∈ I ∩ I', J i ω) * ∑ i ∈ I ∩ I', J' i ω ∂μ = (I ∩ I').card * γ := by
    rw [Ladder.integral_sum_mul_sum (I ∩ I') (I ∩ I') hAJ hAJ', Finset.sum_congr rfl rowA, Finset.sum_const, nsmul_eq_mul]
  have i5 : ∀ i ∈ I ∩ I', Integrable (fun ω => J i ω * J' i ω) μ := fun i hi => Ladder.int_mul (hAJ i hi) (hAJ' i hi)
  have v5 : ∫ ω, ∑ i ∈ I ∩ I', J i ω * J' i ω ∂μ = (I ∩ I').card * γ := by
    rw [integral_finsetSum _ i5, Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul]
  have m1 := memLp_finsetSum I hJ
  have m1' := memLp_finsetSum I' hJ'
  have mA := memLp_finsetSum (I ∩ I') hAJ
  have mA' := memLp_finsetSum (I ∩ I') hAJ'
  have e0 : (fun ω => reading I I' (fun i => e i ω) fun i => e' i ω) = _ :=
    funext fun ω => reading_eq hA (fun i hi => he i hi ω) (fun i hi => he' i hi ω)
  obtain ⟨j1, j2⟩ := integral_five (Ladder.int_mul m1 m1') (Ladder.int_mul m1 mA') (Ladder.int_mul mA m1') (Ladder.int_mul mA mA')
    (integrable_finsetSum _ i5) (1 / (I.card * I'.card)) (-(1 / (I.card * (I ∩ I').card))) (-(1 / ((I ∩ I').card * I'.card)))
    (1 / ((I ∩ I').card : ℝ) ^ 2 - (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) / ((I ∩ I').card * ((I ∩ I').card - 1)))
    ((1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) / ((I ∩ I').card - 1))
  rw [e0]
  refine ⟨j1, j2.trans ?_⟩
  rw [v2, v3, v4, v5]
  field_simp
  ring

end Core

end DoubleDifference
