import CVNet.AnyLearner.Studentized.IndependentTerms
/-! # Studentized sums of independent, not identically distributed, bounded terms

The summands are `f i (x i)`: bounded by `A`, of mean zero, with average variance at least `c₀`. The interval whose
half-width uses the mean of the squares has coverage error at most `C √(1 + log n) / √n`. -/

open MeasureTheory ProbabilityTheory Finset CVNet CVNet.AnyLearner CVNet.AnyLearner.IndependentTerms

namespace Freeze.VaryingTerms

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]

/-- `n^{-1/2} ∑ f i (x i)`. -/
noncomputable def tot (f : ι → Z → ℝ) (x : ι → Z) : ℝ := (∑ i, f i (x i)) / √(Fintype.card ι)

/-- The same sum without observation `i`. -/
noncomputable def totOut (f : ι → Z → ℝ) (i : ι) (x : ι → Z) : ℝ := (∑ j ∈ univ.erase i, f j (x j)) / √(Fintype.card ι)

/-- The mean of the squares. -/
noncomputable def msq (f : ι → Z → ℝ) (x : ι → Z) : ℝ := (∑ i, f i (x i) ^ 2) / Fintype.card ι

/-- The same mean without the term of observation `i`. -/
noncomputable def msqOut (f : ι → Z → ℝ) (i : ι) (x : ι → Z) : ℝ := (∑ j ∈ univ.erase i, f j (x j) ^ 2) / Fintype.card ι

omit [MeasurableSpace Z] in
theorem sum_erase_free (h : ι → Z → ℝ) (i : ι) (x : ι → Z) (z : Z) :
    ∑ j ∈ univ.erase i, h j (Function.update x i z j) = ∑ j ∈ univ.erase i, h j (x j) :=
  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [MeasurableSpace Z] in
theorem tot_sub (f : ι → Z → ℝ) (i : ι) (x : ι → Z) : tot f x - totOut f i x = f i (x i) / √(Fintype.card ι) := by
  unfold tot totOut
  rw [← Finset.add_sum_erase univ (fun j => f j (x j)) (mem_univ i)]; ring

omit [MeasurableSpace Z] in
theorem msq_sub (f : ι → Z → ℝ) (i : ι) (x : ι → Z) : msq f x - msqOut f i x = f i (x i) ^ 2 / Fintype.card ι := by
  unfold msq msqOut
  rw [← Finset.add_sum_erase univ (fun j => f j (x j) ^ 2) (mem_univ i)]; ring

omit [DecidableEq ι] in
theorem bm_tot {f : ι → Z → ℝ} (hf : ∀ i, BM (f i)) : BM (tot f) :=
  (BM.sum _ fun i _ => bm_eval (hf i) i).div_const _

theorem bm_totOut {f : ι → Z → ℝ} (hf : ∀ i, BM (f i)) (i : ι) : BM (totOut f i) :=
  (BM.sum _ fun j _ => bm_eval (hf j) j).div_const _

omit [DecidableEq ι] in
theorem bm_msq {f : ι → Z → ℝ} (hf : ∀ i, BM (f i)) : BM (msq f) :=
  (BM.sum _ fun i _ => bm_eval ((hf i).pow 2) i).div_const _

theorem bm_msqOut {f : ι → Z → ℝ} (hf : ∀ i, BM (f i)) (i : ι) : BM (msqOut f i) :=
  (BM.sum _ fun j _ => bm_eval ((hf j).pow 2) j).div_const _

variable {P : Measure Z} [IsProbabilityMeasure P]

theorem integral_sum_sq_var {h : ι → Z → ℝ} (hh : ∀ i, BM (h i)) (h0 : ∀ i, ∫ z, h i z ∂P = 0) :
    ∫ x, (∑ i, h i (x i)) ^ 2 ∂(Measure.pi fun _ : ι => P) = ∑ i, ∫ z, h i z ^ 2 ∂P := by
  rw [integral_sq_sum_orth univ (fun i _ => bm_eval (hh i) i) fun i _ j _ hij => ?_]
  · exact Finset.sum_congr rfl fun i _ => integral_eval ((hh i).pow 2) i
  · rw [integral_resample P i ((bm_eval (hh i) i).mul (bm_eval (hh j) j))]
    simp only [Function.update_self, Function.update_of_ne hij.symm, integral_mul_const, h0, zero_mul, integral_zero]

variable {f : ι → Z → ℝ} {A : ℝ}

theorem secondMoment_tot [Nonempty ι] (bf : ∀ i, BM (f i)) (h0 : ∀ i, ∫ z, f i z ∂P = 0) :
    secondMoment P (tot f) = (∑ i, ∫ z, f i z ^ 2 ∂P) / Fintype.card ι := by
  have hn := card_real_pos (ι := ι)
  have e1 : ∀ x : ι → Z, tot f x ^ 2 = 1 / (Fintype.card ι : ℝ) * (∑ i, f i (x i)) ^ 2 := fun x => by
    unfold tot; rw [div_pow, Real.sq_sqrt hn.le]; ring
  unfold secondMoment
  simp only [e1]
  rw [integral_const_mul, integral_sum_sq_var bf h0]
  ring

/-- The mean of the squares is within `A⁴ / n` of its expectation in mean square. -/
theorem integral_msq_sub_sq_le [Nonempty ι] (bf : ∀ i, BM (f i)) (hA : ∀ i z, |f i z| ≤ A) :
    ∫ x, (msq f x - (∑ i, ∫ z, f i z ^ 2 ∂P) / Fintype.card ι) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤ A ^ 4 / Fintype.card ι := by
  have hn := card_real_pos (ι := ι)
  set s : ι → ℝ := fun i => ∫ z, f i z ^ 2 ∂P with hs
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have bh : ∀ i, BM fun z => f i z ^ 2 - s i := fun i => ((bf i).pow 2).sub (BM.const (s i))
  have h0 : ∀ i, ∫ z, (f i z ^ 2 - s i) ∂P = 0 := fun i => by
    rw [integral_sub ((bf i).pow 2).integrable (BM.const (s i)).integrable, integral_const, probReal_univ, one_smul]
    exact sub_self _
  have e1 : ∀ x : ι → Z, (msq f x - (∑ i, s i) / n) ^ 2 = 1 / n ^ 2 * (∑ i, (f i (x i) ^ 2 - s i)) ^ 2 := fun x => by
    unfold msq
    rw [Finset.sum_sub_distrib, ← hnd, ← sub_div]
    ring
  simp only [e1]
  rw [integral_const_mul, integral_sum_sq_var bh h0]
  have h1 : ∀ i, ∫ z, (f i z ^ 2 - s i) ^ 2 ∂P ≤ A ^ 4 := by
    intro i
    have h2 := integral_sq_shift P ((bf i).pow 2) (rfl : ∫ z, f i z ^ 2 ∂P = s i) 0
    have h3 : ∫ z, (f i z ^ 2 - 0) ^ 2 ∂P ≤ A ^ 4 := by
      have h4 := integral_mono (μ := P) ((((bf i).pow 2).sub (BM.const 0)).pow 2).integrable (integrable_const (A ^ 4))
        fun z => by
          show (f i z ^ 2 - 0) ^ 2 ≤ A ^ 4
          rw [sub_zero]
          calc (f i z ^ 2) ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq_bound (hA i) z) 2
            _ = A ^ 4 := by ring
      simpa using h4
    nlinarith [sq_nonneg (s i - 0)]
  calc 1 / n ^ 2 * ∑ i, ∫ z, (f i z ^ 2 - s i) ^ 2 ∂P ≤ 1 / n ^ 2 * (n * A ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans (le_of_eq ?_)
        rw [card_univ, nsmul_eq_mul]
    _ = A ^ 4 / n := by field_simp

/-- One-sided Hoeffding bound. -/
theorem upper_tail_var [Nonempty ι] {h : ι → Z → ℝ} (hh : ∀ i, Measurable (h i)) (hA0 : 0 < A) (hA : ∀ i z, |h i z| ≤ A)
    (h0 : ∀ i, ∫ z, h i z ∂P = 0) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (Measure.pi fun _ : ι => P).real {x : ι → Z | ℓ * √(Fintype.card ι) ≤ ∑ i, h i (x i)} ≤ Real.exp (-ℓ ^ 2 / (2 * A ^ 2)) := by
  have hn := card_real_pos (ι := ι)
  have hi : iIndepFun (fun (i : ι) (x : ι → Z) => h i (x i)) (Measure.pi fun _ : ι => P) :=
    iIndepFun_pi (X := fun (i : ι) (z : Z) => h i z) fun i => (hh i).aemeasurable
  have hs : ∀ i ∈ (univ : Finset ι), HasSubgaussianMGF (fun x : ι → Z => h i (x i)) ((‖A - -A‖₊ / 2) ^ 2)
      (Measure.pi fun _ : ι => P) := fun i _ =>
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((hh i).comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun x => ⟨(abs_le.mp (hA i _)).1, (abs_le.mp (hA i _)).2⟩)
      (by rw [integral_eval ⟨hh i, A, hA i⟩ i, h0])
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi hs (ε := ℓ * √(Fintype.card ι)) (by positivity)).trans (le_of_eq ?_)
  have e : (((‖A - -A‖₊ / 2) ^ 2 : NNReal) : ℝ) = A ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, show A - -A = 2 * A by ring, abs_of_nonneg (by positivity)]
    ring
  congr 1
  push_cast at e ⊢
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, e, mul_pow, Real.sq_sqrt hn.le]
  field_simp

/-- Two-sided Hoeffding bound for the normalised sum. -/
theorem tot_tail [Nonempty ι] (hf : ∀ i, Measurable (f i)) (hA0 : 0 < A) (hA : ∀ i z, |f i z| ≤ A)
    (h0 : ∀ i, ∫ z, f i z ∂P = 0) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (Measure.pi fun _ : ι => P).real {x : ι → Z | |tot f x| ≤ ℓ}ᶜ ≤ 2 * Real.exp (-ℓ ^ 2 / (2 * A ^ 2)) := by
  have hn := card_real_pos (ι := ι)
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  have h1 := upper_tail_var (ι := ι) (P := P) hf hA0 hA h0 hℓ
  have h2 := upper_tail_var (ι := ι) (P := P) (h := fun i z => -f i z) (fun i => (hf i).neg) hA0
    (fun i z => by rw [abs_neg]; exact hA i z) (fun i => by rw [integral_neg, h0, neg_zero]) hℓ
  have hsub : {x : ι → Z | |tot f x| ≤ ℓ}ᶜ
      ⊆ {x | ℓ * √(Fintype.card ι) ≤ ∑ i, f i (x i)} ∪ {x | ℓ * √(Fintype.card ι) ≤ ∑ i, -f i (x i)} := by
    intro x hx
    have h3 : ℓ < |tot f x| := not_le.mp hx
    unfold tot at h3
    rcases lt_abs.mp h3 with h4 | h4
    · exact Or.inl ((lt_div_iff₀ hsn).mp h4).le
    · refine Or.inr ?_
      show ℓ * √(Fintype.card ι) ≤ ∑ i, -f i (x i)
      rw [Finset.sum_neg_distrib]
      rw [← neg_div] at h4
      exact ((lt_div_iff₀ hsn).mp h4).le
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

variable {c₀ : ℝ}

omit [DecidableEq ι] in
theorem bound_pos_var [Nonempty ι] (hf : ∀ i, Measurable (f i)) (hA : ∀ i z, |f i z| ≤ A) (hc : 0 < c₀)
    (hv : c₀ ≤ (∑ i, ∫ z, f i z ^ 2 ∂P) / Fintype.card ι) :
    0 < A ∧ (∑ i, ∫ z, f i z ^ 2 ∂P) / Fintype.card ι ≤ A ^ 2 := by
  have hn := card_real_pos (ι := ι)
  have h1 : (∑ i, ∫ z, f i z ^ 2 ∂P) / Fintype.card ι ≤ A ^ 2 := by
    rw [div_le_iff₀ hn]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => integral_sq_le (P := P) ⟨hf i, A, hA i⟩ (hA i)).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul, mul_comm]
  refine ⟨?_, h1⟩
  have : Nonempty Z := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact (IsProbabilityMeasure.ne_zero P) (Measure.eq_zero_of_isEmpty P)
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h2 : 0 ≤ A := (abs_nonneg _).trans (hA i z)
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3] at h1; norm_num at h1; linarith
  · exact h3

end

universe u₁ u₂

/-- **Coverage of the studentized interval for independent bounded terms with different laws.** -/
theorem varying_coverage (A c₀ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) [Fintype ι] [Nonempty ι] [MeasurableSpace Z] (P : Measure Z)
      [IsProbabilityMeasure P] (f : ι → Z → ℝ), (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ A) →
      (∀ i, ∫ z, f i z ∂P = 0) → c₀ ≤ (∑ i, ∫ z, f i z ^ 2 ∂P) / Fintype.card ι →
      ∀ z α : ℝ, IsTwoSided z α →
        |(Measure.pi fun _ : ι => P).real {x | |tot f x| ≤ z * √(msq f x)} - (1 - α)|
          ≤ C * (√(1 + Real.log (Fintype.card ι)) / √(Fintype.card ι)) := by
  obtain ⟨C, hC, h⟩ := studentized_coverage_fixed.{u₁, u₂} A c₀
  refine ⟨C * (31 * |1 + A| ^ 8), by positivity, ?_⟩
  intro ι Z _ _ _ P _ f hf hA h0 hv z α hz
  classical
  obtain ⟨hA0, hv2⟩ := bound_pos_var hf hA hc hv
  have bf : ∀ i, BM (f i) := fun i => ⟨hf i, A, hA i⟩
  have hn := card_real_pos (ι := ι)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  obtain ⟨hr, hℓ, k1, k2, k3, k4, hL⟩ := level_facts hA0 hn1
  have hS := secondMoment_tot (ι := ι) (P := P) bf h0
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  have hsq : A ^ 4 / (Fintype.card ι : ℝ) ≤ radius A (Fintype.card ι) ^ 2 := by
    calc A ^ 4 / (Fintype.card ι : ℝ) = (A ^ 2 / √(Fintype.card ι : ℝ)) ^ 2 := by rw [div_pow, Real.sq_sqrt hn.le]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) k2 2
  have hmse : ∫ x, (msq f x - secondMoment P (tot f)) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤ radius A (Fintype.card ι) ^ 2 := by
    rw [hS]; exact (integral_msq_sub_sq_le bf hA).trans hsq
  have hL1 : LeaveOneOut (ι := ι) P (fun i x => f i (x i)) (tot f) (totOut f)
      {x | |tot f x| ≤ level A (Fintype.card ι)} A c₀ (radius A (Fintype.card ι)) := by
    refine
      { c₀_pos := hc
        r_pos := hr
        meas_J := fun i => (hf i).comp (measurable_pi_apply i)
        abs_J_le := fun i x => hA i _
        centered := fun i x => by simpa using h0 i
        F_eq := fun x => rfl
        bm_F' := bm_totOut bf
        F'_free := fun i x z => by unfold totOut; rw [sum_erase_free]
        s2_ge := by rw [hS]; exact hv
        s2_le := by rw [hS]; exact hv2
        kernel := ?_
        meas_G := measurableSet_le (bm_tot bf).1.abs measurable_const
        bad := ?_
        close := fun x _ i => ?_ }
    · have e1 : ∀ x : ι → Z, steinKernel (fun i x => f i (x i)) (tot f) (totOut f) x = msq f x := fun x => by
        unfold steinKernel msq
        simp only [tot_sub]
        rw [Finset.sum_congr rfl fun i _ => (by ring : f i (x i) * (f i (x i) / √(Fintype.card ι : ℝ)) = f i (x i) ^ 2 / √(Fintype.card ι : ℝ)),
          ← Finset.sum_div, div_div, Real.mul_self_sqrt hn.le]
      simp only [e1]
      exact integral_abs_le_of_sq _ ((bm_msq bf).sub (BM.const _)) hr hmse
    · have h1 := tot_tail (ι := ι) (P := P) hf hA0 hA h0 (zero_le_one.trans hℓ)
      have h2 : Real.exp (-level A (Fintype.card ι) ^ 2 / (2 * A ^ 2)) ≤ 1 / (2 * (Fintype.card ι : ℝ)) := by
        have h3 : -level A (Fintype.card ι) ^ 2 / (2 * A ^ 2) ≤ -(1 + Real.log (Fintype.card ι)) := by
          rw [k4, div_le_iff₀ (by positivity)]
          have : A ^ 2 ≤ (1 + A) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 1 + Real.log (Fintype.card ι : ℝ))]
        have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc _ ≤ Real.exp (-(1 + Real.log (Fintype.card ι))) := Real.exp_le_exp.mpr h3
          _ = 1 / (Real.exp 1 * (Fintype.card ι : ℝ)) := by rw [Real.exp_neg, Real.exp_add, Real.exp_log hn, one_div]
          _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr)
      refine le_trans ?_ k1
      calc √(Fintype.card ι : ℝ) * _ ≤ √(Fintype.card ι : ℝ) * (2 * (1 / (2 * (Fintype.card ι : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) hsn.le; linarith
        _ = √(Fintype.card ι : ℝ) / (√(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ)) := by rw [Real.mul_self_sqrt hn.le]; field_simp
        _ = _ := by field_simp
    · rw [tot_sub, abs_div, abs_of_pos hsn]
      exact (div_le_div_of_nonneg_right (hA i _) hsn.le).trans k3
  have hstab : ∀ x ∈ {x : ι → Z | |tot f x| ≤ level A (Fintype.card ι)}, ∑ i, (msq f x - msqOut f i x) ^ 2 ≤ radius A (Fintype.card ι) ^ 2 := by
    intro x _
    simp only [msq_sub]
    calc ∑ i, (f i (x i) ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ≤ ∑ _i : ι, A ^ 4 / (Fintype.card ι : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [div_pow]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc (f i (x i) ^ 2) ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq_bound (hA i) _) 2
            _ = A ^ 4 := by ring
      _ = A ^ 4 / (Fintype.card ι : ℝ) := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp
      _ ≤ _ := hsq
  have hlog : Real.log (1 / radius A (Fintype.card ι)) ≤ level A (Fintype.card ι) ^ 2 := by
    have h1 : 1 / radius A (Fintype.card ι) ≤ √(Fintype.card ι : ℝ) := by
      rw [div_le_iff₀ hr]
      have h2 := mul_le_mul_of_nonneg_left k1 hsn.le
      rwa [mul_one_div_cancel hsn.ne'] at h2
    calc Real.log (1 / radius A (Fintype.card ι)) ≤ Real.log √(Fintype.card ι : ℝ) := Real.log_le_log (one_div_pos.mpr hr) h1
      _ = Real.log (Fintype.card ι) / 2 := Real.log_sqrt hn.le
      _ ≤ level A (Fintype.card ι) ^ 2 := by rw [k4]; nlinarith [sq_nonneg A]
  have h1 := h ι Z P _ _ _ _ (msq f) (msqOut f) _ _ hL1 (bm_msq bf) (bm_msqOut bf)
    (fun i x z => by unfold msqOut; rw [sum_erase_free (fun i z => f i z ^ 2)]) hmse (fun x hx => hx) hstab hℓ hlog z α hz
  refine h1.trans ?_
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + A), mul_assoc C]
  refine mul_le_mul_of_nonneg_left ((error_le (ς := 0) hA0 hn1 (by ring)).trans (le_of_eq ?_)) hC
  ring

end Freeze.VaryingTerms
