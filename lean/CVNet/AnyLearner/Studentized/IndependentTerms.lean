import CVNet.AnyLearner.Studentized.Main
import Mathlib.Probability.Moments.SubGaussian
/-! # The hypotheses are satisfiable: sums of independent bounded terms

The summands `J_i = f (x_i)`, with `f` bounded by `A` and of mean zero, satisfy all hypotheses with
`r = (1 + A)² / √n` and `ℓ = (1 + A) √(2 (1 + log n))`. The general theorems then give the rate `1 / √n` for
the normalised sum and the rate `√(1 + log n) / √n` for the coverage of the interval whose half-width uses
the mean of the squares. If an independent error with variance at most `ς²` is added to that variance
estimate, the coverage changes by at most a multiple of `(1 + log n)² ς²`. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet.AnyLearner.IndependentTerms

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]

/-- `n^{-1/2} ∑ f (x_i)`. -/
noncomputable def total (f : Z → ℝ) (x : ι → Z) : ℝ := (∑ i, f (x i)) / √(Fintype.card ι)

/-- The same sum without observation `i`. -/
noncomputable def totalWithout (f : Z → ℝ) (i : ι) (x : ι → Z) : ℝ :=
  (∑ j ∈ univ.erase i, f (x j)) / √(Fintype.card ι)

/-- The mean of the squares `f (x_i)²`. -/
noncomputable def meanSquare (f : Z → ℝ) (x : ι → Z) : ℝ := (∑ i, f (x i) ^ 2) / Fintype.card ι

/-- The same mean without the term of observation `i`. -/
noncomputable def meanSquareWithout (f : Z → ℝ) (i : ι) (x : ι → Z) : ℝ :=
  (∑ j ∈ univ.erase i, f (x j) ^ 2) / Fintype.card ι

/-- The radius `r` as a function of the bound `A` and the sample size `n`. -/
noncomputable def radius (A n : ℝ) : ℝ := (1 + A) ^ 2 / √n

/-- The level `ℓ` as a function of the bound `A` and the sample size `n`. -/
noncomputable def level (A n : ℝ) : ℝ := (1 + A) * √(2 * (1 + Real.log n))

omit [MeasurableSpace Z] in
theorem sum_erase_update (h : Z → ℝ) (i : ι) (x : ι → Z) (z : Z) :
    ∑ j ∈ univ.erase i, h (Function.update x i z j) = ∑ j ∈ univ.erase i, h (x j) :=
  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [MeasurableSpace Z] in
theorem total_sub (f : Z → ℝ) (i : ι) (x : ι → Z) :
    total f x - totalWithout f i x = f (x i) / √(Fintype.card ι) := by
  unfold total totalWithout
  rw [← Finset.add_sum_erase univ (fun j => f (x j)) (mem_univ i)]; ring

omit [MeasurableSpace Z] in
theorem meanSquare_sub (f : Z → ℝ) (i : ι) (x : ι → Z) :
    meanSquare f x - meanSquareWithout f i x = f (x i) ^ 2 / Fintype.card ι := by
  unfold meanSquare meanSquareWithout
  rw [← Finset.add_sum_erase univ (fun j => f (x j) ^ 2) (mem_univ i)]; ring

omit [DecidableEq ι] in
theorem bm_eval {h : Z → ℝ} (hh : BM h) (i : ι) : BM fun x : ι → Z => h (x i) := hh.comp (measurable_pi_apply i)

omit [DecidableEq ι] in
theorem bm_total {f : Z → ℝ} (hf : BM f) : BM (total (ι := ι) f) := (BM.sum _ fun i _ => bm_eval hf i).div_const _

theorem bm_totalWithout {f : Z → ℝ} (hf : BM f) (i : ι) : BM (totalWithout f i) :=
  (BM.sum _ fun j _ => bm_eval hf j).div_const _

omit [DecidableEq ι] in
theorem bm_meanSquare {f : Z → ℝ} (hf : BM f) : BM (meanSquare (ι := ι) f) :=
  (BM.sum _ fun i _ => bm_eval (hf.pow 2) i).div_const _

theorem bm_meanSquareWithout {f : Z → ℝ} (hf : BM f) (i : ι) : BM (meanSquareWithout f i) :=
  (BM.sum _ fun j _ => bm_eval (hf.pow 2) j).div_const _

variable {P : Measure Z} [IsProbabilityMeasure P]

theorem integral_eval {h : Z → ℝ} (hh : BM h) (i : ι) :
    ∫ x, h (x i) ∂(Measure.pi fun _ : ι => P) = ∫ z, h z ∂P := by
  rw [integral_resample P i (bm_eval hh i)]
  simp

theorem integral_sum_sq {h : Z → ℝ} (hh : BM h) (h0 : ∫ z, h z ∂P = 0) :
    ∫ x, (∑ i, h (x i)) ^ 2 ∂(Measure.pi fun _ : ι => P) = Fintype.card ι * ∫ z, h z ^ 2 ∂P := by
  rw [integral_sq_sum_orth univ (fun i _ => bm_eval hh i) fun i _ j _ hij => ?_]
  · rw [Finset.sum_congr rfl fun i _ => integral_eval (hh.pow 2) i, Finset.sum_const, card_univ, nsmul_eq_mul]
  · rw [integral_resample P i ((bm_eval hh i).mul (bm_eval hh j))]
    simp only [Function.update_self, Function.update_of_ne hij.symm, integral_mul_const, h0, zero_mul, integral_zero]

variable {f : Z → ℝ} {A : ℝ}

omit [DecidableEq ι] in
theorem card_real_pos [Nonempty ι] : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

theorem secondMoment_total [Nonempty ι] (bf : BM f) (h0 : ∫ z, f z ∂P = 0) :
    secondMoment P (total (ι := ι) f) = ∫ z, f z ^ 2 ∂P := by
  have hn := card_real_pos (ι := ι)
  have e1 : ∀ x : ι → Z, total f x ^ 2 = 1 / (Fintype.card ι : ℝ) * (∑ i, f (x i)) ^ 2 := fun x => by
    unfold total; rw [div_pow, Real.sq_sqrt hn.le]; ring
  unfold secondMoment
  simp only [e1]
  rw [integral_const_mul, integral_sum_sq bf h0]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem sq_le_sq_bound (hA : ∀ z, |f z| ≤ A) (z : Z) : f z ^ 2 ≤ A ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA z) 2

theorem integral_sq_le (bf : BM f) (hA : ∀ z, |f z| ≤ A) : ∫ z, f z ^ 2 ∂P ≤ A ^ 2 := by
  have h1 := integral_mono (μ := P) (bf.pow 2).integrable (integrable_const (A ^ 2)) (sq_le_sq_bound hA)
  simpa using h1

/-- The mean of the squares is within `A⁴ / n` of its expectation in mean square. -/
theorem integral_meanSquare_sub_sq_le [Nonempty ι] (bf : BM f) (hA : ∀ z, |f z| ≤ A) :
    ∫ x, (meanSquare f x - ∫ z, f z ^ 2 ∂P) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤ A ^ 4 / Fintype.card ι := by
  have hn := card_real_pos (ι := ι)
  set s := ∫ z, f z ^ 2 ∂P with hs
  set n : ℝ := (Fintype.card ι : ℝ) with hnd
  have bh : BM fun z => f z ^ 2 - s := (bf.pow 2).sub (BM.const s)
  have h0 : ∫ z, (f z ^ 2 - s) ∂P = 0 := by
    rw [integral_sub (bf.pow 2).integrable (BM.const s).integrable, integral_const, probReal_univ, one_smul, ← hs, sub_self]
  have e1 : ∀ x : ι → Z, (meanSquare f x - s) ^ 2 = 1 / n ^ 2 * (∑ i, (f (x i) ^ 2 - s)) ^ 2 := fun x => by
    unfold meanSquare
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, ← hnd]
    field_simp
  simp only [e1]
  rw [integral_const_mul, integral_sum_sq bh h0, ← hnd]
  have h1 : ∫ z, (f z ^ 2 - s) ^ 2 ∂P ≤ A ^ 4 := by
    have h2 := integral_sq_shift P (bf.pow 2) hs.symm 0
    have h3 : ∫ z, (f z ^ 2 - 0) ^ 2 ∂P ≤ A ^ 4 := by
      have h4 := integral_mono (μ := P) (((bf.pow 2).sub (BM.const 0)).pow 2).integrable (integrable_const (A ^ 4)) fun z => by
        show (f z ^ 2 - 0) ^ 2 ≤ A ^ 4
        rw [sub_zero]
        calc (f z ^ 2) ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq_bound hA z) 2
          _ = A ^ 4 := by ring
      simpa using h4
    nlinarith [sq_nonneg (s - 0)]
  calc 1 / n ^ 2 * (n * ∫ z, (f z ^ 2 - s) ^ 2 ∂P) ≤ 1 / n ^ 2 * (n * A ^ 4) := by gcongr
    _ = A ^ 4 / n := by field_simp

/-- One-sided Hoeffding bound. -/
theorem upper_tail [Nonempty ι] {h : Z → ℝ} (hh : Measurable h) (hA0 : 0 < A) (hA : ∀ z, |h z| ≤ A)
    (h0 : ∫ z, h z ∂P = 0) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (Measure.pi fun _ : ι => P).real {x : ι → Z | ℓ * √(Fintype.card ι) ≤ ∑ i, h (x i)} ≤ Real.exp (-ℓ ^ 2 / (2 * A ^ 2)) := by
  have hn := card_real_pos (ι := ι)
  have hi : iIndepFun (fun (i : ι) (x : ι → Z) => h (x i)) (Measure.pi fun _ : ι => P) :=
    iIndepFun_pi (X := fun (_ : ι) (z : Z) => h z) fun _ => hh.aemeasurable
  have hs : ∀ i ∈ (univ : Finset ι), HasSubgaussianMGF (fun x : ι → Z => h (x i)) ((‖A - -A‖₊ / 2) ^ 2)
      (Measure.pi fun _ : ι => P) := fun i _ =>
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hh.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun x => ⟨(abs_le.mp (hA _)).1, (abs_le.mp (hA _)).2⟩)
      (by rw [integral_eval ⟨hh, A, hA⟩ i, h0])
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
theorem total_tail [Nonempty ι] (hf : Measurable f) (hA0 : 0 < A) (hA : ∀ z, |f z| ≤ A)
    (h0 : ∫ z, f z ∂P = 0) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (Measure.pi fun _ : ι => P).real {x : ι → Z | |total f x| ≤ ℓ}ᶜ ≤ 2 * Real.exp (-ℓ ^ 2 / (2 * A ^ 2)) := by
  have hn := card_real_pos (ι := ι)
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  have h1 := upper_tail (ι := ι) (P := P) hf hA0 hA h0 hℓ
  have h2 := upper_tail (ι := ι) (P := P) (h := fun z => -f z) hf.neg hA0 (fun z => by rw [abs_neg]; exact hA z)
    (by rw [integral_neg, h0, neg_zero]) hℓ
  have hsub : {x : ι → Z | |total f x| ≤ ℓ}ᶜ
      ⊆ {x | ℓ * √(Fintype.card ι) ≤ ∑ i, f (x i)} ∪ {x | ℓ * √(Fintype.card ι) ≤ ∑ i, -f (x i)} := by
    intro x hx
    have h3 : ℓ < |total f x| := not_le.mp hx
    unfold total at h3
    rcases lt_abs.mp h3 with h4 | h4
    · exact Or.inl ((lt_div_iff₀ hsn).mp h4).le
    · refine Or.inr ?_
      show ℓ * √(Fintype.card ι) ≤ ∑ i, -f (x i)
      rw [Finset.sum_neg_distrib]
      rw [← neg_div] at h4
      exact ((lt_div_iff₀ hsn).mp h4).le
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end

/-- The numbers `r`, `ℓ` satisfy the relations required by the general theorems. -/
theorem level_facts {A n : ℝ} (hA0 : 0 < A) (hn : 1 ≤ n) :
    0 < radius A n ∧ 1 ≤ level A n ∧ 1 / √n ≤ radius A n ∧ A ^ 2 / √n ≤ radius A n ∧ A / √n ≤ radius A n
      ∧ level A n ^ 2 = 2 * (1 + A) ^ 2 * (1 + Real.log n) ∧ 0 ≤ Real.log n := by
  have hn0 : 0 < n := by linarith
  have hsn : 0 < √n := Real.sqrt_pos.mpr hn0
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn
  have e1 : level A n ^ 2 = 2 * (1 + A) ^ 2 * (1 + Real.log n) := by
    unfold level; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨by unfold radius; positivity, ?_, ?_, ?_, ?_, e1, hL⟩
  · unfold level
    exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.mpr (by linarith))
  all_goals
    unfold radius
    refine div_le_div_of_nonneg_right ?_ hsn.le
    nlinarith

/-- `(1 + log n)³ ≤ 27 n`. -/
theorem log_cube_le {n : ℝ} (hn : 1 ≤ n) : (1 + Real.log n) ^ 3 ≤ 27 * n := by
  have hn0 : 0 < n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn
  have h1 : 1 + Real.log n / 3 ≤ Real.exp (Real.log n / 3) := by linarith [Real.add_one_le_exp (Real.log n / 3)]
  have h2 : (1 + Real.log n / 3) ^ 3 ≤ Real.exp (Real.log n / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : Real.exp (Real.log n / 3) ^ 3 = n := by
    rw [← Real.exp_natCast_mul]
    have : ((3 : ℕ) : ℝ) * (Real.log n / 3) = Real.log n := by push_cast; ring
    rw [this, Real.exp_log hn0]
  rw [h3] at h2
  have h4 : (1 + Real.log n) ^ 3 ≤ (3 * (1 + Real.log n / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  calc _ ≤ _ := h4
    _ = 27 * (1 + Real.log n / 3) ^ 3 := by ring
    _ ≤ _ := by linarith

/-- The error terms in closed form. -/
theorem error_le {A n ς ϱ : ℝ} (hA0 : 0 < A) (hn : 1 ≤ n) (hϱ : ϱ ^ 2 = radius A n ^ 2 + ς ^ 2) :
    √n * radius A n ^ 2 + level A n * radius A n + level A n ^ 4 * ϱ ^ 2
      ≤ 31 * (1 + A) ^ 8 * (√(1 + Real.log n) / √n + (1 + Real.log n) ^ 2 * ς ^ 2) := by
  have hn0 : 0 < n := by linarith
  obtain ⟨-, -, -, -, -, e1, hL⟩ := level_facts hA0 hn
  have hc := log_cube_le hn
  set b := √n with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr hn0
  have hb2 : b ^ 2 = n := Real.sq_sqrt hn0.le
  set L := 1 + Real.log n with hLd
  have hL1 : 1 ≤ L := by linarith
  set a := √L with ha
  have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr hL1
  have ha2 : a ^ 2 = L := Real.sq_sqrt (by linarith)
  set p := 1 + A with hp
  have hp1 : 1 ≤ p := by linarith
  have p38 : p ^ 3 ≤ p ^ 8 := pow_le_pow_right₀ hp1 (by norm_num)
  have p48 : p ^ 4 ≤ p ^ 8 := pow_le_pow_right₀ hp1 (by norm_num)
  -- `a³ ≤ 6 b`
  have h1 : a ^ 3 ≤ 6 * b := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (a ^ 3) ^ 2 = (a ^ 2) ^ 3 := by ring
      _ = L ^ 3 := by rw [ha2]
      _ ≤ 27 * n := hc
      _ ≤ (6 * b) ^ 2 := by rw [mul_pow, hb2]; linarith
  have h2 : L ^ 2 / n ≤ 6 * (a / b) := by
    rw [← ha2, ← hb2, div_le_iff₀ (by positivity)]
    have : 6 * (a / b) * b ^ 2 = a * (6 * b) := by field_simp
    rw [this]
    calc (a ^ 2) ^ 2 = a * a ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hr2 : radius A n ^ 2 = p ^ 4 / n := by
    unfold radius; rw [← hb, ← hp, div_pow, hb2]; ring
  have t1 : b * radius A n ^ 2 ≤ p ^ 8 * (a / b) := by
    have e2 : b * radius A n ^ 2 = p ^ 4 * (1 / b) := by rw [hr2, ← hb2]; field_simp
    rw [e2]
    have : 1 / b ≤ a / b := div_le_div_of_nonneg_right ha1 hb0.le
    exact mul_le_mul p48 this (by positivity) (by positivity)
  have t2 : level A n * radius A n ≤ 2 * p ^ 8 * (a / b) := by
    have e2 : level A n = p * (√2 * a) := by unfold level; rw [← hp, ← hLd, Real.sqrt_mul (by norm_num)]
    have h3 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have e3 : level A n * radius A n = √2 * (p ^ 3 * (a / b)) := by rw [e2]; unfold radius; rw [← hb, ← hp]; ring
    rw [e3]
    calc √2 * (p ^ 3 * (a / b)) ≤ 2 * (p ^ 8 * (a / b)) := by gcongr
      _ = _ := by ring
  have e4 : level A n ^ 4 = 4 * p ^ 4 * L ^ 2 := by
    calc level A n ^ 4 = (level A n ^ 2) ^ 2 := by ring
      _ = _ := by rw [e1]; ring
  have t3 : level A n ^ 4 * ϱ ^ 2 ≤ 24 * p ^ 8 * (a / b) + 4 * p ^ 8 * (L ^ 2 * ς ^ 2) := by
    rw [hϱ, hr2, e4]
    calc 4 * p ^ 4 * L ^ 2 * (p ^ 4 / n + ς ^ 2) = 4 * p ^ 8 * (L ^ 2 / n) + 4 * p ^ 4 * (L ^ 2 * ς ^ 2) := by ring
      _ ≤ 4 * p ^ 8 * (6 * (a / b)) + 4 * p ^ 8 * (L ^ 2 * ς ^ 2) := by gcongr
      _ = _ := by ring
  have q1 : 0 ≤ p ^ 8 * (a / b) := by positivity
  have q2 : 0 ≤ p ^ 8 * (L ^ 2 * ς ^ 2) := by positivity
  calc _ ≤ p ^ 8 * (a / b) + 2 * p ^ 8 * (a / b) + (24 * p ^ 8 * (a / b) + 4 * p ^ 8 * (L ^ 2 * ς ^ 2)) :=
        add_le_add (add_le_add t1 t2) t3
    _ ≤ _ := by linarith

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {f : Z → ℝ} {A c₀ : ℝ}

theorem bound_pos (hf : Measurable f) (hA : ∀ z, |f z| ≤ A) (hc : 0 < c₀) (hv : c₀ ≤ ∫ z, f z ^ 2 ∂P) : 0 < A := by
  have h1 := integral_sq_le (P := P) ⟨hf, A, hA⟩ hA
  have : Nonempty Z := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact (IsProbabilityMeasure.ne_zero P) (Measure.eq_zero_of_isEmpty P)
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have h2 : 0 ≤ A := (abs_nonneg _).trans (hA z)
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3] at h1; norm_num at h1; linarith
  · exact h3

/-- **The leave-one-out hypotheses hold** for sums of independent bounded centred terms. -/
theorem leaveOneOut [Nonempty ι] (hf : Measurable f) (hA : ∀ z, |f z| ≤ A) (h0 : ∫ z, f z ∂P = 0) (hc : 0 < c₀)
    (hv : c₀ ≤ ∫ z, f z ^ 2 ∂P) :
    LeaveOneOut (ι := ι) P (fun i x => f (x i)) (total f) (totalWithout f)
      {x | |total f x| ≤ level A (Fintype.card ι)} A c₀ (radius A (Fintype.card ι)) := by
  have hA0 := bound_pos hf hA hc hv
  have bf : BM f := ⟨hf, A, hA⟩
  have hn := card_real_pos (ι := ι)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  obtain ⟨hr, hℓ, k1, k2, k3, k4, hL⟩ := level_facts hA0 hn1
  have hS := secondMoment_total (ι := ι) (P := P) bf h0
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  refine
    { c₀_pos := hc
      r_pos := hr
      meas_J := fun i => hf.comp (measurable_pi_apply i)
      abs_J_le := fun i x => hA _
      centered := fun i x => by simpa using h0
      F_eq := fun x => rfl
      bm_F' := bm_totalWithout bf
      F'_free := fun i x z => by unfold totalWithout; rw [sum_erase_update]
      s2_ge := by rw [hS]; exact hv
      s2_le := by rw [hS]; exact integral_sq_le bf hA
      kernel := ?_
      meas_G := measurableSet_le (bm_total bf).1.abs measurable_const
      bad := ?_
      close := fun x _ i => ?_ }
  · have e1 : ∀ x : ι → Z, steinKernel (fun i x => f (x i)) (total f) (totalWithout f) x = meanSquare f x := fun x => by
      unfold steinKernel meanSquare
      simp only [total_sub]
      rw [Finset.sum_congr rfl fun i _ => (by ring : f (x i) * (f (x i) / √(Fintype.card ι : ℝ)) = f (x i) ^ 2 / √(Fintype.card ι : ℝ)),
        ← Finset.sum_div, div_div, Real.mul_self_sqrt hn.le]
    simp only [e1]
    rw [hS]
    refine integral_abs_le_of_sq _ ((bm_meanSquare bf).sub (BM.const _)) hr ((integral_meanSquare_sub_sq_le bf hA).trans ?_)
    calc A ^ 4 / (Fintype.card ι : ℝ) = (A ^ 2 / √(Fintype.card ι : ℝ)) ^ 2 := by rw [div_pow, Real.sq_sqrt hn.le]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) k2 2
  · have h1 := total_tail (ι := ι) (P := P) hf hA0 hA h0 (zero_le_one.trans hℓ)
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
  · rw [total_sub, abs_div, abs_of_pos hsn]
    exact (div_le_div_of_nonneg_right (hA _) hsn.le).trans k3

/-- **The hypotheses on the variance estimator hold** for the mean of the squares plus an independent centred
error `ξ` with variance at most `ς²`. -/
theorem varianceEstimate [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hf : Measurable f) (hA : ∀ z, |f z| ≤ A) (h0 : ∫ z, f z ∂P = 0) (hc : 0 < c₀) (hv : c₀ ≤ ∫ z, f z ^ 2 ∂P)
    {ξ : Ω → ℝ} (hξ : BM ξ) (hξ0 : ∫ ω, ξ ω ∂Q = 0) {ς : ℝ} (hξ2 : ∫ ω, ξ ω ^ 2 ∂Q ≤ ς ^ 2) :
    VarianceEstimate (ι := ι) P Q (total f) {x | |total f x| ≤ level A (Fintype.card ι)}
      (fun x ω => meanSquare f x + ξ ω) (fun i x ω => meanSquareWithout f i x + ξ ω) (meanSquare f) (meanSquareWithout f)
      (radius A (Fintype.card ι)) √(radius A (Fintype.card ι) ^ 2 + ς ^ 2) (level A (Fintype.card ι)) := by
  have hA0 := bound_pos hf hA hc hv
  have bf : BM f := ⟨hf, A, hA⟩
  have hn := card_real_pos (ι := ι)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  obtain ⟨hr, hℓ, k1, k2, k3, k4, hL⟩ := level_facts hA0 hn1
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  have hsum : 0 ≤ radius A (Fintype.card ι) ^ 2 + ς ^ 2 := by positivity
  have hrς : radius A (Fintype.card ι) ≤ √(radius A (Fintype.card ι) ^ 2 + ς ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hsq : A ^ 4 / (Fintype.card ι : ℝ) ≤ radius A (Fintype.card ι) ^ 2 := by
    calc A ^ 4 / (Fintype.card ι : ℝ) = (A ^ 2 / √(Fintype.card ι : ℝ)) ^ 2 := by rw [div_pow, Real.sq_sqrt hn.le]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) k2 2
  exact
    { bm_v := ((bm_meanSquare bf).comp measurable_fst).add (hξ.comp measurable_snd)
      bm_v' := fun i => ((bm_meanSquareWithout bf i).comp measurable_fst).add (hξ.comp measurable_snd)
      v'_free := fun i x z ω => by
        unfold meanSquareWithout; rw [sum_erase_update (fun z => f z ^ 2)]
      mean := fun x => by
        rw [integral_add (integrable_const _) hξ.integrable, hξ0, integral_const, probReal_univ, one_smul, add_zero]
      mean' := fun i x => by
        rw [integral_add (integrable_const _) hξ.integrable, hξ0, integral_const, probReal_univ, one_smul, add_zero]
      mse := by
        rw [secondMoment_total bf h0]; exact (integral_meanSquare_sub_sq_le bf hA).trans hsq
      F_le := fun x hx => hx
      stable := fun x _ => by
        simp only [meanSquare_sub]
        calc ∑ i, (f (x i) ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ≤ ∑ _i : ι, A ^ 4 / (Fintype.card ι : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [div_pow]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              calc (f (x i) ^ 2) ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq_bound hA _) 2
                _ = A ^ 4 := by ring
          _ = A ^ 4 / (Fintype.card ι : ℝ) := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp
          _ ≤ _ := hsq
      noise := fun x _ => by
        rw [Real.sq_sqrt hsum]
        simp only [add_sub_cancel_left]
        exact hξ2.trans (le_add_of_nonneg_left (sq_nonneg _))
      noise_stable := fun x _ => by
        rw [Real.sq_sqrt hsum]
        have e1 : ∀ i ω, (meanSquare f x + ξ ω - (meanSquareWithout f i x + ξ ω) - (meanSquare f x - meanSquareWithout f i x)) ^ 2 = 0 :=
          fun i ω => by ring
        simp only [e1, integral_zero, Finset.sum_const_zero]
        exact hsum
      r_le := hrς
      one_le := hℓ
      log_le := by
        have h1 : 1 / √(radius A (Fintype.card ι) ^ 2 + ς ^ 2) ≤ √(Fintype.card ι : ℝ) := by
          rw [div_le_iff₀ (hr.trans_le hrς)]
          have h2 := mul_le_mul_of_nonneg_left (k1.trans hrς) hsn.le
          rwa [mul_one_div_cancel hsn.ne'] at h2
        calc Real.log (1 / √(radius A (Fintype.card ι) ^ 2 + ς ^ 2)) ≤ Real.log √(Fintype.card ι : ℝ) :=
              Real.log_le_log (one_div_pos.mpr (hr.trans_le hrς)) h1
          _ = Real.log (Fintype.card ι) / 2 := Real.log_sqrt hn.le
          _ ≤ level A (Fintype.card ι) ^ 2 := by rw [k4]; nlinarith [sq_nonneg A] }

end

universe u₁ u₂ u₃

/-- **Normal approximation of a normalised sum of independent bounded terms with rate `n^{-1/2}`**,
as an instance of the general theorem. -/
theorem independent_normal_approximation (A c₀ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) [Fintype ι] [Nonempty ι] [MeasurableSpace Z] (P : Measure Z)
      [IsProbabilityMeasure P] (f : Z → ℝ), Measurable f → (∀ z, |f z| ≤ A) → ∫ z, f z ∂P = 0 →
      c₀ ≤ ∫ z, f z ^ 2 ∂P →
      ∀ t : ℝ, |(Measure.pi fun _ : ι => P).real {x | (∑ i, f (x i)) / √(Fintype.card ι) / √(∫ z, f z ^ 2 ∂P) ≤ t}
          - (gaussianReal 0 1).real (Set.Iic t)| ≤ C / √(Fintype.card ι) := by
  obtain ⟨C, hC, h⟩ := normal_approximation.{u₁, u₂} A c₀
  refine ⟨C * (|1 + A| ^ 4 + |1 + A| ^ 2), by positivity, ?_⟩
  intro ι Z _ _ _ P _ f hf hA h0 hv t
  classical
  have hA0 := bound_pos hf hA hc hv
  have hn := card_real_pos (ι := ι)
  have h1 := h ι Z P _ _ _ _ _ (leaveOneOut (ι := ι) hf hA h0 hc hv) t
  rw [secondMoment_total ⟨hf, A, hA⟩ h0] at h1
  refine h1.trans (le_of_eq ?_)
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  have e1 : √(Fintype.card ι : ℝ) * radius A (Fintype.card ι) ^ 2 = (1 + A) ^ 4 / √(Fintype.card ι : ℝ) := by
    unfold radius
    field_simp
  rw [e1, abs_of_pos (by linarith : (0 : ℝ) < 1 + A)]
  unfold radius
  ring

/-- **Coverage of the interval with an estimated variance**, for sums of independent bounded terms, as an
instance of the general theorem: the variance estimate is the mean of the squares plus an independent centred
error `ξ` with variance at most `ς²`; `ξ = 0` and `ς = 0` is the textbook interval. -/
theorem independent_coverage (A c₀ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) (Ω : Type u₃) [Fintype ι] [Nonempty ι] [MeasurableSpace Z] [MeasurableSpace Ω]
      (P : Measure Z) [IsProbabilityMeasure P] (Q : Measure Ω) [IsProbabilityMeasure Q] (f : Z → ℝ) (ξ : Ω → ℝ) (ς : ℝ),
      Measurable f → (∀ z, |f z| ≤ A) → ∫ z, f z ∂P = 0 → c₀ ≤ ∫ z, f z ^ 2 ∂P →
      BM ξ → ∫ ω, ξ ω ∂Q = 0 → ∫ ω, ξ ω ^ 2 ∂Q ≤ ς ^ 2 →
      ∀ z α : ℝ, IsTwoSided z α →
        |((Measure.pi fun _ : ι => P).prod Q).real
            {q | |(∑ i, f (q.1 i)) / √(Fintype.card ι)| ≤ z * √((∑ i, f (q.1 i) ^ 2) / Fintype.card ι + ξ q.2)} - (1 - α)|
          ≤ C * (√(1 + Real.log (Fintype.card ι)) / √(Fintype.card ι) + (1 + Real.log (Fintype.card ι)) ^ 2 * ς ^ 2) := by
  obtain ⟨C, hC, h⟩ := studentized_coverage.{u₁, u₂, u₃} A c₀
  refine ⟨C * (31 * |1 + A| ^ 8), by positivity, ?_⟩
  intro ι Z Ω _ _ _ _ P _ Q _ f ξ ς hf hA h0 hv hξ hξ0 hξ2 z α hz
  classical
  have hA0 := bound_pos hf hA hc hv
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have h1 := h ι Z Ω P Q _ _ _ _ _ _ _ _ _ _ _ (leaveOneOut (ι := ι) hf hA h0 hc hv)
    (varianceEstimate hf hA h0 hc hv hξ hξ0 hξ2) z α hz
  refine h1.trans ?_
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + A), mul_assoc C]
  exact mul_le_mul_of_nonneg_left (error_le hA0 hn1 (Real.sq_sqrt (by positivity))) hC

end CVNet.AnyLearner.IndependentTerms
