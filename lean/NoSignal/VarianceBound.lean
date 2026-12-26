import NoSignal.Bound
import NoSignal.Law

/-! # Labels without signal, finite samples: the variance of the error rate -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- each row scaled to unit length (a zero row stays zero) -/
noncomputable def nrm (h : ι → ι → ℝ) (i j : ι) : ℝ := h i j / √(∑ m, h i m ^ 2)

lemma nrm_sq_sum (h : ι → ι → ℝ) (i : ι) (hi : 0 < ∑ m, h i m ^ 2) : ∑ m, nrm h i m ^ 2 = 1 := by
  unfold nrm
  simp_rw [div_pow, Real.sq_sqrt hi.le]
  rw [← sum_div, div_self hi.ne']

lemma nrm_sq_sum_le (h : ι → ι → ℝ) (i : ι) : ∑ m, nrm h i m ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le (sum_nonneg fun m (_ : m ∈ univ) => sq_nonneg (h i m)) with h0 | h0
  · have : ∀ m, nrm h i m = 0 := by
      intro m; unfold nrm; rw [← h0, Real.sqrt_zero, div_zero]
    simp [this]
  · exact (nrm_sq_sum h i h0).le

/-- scaling a row does not change the predictions -/
lemma sgn_lin_nrm (h : ι → ι → ℝ) (i : ι) (s : ι → Bool) :
    sgn (lin (nrm h i) s) = sgn (lin (h i) s) := by
  have e : lin (nrm h i) s = lin (h i) s / √(∑ m, h i m ^ 2) := by
    unfold lin nrm; rw [sum_div]; exact sum_congr rfl fun l _ => by ring
  rw [e]
  rcases eq_or_lt_of_le (sum_nonneg fun m (_ : m ∈ univ) => sq_nonneg (h i m)) with h0 | h0
  · have h1 : ∀ m, h i m = 0 := by
      intro m
      have := (sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg (h i m)).1 h0.symm m (mem_univ m)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have : lin (h i) s = 0 := by unfold lin; simp [h1]
    rw [this, zero_div]
  · have hp : 0 < √(∑ m, h i m ^ 2) := Real.sqrt_pos.2 h0
    unfold sgn
    congr 1
    rcases lt_trichotomy (lin (h i) s) 0 with h2 | h2 | h2
    · rw [sign_neg h2, sign_neg (div_neg_of_neg_of_pos h2 hp)]
    · rw [h2, zero_div]
    · rw [sign_pos h2, sign_pos (div_pos h2 hp)]

/-- cross-validated error rate, a tie counting one half -/
noncomputable def errRate (h : ι → ι → ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i, (1 / 2 - 1 / 2 * (y i * sgn (∑ j, h i j * y j)))) / Fintype.card ι

/-- the factor `A` of the theorem, computed from the normalized weights -/
noncomputable def factorA (h : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, nrm h i j * nrm h j i / √(1 - (∑ m, nrm h i m * nrm h j m) ^ 2)) / Fintype.card ι

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}

lemma errRate_sg (h : ι → ι → ℝ) (s : ι → Bool) [Nonempty ι] :
    errRate h (fun i => sg (s i)) - 1 / 2 =
      -(1 / (2 * Fintype.card ι)) * ∑ i, sg (s i) * pred (nrm h) i s := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    have : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    exact this.ne'
  unfold errRate
  have e : ∀ i, sg (s i) * sgn (∑ j, h i j * sg (s j)) = sg (s i) * pred (nrm h) i s := by
    intro i; unfold pred; rw [sgn_lin_nrm]; rfl
  simp_rw [e]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp
  ring

/-- mean one half and the variance as an average over label vectors -/
lemma variance_errRate [Nonempty ι] {fold : ι → κ} {h : ι → ι → ℝ}
    (hh : ∀ i j, fold i = fold j → h i j = 0) (hy : FairSigns P y) :
    ∫ ω, errRate h (fun i => y i ω) ∂P = 1 / 2 ∧
    4 * Fintype.card ι * variance (fun ω => errRate h (fun i => y i ω)) P =
      avg (fun s => (∑ i, sg (s i) * pred (nrm h) i s) ^ 2) / Fintype.card ι := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hw : ∀ i j, fold i = fold j → nrm h i j = 0 := by
    intro i j hij; unfold nrm; rw [hh i j hij, zero_div]
  have hb := pred_blind hw
  have hmean : ∫ ω, errRate h (fun i => y i ω) ∂P = 1 / 2 := by
    rw [integral_eq_avg hy (errRate h)]
    have e : ∀ s : ι → Bool, errRate h (fun i => sg (s i)) =
        1 / 2 + -(1 / (2 * Fintype.card ι)) * ∑ i, sg (s i) * pred (nrm h) i s := by
      intro s; rw [← errRate_sg]; ring
    simp_rw [e]
    rw [avg_add, avg_const, avg_const_mul, avg_sum]
    have : ∀ i, avg (fun s => sg (s i) * pred (nrm h) i s) = 0 := fun i =>
      avg_sg_mul_eq_zero i _ (hb i i rfl)
    simp [this]
  refine ⟨hmean, ?_⟩
  rw [variance_eq_integral (aemeasurable_of_fairSigns hy (errRate h)), hmean,
    integral_eq_avg hy (fun v => (errRate h v - 1 / 2) ^ 2)]
  simp_rw [errRate_sg, mul_pow]
  rw [avg_const_mul]
  field_simp
  ring

/-- **No signal, finite sample.**  Labels are independent fair signs; the prediction at `i` is the
sign of `∑ j, h i j * y j` with label-free weights vanishing inside folds, ties counting one half.
`G` is any set of rows that are nonzero and have all normalized weights at most `η`. -/
theorem variance_bound [Nonempty ι] (hK : 2 ≤ Fintype.card κ) (fold : ι → κ) (h : ι → ι → ℝ)
    (hh : ∀ i j, fold i = fold j → h i j = 0) (hy : FairSigns P y)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (G : Finset ι)
    (hG : ∀ i ∈ G, 0 < ∑ m, h i m ^ 2 ∧ ∀ l, |nrm h i l| ≤ η) :
    |4 * Fintype.card ι * variance (fun ω => errRate h (fun i => y i ω)) P - 1 -
        2 / Real.pi * factorA h| ≤
      21 * Fintype.card κ * √(#(univ \ G) / Fintype.card ι + η ^ (1 / 4 : ℝ)) := by
  have hw : ∀ i j, fold i = fold j → nrm h i j = 0 := by
    intro i j hij; unfold nrm; rw [hh i j hij, zero_div]
  rw [(variance_errRate hh hy).2]
  exact avg_bound hK hw (nrm_sq_sum_le h) (fun i hi => nrm_sq_sum h i (hG i hi).1) hη hη1
    fun i hi => (hG i hi).2

end NoSignal
