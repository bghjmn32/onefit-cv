import CVNet.AnyLearner.Main
import CVNet.AnyLearner.OfPointwise
import CVNet.Nondeg.Hajek
/-! # The interface is satisfied by a learner that learns

The learner predicts a binary label by the mean of the training labels (one gradient step from zero on
the squared loss) and is evaluated by the squared error. All conditions of the interface are verified,
the variance bound included, for every number of folds and every fold size; `ℓ` is of order `√log n`. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

namespace MeanPredictor

/-- A binary label read as a number. -/
def lab (y : Bool) : ℝ := if y then 1 else 0

theorem lab_nonneg (y : Bool) : 0 ≤ lab y := by cases y <;> simp [lab]
theorem lab_le_one (y : Bool) : lab y ≤ 1 := by cases y <;> simp [lab]
theorem abs_lab_le (y : Bool) : |lab y| ≤ 1 := abs_le.mpr ⟨by linarith [lab_nonneg y], lab_le_one y⟩
theorem bm_lab : BM lab := ⟨Measurable.of_discrete, 1, abs_lab_le⟩

/-- Law of a label: `1` with probability `1/4`. -/
noncomputable def coin : Measure Bool :=
  ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem integral_coin (f : Bool → ℝ) : ∫ y, f y ∂coin = f true / 4 + 3 * f false / 4 := by
  have h1 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac true) :=
    (Integrable.of_finite : Integrable f (Measure.dirac true)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (3 / 4) • Measure.dirac false) :=
    (Integrable.of_finite : Integrable f (Measure.dirac false)).smul_measure ENNReal.ofReal_ne_top
  rw [coin, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  ring

variable {K b : ℕ}

/-- The fitted parameter of fold `k` without the points of `B`: one gradient step from zero on the
squared loss, `∑ y_p / L` over the training points that remain, `L = (K - 1) b`. -/
noncomputable def fit (x : Pt K b → Bool) (k : Fin K) (B : Finset (Pt K b)) : ℝ :=
  (∑ p ∈ univ.filter (fun p : Pt K b => p.1 ≠ k ∧ p ∉ B), lab (x p)) / (((K : ℝ) - 1) * b)

/-- `K`-fold cross-validation of the mean predictor under the squared error. -/
noncomputable def meanPredictor (K b : ℕ) : CVArray Bool K b where
  φ x k B y := (lab y - fit x k B) ^ 2
  reads k B B' x x' hB hx := by
    funext y
    have h : fit x k B = fit x' k B' := by
      unfold fit
      congr 1
      have e : univ.filter (fun p : Pt K b => p.1 ≠ k ∧ p ∉ B) = univ.filter (fun p : Pt K b => p.1 ≠ k ∧ p ∉ B') := by
        refine Finset.filter_congr fun p _ => ?_
        constructor
        · exact fun hp => ⟨hp.1, fun hq => hp.2 ((hB p hp.1).mpr hq)⟩
        · exact fun hp => ⟨hp.1, fun hq => hp.2 ((hB p hp.1).mp hq)⟩
      rw [← e]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [hx p hp.1 hp.2]
    simp only [h]
  meas k B := by
    refine ((bm_lab.1.comp measurable_snd).sub ?_).pow_const 2
    refine (Finset.measurable_sum _ fun p _ => ?_).div_const _
    exact bm_lab.1.comp ((measurable_pi_apply p).comp measurable_fst)

theorem train_pos (hK : 2 ≤ K) (hb : 2 ≤ b) : 0 < ((K : ℝ) - 1) * b := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

theorem sum_train (k : Fin K) (c : ℝ) :
    ∑ _p ∈ univ.filter (fun p : Pt K b => p.1 ≠ k), c = ((K : ℝ) - 1) * b * c := by
  rw [Finset.sum_filter, NormalApprox.sum_fst (fun l => if l ≠ k then c else 0), ← Finset.sum_filter,
    Finset.sum_const, Finset.filter_ne' univ k, Finset.card_erase_of_mem (mem_univ k), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos k)]
  push_cast; ring

theorem fit_mem (x : Pt K b → Bool) (k : Fin K) (B : Finset (Pt K b)) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    0 ≤ fit x k B ∧ fit x k B ≤ 1 := by
  have hL := train_pos hK hb
  refine ⟨div_nonneg (Finset.sum_nonneg fun p _ => lab_nonneg _) hL.le, (div_le_one hL).mpr ?_⟩
  calc _ ≤ ∑ p ∈ univ.filter (fun p : Pt K b => p.1 ≠ k ∧ p ∉ B), (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => lab_le_one _
    _ ≤ ∑ p ∈ univ.filter (fun p : Pt K b => p.1 ≠ k), (1 : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => zero_le_one
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.1
    _ = _ := by rw [sum_train, mul_one]

/-- Deleting `j` lowers the fitted mean by `y_j / L`. -/
theorem fit_insert (x : Pt K b → Bool) (k : Fin K) (B : Finset (Pt K b)) {j : Pt K b} (hj : j.1 ≠ k) (hB : j ∉ B) :
    fit x k (insert j B) = fit x k B - lab (x j) / (((K : ℝ) - 1) * b) := by
  unfold fit
  rw [← sub_div]
  congr 1
  have e : univ.filter (fun p : Pt K b => p.1 ≠ k ∧ p ∉ insert j B)
      = (univ.filter (fun p : Pt K b => p.1 ≠ k ∧ p ∉ B)).erase j := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or, mem_erase]
    tauto
  rw [e, Finset.sum_erase_eq_sub]
  simp [hj, hB]

theorem abs_loss_diff_le (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Bool) (p j : Pt K b) (B : Finset (Pt K b)) (hpj : p.1 ≠ j.1) :
    |(meanPredictor K b).loss x p B - (meanPredictor K b).loss x p (insert j B)| ≤ 8 / ((K : ℝ) * b) := by
  have hL := train_pos hK hb
  have hn := four_le_size hK hb
  by_cases hB : j ∈ B
  · rw [Finset.insert_eq_of_mem hB, sub_self, abs_zero]; positivity
  have h1 := fit_mem x p.1 B hK hb
  have h2 := fit_mem x p.1 (insert j B) hK hb
  have h3 : (meanPredictor K b).loss x p B - (meanPredictor K b).loss x p (insert j B)
      = (fit x p.1 (insert j B) - fit x p.1 B) * (2 * lab (x p) - fit x p.1 B - fit x p.1 (insert j B)) := by
    show (lab (x p) - fit x p.1 B) ^ 2 - (lab (x p) - fit x p.1 (insert j B)) ^ 2 = _
    ring
  have h4 : |fit x p.1 (insert j B) - fit x p.1 B| ≤ 1 / (((K : ℝ) - 1) * b) := by
    rw [fit_insert x p.1 B (Ne.symm hpj) hB, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (abs_lab_le _) hL.le
  have h5 : |2 * lab (x p) - fit x p.1 B - fit x p.1 (insert j B)| ≤ 2 := by
    have := lab_nonneg (x p); have := lab_le_one (x p)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [h3, abs_mul]
  refine (mul_le_mul h4 h5 (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hL (by linarith)]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (K : ℝ) - 2) hb0]

theorem abs_del2_le (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Bool) (p q r : Pt K b) (hq : q.1 ≠ p.1) (hr : r.1 ≠ p.1)
    (hrq : r ≠ q) : |(meanPredictor K b).del2 x p q r| ≤ 8 / ((K : ℝ) * b) ^ 2 := by
  have hL := train_pos hK hb
  have hn := four_le_size hK hb
  have e1 : fit x p.1 {q} = fit x p.1 ∅ - lab (x q) / (((K : ℝ) - 1) * b) := fit_insert x p.1 ∅ hq (by simp)
  have e2 : fit x p.1 {r} = fit x p.1 ∅ - lab (x r) / (((K : ℝ) - 1) * b) := fit_insert x p.1 ∅ hr (by simp)
  have e3 : fit x p.1 {r, q} = fit x p.1 {q} - lab (x r) / (((K : ℝ) - 1) * b) :=
    fit_insert x p.1 {q} hr (by simpa using hrq)
  have h : (meanPredictor K b).del2 x p q r = 2 * (lab (x q) * lab (x r)) / (((K : ℝ) - 1) * b) ^ 2 := by
    show (lab (x p) - fit x p.1 ∅) ^ 2 - (lab (x p) - fit x p.1 {q}) ^ 2 - (lab (x p) - fit x p.1 {r}) ^ 2
      + (lab (x p) - fit x p.1 {r, q}) ^ 2 = _
    rw [e3, e1, e2]
    generalize ((K : ℝ) - 1) * b = L at hL
    field_simp
    ring
  rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (((K : ℝ) - 1) * b) ^ 2), abs_mul, abs_two, abs_mul]
  have h1 : |lab (x q)| * |lab (x r)| ≤ 1 * 1 := mul_le_mul (abs_lab_le _) (abs_lab_le _) (abs_nonneg _) zero_le_one
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have h2 : (K : ℝ) * b ≤ 2 * (((K : ℝ) - 1) * b) := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (K : ℝ) - 2) hb0]
  have h3 : ((K : ℝ) * b) ^ 2 ≤ (2 * (((K : ℝ) - 1) * b)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  calc 2 * (|lab (x q)| * |lab (x r)|) * ((K : ℝ) * b) ^ 2 ≤ 2 * (1 * 1) * (2 * (((K : ℝ) - 1) * b)) ^ 2 := by gcongr
    _ = _ := by ring

theorem abs_phi_le (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Bool) (k : Fin K) (B : Finset (Pt K b)) (y : Bool) :
    |(meanPredictor K b).φ x k B y| ≤ 1 := by
  have h1 := fit_mem x k B hK hb
  show |(lab y - fit x k B) ^ 2| ≤ 1
  rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith [lab_nonneg y, lab_le_one y, h1.1, h1.2]

theorem bm_fit (hK : 2 ≤ K) (hb : 2 ≤ b) (k : Fin K) : BM fun x : Pt K b → Bool => fit x k ∅ :=
  ⟨(Finset.measurable_sum _ fun p _ => bm_lab.1.comp (measurable_pi_apply p)).div_const _, 1, fun x => by
    have h := fit_mem x k ∅ hK hb
    rw [abs_of_nonneg h.1]; exact h.2⟩

/-- The fitted mean is unbiased. -/
theorem integral_fit (hK : 2 ≤ K) (hb : 2 ≤ b) (k : Fin K) : ∫ x, fit x k ∅ ∂sampleLaw K b coin = 1 / 4 := by
  have hL := train_pos hK hb
  unfold fit
  rw [integral_div, integral_finsetSum _ fun p _ => (bm_lab.comp (measurable_pi_apply p)).integrable]
  simp only [integral_eval_sample coin _ bm_lab.1, integral_coin, Finset.notMem_empty, not_false_eq_true, and_true]
  rw [sum_train]
  have h : lab true = 1 ∧ lab false = 0 := by simp [lab]
  rw [h.1, h.2, div_eq_iff hL.ne']
  ring

/-- **The true variance is at least `3/64`, for every fold size.** -/
theorem s2_ge (hK : 2 ≤ K) (hb : 2 ≤ b) : 3 / 64 ≤ (meanPredictor K b).s2 coin := by
  have hbd := abs_phi_le (K := K) (b := b) hK hb
  refine le_trans (le_of_eq ?_) ((meanPredictor K b).s2_ge_varMean coin hbd (by omega) (by omega))
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h : ∀ k : Fin K, (meanPredictor K b).varMean coin k = 3 / 64 := by
    intro k
    have bf := bm_fit hK hb k
    have h1 : ∀ y, (meanPredictor K b).meanLoss coin k y = lab y ^ 2 - lab y / 2 + ∫ x, fit x k ∅ ^ 2 ∂sampleLaw K b coin := by
      intro y
      show ∫ x, (lab y - fit x k ∅) ^ 2 ∂sampleLaw K b coin = _
      have e : ∀ x : Pt K b → Bool, (lab y - fit x k ∅) ^ 2 = (lab y ^ 2 + (-2 * lab y) * fit x k ∅) + fit x k ∅ ^ 2 := by
        intro x; ring
      simp only [e]
      rw [integral_add ((BM.const _).add (bf.const_mul _)).integrable (bf.pow 2).integrable,
        integral_add (BM.const _).integrable (bf.const_mul _).integrable, integral_const_mul, integral_fit hK hb k]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    unfold CVArray.varMean
    simp only [h1, integral_coin]
    have h2 : lab true = 1 ∧ lab false = 0 := by simp [lab]
    rw [h2.1, h2.2]
    ring
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The mean predictor satisfies the interface**, with loss bound `1`, variance bound `3/64`, no
exceptional event, and `ℓ = 8 √log(e n)`. -/
noncomputable def deletionTables (hK : 2 ≤ K) (hb : 2 ≤ b) :
    (meanPredictor K b).DeletionTables coin 1 (3 / 64) 0 (8 * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) :=
  CVArray.DeletionTables.ofPointwise hK hb (by norm_num) (abs_phi_le hK hb)
    (fun x p j B hpj _ => abs_loss_diff_le hK hb x p j B hpj)
    (fun x p q r hq hr hrq => abs_del2_le hK hb x p q r hq hr hrq) (s2_ge hK hb)

/-- **Coverage for the mean predictor.** No assumption is left: for every number of folds there is a
constant such that for every fold size and every level the coverage error of the interval
is at most `C (log(e n))² / √n`. -/
theorem coverage (K : ℕ) (hK : 2 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ z α : ℝ, IsTwoSided z α →
    |(meanPredictor K b).cover coin z - (1 - α)|
      ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 / √((K : ℝ) * b) := by
  obtain ⟨C, hC0, hC⟩ := any_learner_interval.{0} K hK 1 (3 / 64) 0 (by norm_num)
  refine ⟨C * 8 ^ 4, by positivity, ?_⟩
  intro b hb z α hz
  refine (hC Bool coin b (meanPredictor K b) _ hb (deletionTables hK hb) z α hz).trans (le_of_eq ?_)
  have hlog := one_le_log_exp_mul_size hK hb
  have e : √(Real.log (Real.exp 1 * ((K : ℝ) * b))) ^ 4 = Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  rw [mul_pow, e]
  ring

end MeanPredictor

end CVNet
