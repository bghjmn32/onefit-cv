import EchoFit.Keep
import EchoFit.PairRead
/-! # Mean square of the two parts of the variance, read from the data -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}

/-- `f` is close to the mean of `g` when `f` has a small variance and `f - g` is small. -/
theorem sq_sub_mean_le (hf : CVNet.BM f) (hg : CVNet.BM g) :
    ∫ x, (f x - ∫ y, g y ∂μ) ^ 2 ∂μ ≤ 2 * ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ + 2 * ∫ x, (f x - g x) ^ 2 ∂μ := by
  have h1 := CVNet.integral_sq_sub_le_two (μ := μ) hf (CVNet.BM.const (∫ y, f y ∂μ)) (∫ y, g y ∂μ)
  have hfg := hf.sub hg
  have h2 : ((∫ y, f y ∂μ) - ∫ y, g y ∂μ) ^ 2 ≤ ∫ x, (f x - g x) ^ 2 ∂μ := by
    rw [← integral_sub hf.integrable hg.integrable]
    set c := ∫ x, (f x - g x) ∂μ with hc
    have h3 : 0 ≤ ∫ x, (f x - g x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (f x - g x - c) ^ 2 = (f x - g x) ^ 2 - 2 * c * (f x - g x) + c ^ 2 := fun x => by ring
    simp only [e] at h3
    rw [integral_add ((hfg.pow 2).sub (hfg.const_mul (2 * c))).integrable (CVNet.BM.const _).integrable,
      integral_sub (hfg.pow 2).integrable (hfg.const_mul (2 * c)).integrable, integral_const_mul, ← hc] at h3
    simp only [integral_const, probReal_univ, one_smul] at h3
    nlinarith
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

end

namespace DeletionTablesUpTo
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {A₀ c₀ Cω ℓ : ℝ} {m : ℕ}

/-- Larger constants give a weaker interface. -/
def weaken (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) {A₁ C₁ : ℝ} (h1 : A₀ ≤ A₁) (h2 : Cω ≤ C₁) :
    DeletionTablesUpTo A P A₁ c₀ C₁ ℓ m where
  good := T.good
  measurable_good := T.measurable_good
  bdd := fun x k B ζ => (T.bdd x k B ζ).trans h1
  prob := T.prob.trans (div_le_div_of_nonneg_right h2 (by positivity))
  entry := T.entry
  first := T.first
  second := T.second
  one_le := T.one_le
  log_le := T.log_le
  nondeg := T.nondeg

end DeletionTablesUpTo

/-- Constant of the within-fold part. -/
noncomputable def cD (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  2 * (4 * (2 * A₀ ^ 2 + 2 * K) * (12 * A₀ ^ 2 + 6 * K) + 16 * A₀ ^ 4 * Cω) + 2 * (252 * K * A₀ ^ 4)

/-- Constant of the pair part. -/
noncomputable def cQ (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  2 * (16 * (6 + 3 * K) * (24 + 9 * K) + 1024 * A₀ ^ 4 * Cω)
    + 2 * (72 * K * (4 + 16 * A₀ ^ 2 * (1 + K) * Cω) + 144 * A₀ ^ 2 * (4 + 16 * A₀ ^ 2 * (1 + K)) * ((1 + K) * Cω))

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P]
  {A₀ c₀ Cω ℓ : ℝ}

theorem cD_nonneg (hC : 0 ≤ Cω) : 0 ≤ cD K A₀ Cω := by unfold cD; positivity
theorem cQ_nonneg (hC : 0 ≤ Cω) : 0 ≤ cQ K A₀ Cω := by unfold cQ; positivity

/-- The sample variances against the average conditional variance. -/
theorem integral_Dhat_sub_Dn_sq (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) :
    ∫ x, (A.Dhat x - A.Dn P) ^ 2 ∂CVNet.sampleLaw K b P ≤ cD K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hn := CVNet.four_le_size hK hb
  have hA := T.A₀_nonneg hK hb
  have h1 := sq_sub_mean_le (μ := CVNet.sampleLaw K b P) (A.bm_Dhat T.bdd) (A.bm_Dstar P T.bdd)
  rw [A.integral_Dstar P T.bdd] at h1
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left (T.var_Dhat hK hb hC) (by norm_num))
    (mul_le_mul_of_nonneg_left (A.integral_Dhat_sub_Dstar_sq P T.bdd hA hK hb) (by norm_num))).trans ?_)
  have h2 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ T.one_le
  have hn0 : 0 < (K : ℝ) * b := by linarith
  unfold cD
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hn0.le
  have h3 : 0 ≤ 252 * (K : ℝ) * A₀ ^ 4 := by positivity
  nlinarith

/-- The two-sided form read from the deletion table of the two folds, against its mean. -/
theorem integral_Qkeep_sub_Cn_sq (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω)
    (k q : Fin K) :
    ∫ x, (CVNet.Qform (CVNet.center ((keep A k q).delTable x)) - (keep A k q).Cn P) ^ 2 ∂CVNet.sampleLaw K b P
      ≤ cQ K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b) := by
  have T' := keepTables T (T.A₀_nonneg hK hb) k q
  have h1 := sq_sub_mean_le (μ := CVNet.sampleLaw K b P) ((keep A k q).bm_Qcenter T'.bdd) ((keep A k q).bm_QΔ P T'.bdd)
  rw [(keep A k q).Cn_eq_Delta P]
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left (T'.var_Qcenter hK hb hC) (by norm_num))
    (mul_le_mul_of_nonneg_left (T'.integral_Qcenter_sub_sq hK hb hC) (by norm_num))).trans (le_of_eq ?_))
  unfold cQ
  ring

/-- The two-sided form of the deletion table of the two kept folds. -/
theorem Qform_keep (hb : 2 ≤ b) {k q : Fin K} (hkq : k ≠ q) (x : CVNet.Pt K b → Z) :
    CVNet.Qform (CVNet.center ((keep A k q).delTable x))
      = 2 * (((b : ℝ) / ((b : ℝ) - 1)) ^ 2 * twoSided (cross A x k q) (cross A x q k)) / ((K : ℝ) * b) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have key : ∀ m m' : Fin K, (m = k ∨ m = q) → m ≠ m' → ∀ r j : Fin b,
      CVNet.center ((keep A k q).delTable x) (m, r) (m', j) = (b : ℝ) / ((b : ℝ) - 1) * XT (cross A x m m') r j := by
    intro m m' hm hmm r j
    have e : ∀ s : Fin b, (keep A k q).delTable x (m, s) (m', j) = d1 (cross A x m m') ∅ j s := by
      intro s
      show (if m = m' then 0 else (keep A k q).loss x (m, s) ∅ - (keep A k q).loss x (m, s) {(m', j)}) = _
      rw [ite_eq_right hmm, keep_loss (p := (m, s)) hm, keep_loss (p := (m, s)) hm]
      unfold d1
      rw [cross_insert, cross_empty, Finset.map_empty, insert_empty_eq]
    unfold CVNet.center XT
    simp only [e]
    rw [Finset.filter_ne' univ r, Finset.sum_erase_eq_sub (Finset.mem_univ r)]
    field_simp
    ring
  have zero : ∀ m m' : Fin K, ¬(m = k ∨ m = q) → ∀ r j : Fin b,
      CVNet.center ((keep A k q).delTable x) (m, r) (m', j) = 0 := by
    intro m m' hm r j
    have e : ∀ s : Fin b, (keep A k q).delTable x (m, s) (m', j) = 0 := by
      intro s
      show (if m = m' then 0 else (keep A k q).loss x (m, s) ∅ - (keep A k q).loss x (m, s) {(m', j)}) = 0
      rw [keep_loss_zero (p := (m, s)) hm, keep_loss_zero (p := (m, s)) hm, sub_zero, ite_self]
    unfold CVNet.center
    simp only [e, Finset.sum_const_zero, zero_div, sub_zero]
  set S := CVNet.center ((keep A k q).delTable x) with hS
  have h1 : (∑ p : CVNet.Pt K b, ∑ p' : CVNet.Pt K b, if p.1 = p'.1 then 0 else S p p' * S p' p)
      = ∑ m : Fin K, ∑ m' : Fin K, if m = m' then 0 else ∑ r : Fin b, ∑ j : Fin b, S (m, r) (m', j) * S (m', j) (m, r) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    by_cases h : m = m'
    · simp [h]
    · simp only [h, ite_false]
  unfold CVNet.Qform
  rw [h1, sum_pair_only hkq]
  · have e1 : ∑ r : Fin b, ∑ j : Fin b, S (k, r) (q, j) * S (q, j) (k, r)
        = ((b : ℝ) / ((b : ℝ) - 1)) ^ 2 * twoSided (cross A x k q) (cross A x q k) := by
      unfold twoSided
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
      rw [key k q (Or.inl rfl) hkq, key q k (Or.inr rfl) hkq.symm]
      ring
    have e2 : ∑ r : Fin b, ∑ j : Fin b, S (q, r) (k, j) * S (k, j) (q, r)
        = ∑ r : Fin b, ∑ j : Fin b, S (k, r) (q, j) * S (q, j) (k, r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e2, e1]
    ring
  · intro m m' h
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
    rcases h with h | h
    · rw [zero m m' h, zero_mul]
    · rw [zero m' m h, mul_zero]

end

end EchoFit
