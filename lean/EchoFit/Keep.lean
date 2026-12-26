import EchoFit.DataTame
/-! # Two folds only: the covariance of a pair of folds -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Covariance of the centred loss sums of two folds. -/
noncomputable def foldCov (A : CVNet.CVArray Z K b) (P : Measure Z) (k q : Fin K) : ℝ :=
  ∫ x, (∑ i, A.J P x (k, i) ∅) * (∑ j, A.J P x (q, j) ∅) ∂CVNet.sampleLaw K b P

theorem foldCov_comm (A : CVNet.CVArray Z K b) (P : Measure Z) (k q : Fin K) : foldCov A P k q = foldCov A P q k := by
  unfold foldCov
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- The cross-fold part of the variance is the sum of the covariances of the pairs. -/
theorem Cn_eq_foldCov (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) :
    A.Cn P = (∑ k, ∑ q, if k = q then 0 else foldCov A P k q) / ((K : ℝ) * b) := by
  have hbm : ∀ (k q : Fin K) (i j : Fin b), Integrable (fun x => A.J P x (k, i) ∅ * A.J P x (q, j) ∅)
      (CVNet.sampleLaw K b P) := fun k q i j => ((A.bm_J P hM (k, i) ∅).mul (A.bm_J P hM (q, j) ∅)).integrable
  have h1 : ∀ k q : Fin K, foldCov A P k q
      = ∑ i, ∑ j, ∫ x, A.J P x (k, i) ∅ * A.J P x (q, j) ∅ ∂CVNet.sampleLaw K b P := by
    intro k q
    unfold foldCov
    simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hbm k q i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hbm k q i j
  rw [A.Cn_eq P hM]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hkq : k = q
  · simp [hkq]
  · simp only [hkq, ite_false]
    rw [h1 k q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (A.integral_J_mul_diff P hM (p := (k, i)) (q := (q, j)) hkq).symm

/-- When all pairs contribute the same amount, the cross-fold part is `K (K - 1)` times the covariance of one pair. -/
theorem Cn_of_equalPairs (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hE : EqualPairs A P) {k q : Fin K} (hkq : k ≠ q) :
    A.Cn P = (K : ℝ) * ((K : ℝ) - 1) * foldCov A P k q / ((K : ℝ) * b) := by
  rw [Cn_eq_foldCov A P hM]
  congr 1
  have h1 : ∀ m m' : Fin K, (if m = m' then (0 : ℝ) else foldCov A P m m')
      = foldCov A P k q - if m = m' then foldCov A P k q else 0 := by
    intro m m'
    by_cases h : m = m'
    · simp [h]
    · simp only [h, ite_false, sub_zero]; exact hE m m' k q h hkq
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- A sum over the ordered pairs of different folds of a quantity that vanishes outside the pair `{k, q}`. -/
theorem sum_pair_only {k q : Fin K} (hkq : k ≠ q) (F : Fin K → Fin K → ℝ)
    (h0 : ∀ m m', ¬(m = k ∨ m = q) ∨ ¬(m' = k ∨ m' = q) → F m m' = 0) :
    (∑ m, ∑ m', if m = m' then 0 else F m m') = F k q + F q k := by
  have e : ∀ m m' : Fin K, (if m = m' then 0 else F m m')
      = (if m = k then (if m' = q then F k q else 0) else 0) + (if m = q then (if m' = k then F q k else 0) else 0) := by
    intro m m'
    by_cases h1 : m = k
    · subst h1
      by_cases h2 : m' = m
      · subst h2; simp [hkq]
      · by_cases h3 : m' = q
        · subst h3; simp [hkq]
        · simp [h3, hkq, Ne.symm h2, h0 m m' (Or.inr (by tauto))]
    · by_cases h2 : m = q
      · subst h2
        by_cases h3 : m' = m
        · subst h3; simp [h1]
        · by_cases h4 : m' = k
          · subst h4; simp [h1]
          · simp [h4, h1, Ne.symm h3, h0 m m' (Or.inr (by tauto))]
      · simp [h1, h2, h0 m m' (Or.inl (by tauto))]
  simp only [e, Finset.sum_add_distrib]
  simp

section Keep
variable (A : CVNet.CVArray Z K b)

/-- The learner that keeps the losses of the folds `k` and `q` and replaces all other losses by zero. -/
def keep (k q : Fin K) : CVNet.CVArray Z K b where
  φ := fun x m B ζ => if m = k ∨ m = q then A.φ x m B ζ else 0
  reads := fun m B B' x x' hB hx => by rw [A.reads m B B' x x' hB hx]
  meas := fun m B => by
    by_cases h : m = k ∨ m = q
    · simp only [h, ite_true]; exact A.meas m B
    · simp only [h, ite_false]; exact measurable_const

variable {A} {k q : Fin K}

theorem keep_loss {p : CVNet.Pt K b} (h : p.1 = k ∨ p.1 = q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (keep A k q).loss x p B = A.loss x p B := by
  show (if p.1 = k ∨ p.1 = q then A.φ x p.1 B (x p) else 0) = _
  simp only [h, ite_true]; rfl

theorem keep_loss_zero {p : CVNet.Pt K b} (h : ¬(p.1 = k ∨ p.1 = q)) (x : CVNet.Pt K b → Z)
    (B : Finset (CVNet.Pt K b)) : (keep A k q).loss x p B = 0 := by
  show (if p.1 = k ∨ p.1 = q then A.φ x p.1 B (x p) else 0) = _
  simp only [h, ite_false]

theorem keep_J (P : Measure Z) {p : CVNet.Pt K b} (h : p.1 = k ∨ p.1 = q) (x : CVNet.Pt K b → Z)
    (B : Finset (CVNet.Pt K b)) : (keep A k q).J P x p B = A.J P x p B := by
  unfold CVNet.CVArray.J
  rw [keep_loss h]
  congr 1
  unfold CVNet.CVArray.risk
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  show (if p.1 = k ∨ p.1 = q then A.φ x p.1 B ζ else 0) = _
  simp only [h, ite_true]

theorem keep_J_zero (P : Measure Z) {p : CVNet.Pt K b} (h : ¬(p.1 = k ∨ p.1 = q)) (x : CVNet.Pt K b → Z)
    (B : Finset (CVNet.Pt K b)) : (keep A k q).J P x p B = 0 := by
  unfold CVNet.CVArray.J
  rw [keep_loss_zero h]
  have e : (keep A k q).risk P x p.1 B = 0 := by
    unfold CVNet.CVArray.risk
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)).trans (integral_zero Z ℝ)
    show (if p.1 = k ∨ p.1 = q then A.φ x p.1 B ζ else 0) = 0
    simp only [h, ite_false]
  rw [e, sub_zero]

/-- The cross-fold part of the variance for the two kept folds. -/
theorem keep_Cn (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
    (hkq : k ≠ q) : (keep A k q).Cn P = 2 * foldCov A P k q / ((K : ℝ) * b) := by
  have hM' : ∀ x m B ζ, |(keep A k q).φ x m B ζ| ≤ M := by
    intro x m B ζ
    show |if m = k ∨ m = q then A.φ x m B ζ else 0| ≤ M
    split_ifs
    · exact hM x m B ζ
    · simpa using hM0
  rw [Cn_eq_foldCov _ P hM', sum_pair_only hkq]
  · have e : ∀ m m' : Fin K, (m = k ∨ m = q) → (m' = k ∨ m' = q) → foldCov (keep A k q) P m m' = foldCov A P m m' := by
      intro m m' h h'
      unfold foldCov
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show (∑ i, (keep A k q).J P x (m, i) ∅) * (∑ j, (keep A k q).J P x (m', j) ∅) = _
      rw [Finset.sum_congr rfl fun i _ => keep_J (p := (m, i)) P h x ∅,
        Finset.sum_congr rfl fun i _ => keep_J (p := (m', i)) P h' x ∅]
    rw [e k q (Or.inl rfl) (Or.inr rfl), e q k (Or.inr rfl) (Or.inl rfl), foldCov_comm A P q k]
    ring
  · intro m m' h
    unfold foldCov
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_zero _ ℝ)
    show (∑ i, (keep A k q).J P x (m, i) ∅) * (∑ j, (keep A k q).J P x (m', j) ∅) = 0
    rcases h with h | h
    · rw [Finset.sum_eq_zero fun i _ => keep_J_zero (p := (m, i)) P h x ∅, zero_mul]
    · rw [Finset.sum_eq_zero fun i _ => keep_J_zero (p := (m', i)) P h x ∅, mul_zero]

/-- The kept learner has bounded deletion tables. -/
def keepTables {P : Measure Z} {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ) (h0 : 0 ≤ A₀) (k q : Fin K) :
    (keep A k q).DeletionTables P A₀ ((keep A k q).s2 P) Cω ℓ where
  good := T.good
  measurable_good := T.measurable_good
  bdd := fun x m B ζ => by
    show |if m = k ∨ m = q then A.φ x m B ζ else 0| ≤ A₀
    split_ifs
    · exact T.bdd x m B ζ
    · simpa using h0
  prob := T.prob
  entry := fun x hx p j B h hB => by
    by_cases hp : p.1 = k ∨ p.1 = q
    · rw [keep_loss hp, keep_loss hp]; exact T.entry x hx p j B h hB
    · rw [keep_loss_zero hp, keep_loss_zero hp, sub_zero, abs_zero]
      exact div_nonneg (by linarith [T.one_le]) (Real.sqrt_nonneg _)
  first := fun x hx m c => by
    by_cases hm : m = k ∨ m = q
    · have e : ∀ i B, (keep A k q).loss x (m, i) B = A.loss x (m, i) B := fun i B => keep_loss (p := (m, i)) hm x B
      simp only [e]; exact T.first x hx m c
    · have e : ∀ i B, (keep A k q).loss x (m, i) B = 0 := fun i B => keep_loss_zero (p := (m, i)) hm x B
      simp only [e, sub_self, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  second := fun x hx m c => by
    by_cases hm : m = k ∨ m = q
    · have e : ∀ i B, (keep A k q).loss x (m, i) B = A.loss x (m, i) B := fun i B => keep_loss (p := (m, i)) hm x B
      simp only [CVNet.CVArray.del2, e]; exact T.second x hx m c
    · have e : ∀ i B, (keep A k q).loss x (m, i) B = 0 := fun i B => keep_loss_zero (p := (m, i)) hm x B
      simp only [CVNet.CVArray.del2, e, sub_self, add_zero, mul_zero, Finset.sum_const_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  one_le := T.one_le
  log_le := T.log_le
  nondeg := le_rfl

end Keep

end EchoFit
