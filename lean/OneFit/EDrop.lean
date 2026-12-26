import OneFit.ERounds
/-! # The folds other than `q`

The model of fold `q` is never trained on all points of the other folds, and its scores do not enter the estimate. The procedure
`drop A q` replaces the scores of fold `q` by zero. Its estimate, target, within-fold variance and missing term are multiples of
the corresponding quantities of the `K - 1` folds that are left. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs MeanClose foldCov pairTarget Cn_eq_foldCov)

namespace OneFit

universe u

section Defs
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b) (P : Measure Z) (q : Fin K)

/-- The procedure with the scores of fold `q` replaced by zero. -/
def drop : CVNet.CVArray Z K b where
  φ := fun x m B ζ => if m = q then 0 else A.φ x m B ζ
  reads := fun m B B' x x' hB hx => by rw [A.reads m B B' x x' hB hx]
  meas := fun m B => by
    by_cases h : m = q
    · simp only [h, ite_true]; exact measurable_const
    · simp only [h, ite_false]; exact A.meas m B

/-- Average held-out loss over the folds other than `q`. -/
noncomputable def RhatOff (x : CVNet.Pt K b → Z) : ℝ :=
  (∑ m ∈ univ.erase q, ∑ i : Fin b, A.loss x (m, i) ∅) / (((K : ℝ) - 1) * b)

/-- Average true risk of the models of the folds other than `q`. -/
noncomputable def RbarOff (x : CVNet.Pt K b → Z) : ℝ := (∑ m ∈ univ.erase q, A.risk P x m ∅) / ((K : ℝ) - 1)

/-- Average within-fold sample variance of the folds other than `q`. -/
noncomputable def DhatOff (x : CVNet.Pt K b → Z) : ℝ :=
  (∑ m ∈ univ.erase q, (∑ i : Fin b, (A.loss x (m, i) ∅ - (∑ u : Fin b, A.loss x (m, u) ∅) / b) ^ 2) / ((b : ℝ) - 1))
    / ((K : ℝ) - 1)

/-- True variance of `√((K - 1) b)` times the error of the estimate from the folds other than `q`. -/
noncomputable def s2Off : ℝ :=
  ((K : ℝ) - 1) * b * ∫ x, (RhatOff A q x - RbarOff A P q x) ^ 2 ∂CVNet.sampleLaw K b P

/-- The within-fold part of this variance. -/
noncomputable def DnOff : ℝ := (∑ m ∈ univ.erase q, ∫ x, A.condVar P x m ∅ ∂CVNet.sampleLaw K b P) / ((K : ℝ) - 1)

end Defs

section Drop
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {q : Fin K}

theorem drop_phi {m : Fin K} (h : m ≠ q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) (ζ : Z) :
    (drop A q).φ x m B ζ = A.φ x m B ζ := by
  show (if m = q then 0 else A.φ x m B ζ) = _
  simp only [h, ite_false]

theorem drop_phi_zero (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) (ζ : Z) : (drop A q).φ x q B ζ = 0 := by
  show (if q = q then 0 else A.φ x q B ζ) = _
  simp only [ite_true]

theorem drop_loss {p : CVNet.Pt K b} (h : p.1 ≠ q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (drop A q).loss x p B = A.loss x p B := drop_phi h x B (x p)

theorem drop_loss_zero {p : CVNet.Pt K b} (h : p.1 = q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (drop A q).loss x p B = 0 := by
  unfold CVNet.CVArray.loss
  rw [h]; exact drop_phi_zero x B (x p)

theorem drop_risk (P : Measure Z) {m : Fin K} (h : m ≠ q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (drop A q).risk P x m B = A.risk P x m B := by
  unfold CVNet.CVArray.risk
  exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => drop_phi h x B ζ)

theorem drop_risk_zero (P : Measure Z) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) : (drop A q).risk P x q B = 0 := by
  unfold CVNet.CVArray.risk
  exact (integral_congr_ae (Filter.Eventually.of_forall fun ζ => drop_phi_zero x B ζ)).trans (integral_zero Z ℝ)

theorem drop_condVar (P : Measure Z) {m : Fin K} (h : m ≠ q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (drop A q).condVar P x m B = A.condVar P x m B := by
  unfold CVNet.CVArray.condVar
  rw [drop_risk P h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => by simp only [drop_phi h])

theorem drop_condVar_zero (P : Measure Z) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (drop A q).condVar P x q B = 0 := by
  unfold CVNet.CVArray.condVar
  rw [drop_risk_zero P]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)).trans (integral_zero Z ℝ)
  simp only [drop_phi_zero, sub_zero]; norm_num

theorem drop_J (P : Measure Z) {p : CVNet.Pt K b} (h : p.1 ≠ q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (drop A q).J P x p B = A.J P x p B := by
  unfold CVNet.CVArray.J; rw [drop_loss h, drop_risk P h]

theorem drop_J_zero (P : Measure Z) {p : CVNet.Pt K b} (h : p.1 = q) (x : CVNet.Pt K b → Z) (B : Finset (CVNet.Pt K b)) :
    (drop A q).J P x p B = 0 := by
  unfold CVNet.CVArray.J; rw [drop_loss_zero h, h, drop_risk_zero P, sub_zero]

theorem drop_bdd {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (x : CVNet.Pt K b → Z) (m : Fin K)
    (B : Finset (CVNet.Pt K b)) (ζ : Z) : |(drop A q).φ x m B ζ| ≤ M := by
  by_cases h : m = q
  · rw [h, drop_phi_zero, abs_zero]; exact hM0
  · rw [drop_phi h]; exact hM x m B ζ

/-- The deletion tables of the remaining folds are bounded as before. Only the lower bound for the variance is new. -/
def dropTables {P : Measure Z} {A₀ c₀ c₁ Cω ℓ : ℝ} {m : ℕ} (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (h0 : 0 ≤ A₀) (q : Fin K)
    (hc : c₁ ≤ (drop A q).s2 P) : DeletionTablesUpTo (drop A q) P A₀ c₁ Cω ℓ m where
  good := T.good
  measurable_good := T.measurable_good
  bdd := drop_bdd h0 T.bdd
  prob := T.prob
  entry := fun x hx p j B h hB => by
    by_cases hp : p.1 = q
    · rw [drop_loss_zero hp, drop_loss_zero hp, sub_zero, abs_zero]
      exact div_nonneg (by linarith [T.one_le]) (Real.sqrt_nonneg _)
    · rw [drop_loss hp, drop_loss hp]; exact T.entry x hx p j B h hB
  first := fun x hx k B hB c => by
    by_cases hm : k = q
    · have e : ∀ i B, (drop A q).loss x (k, i) B = 0 := fun i B => drop_loss_zero (p := (k, i)) hm x B
      simp only [e, sub_self, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have e : ∀ i B, (drop A q).loss x (k, i) B = A.loss x (k, i) B := fun i B => drop_loss (p := (k, i)) hm x B
      simp only [e]; exact T.first x hx k B hB c
  second := fun x hx k B hB c => by
    by_cases hm : k = q
    · have e : ∀ i B, (drop A q).loss x (k, i) B = 0 := fun i B => drop_loss_zero (p := (k, i)) hm x B
      simp only [e, sub_self, add_zero, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have e : ∀ i B, (drop A q).loss x (k, i) B = A.loss x (k, i) B := fun i B => drop_loss (p := (k, i)) hm x B
      simp only [e]; exact T.second x hx k B hB c
  one_le := T.one_le
  log_le := T.log_le
  nondeg := hc

/-! ### Conversion of the statistics -/

variable (hK : 2 ≤ K)
include hK

theorem drop_Rhat (hb : 0 < b) (x : CVNet.Pt K b → Z) : (drop A q).Rhat x = ((K : ℝ) - 1) / K * RhatOff A q x := by
  have h1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h2 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h3 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : ∑ p, (drop A q).loss x p ∅ = ∑ m ∈ univ.erase q, ∑ i : Fin b, A.loss x (m, i) ∅ := by
    rw [Fintype.sum_prod_type, ← Finset.sum_erase univ (a := q)
      (Finset.sum_eq_zero fun i _ => drop_loss_zero (p := (q, i)) rfl x ∅)]
    exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun i _ => drop_loss (p := (m, i)) (Finset.ne_of_mem_erase hm) x ∅
  unfold CVNet.CVArray.Rhat RhatOff
  rw [e]; field_simp

theorem drop_Rbar (P : Measure Z) (x : CVNet.Pt K b → Z) : (drop A q).Rbar P x = ((K : ℝ) - 1) / K * RbarOff A P q x := by
  have h1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have e : ∑ m, (drop A q).risk P x m ∅ = ∑ m ∈ univ.erase q, A.risk P x m ∅ := by
    rw [← Finset.sum_erase univ (a := q) (drop_risk_zero P x ∅)]
    exact Finset.sum_congr rfl fun m hm => drop_risk P (Finset.ne_of_mem_erase hm) x ∅
  unfold CVNet.CVArray.Rbar RbarOff
  rw [e]; field_simp

theorem drop_Dhat (x : CVNet.Pt K b → Z) : (drop A q).Dhat x = ((K : ℝ) - 1) / K * DhatOff A q x := by
  have h1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have e : ∑ m : Fin K, (∑ i : Fin b, ((drop A q).loss x (m, i) ∅ - (∑ u : Fin b, (drop A q).loss x (m, u) ∅) / b) ^ 2)
        / ((b : ℝ) - 1)
      = ∑ m ∈ univ.erase q, (∑ i : Fin b, (A.loss x (m, i) ∅ - (∑ u : Fin b, A.loss x (m, u) ∅) / b) ^ 2) / ((b : ℝ) - 1) := by
    rw [← Finset.sum_erase univ (a := q)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have e : ∀ i, (drop A q).loss x (m, i) ∅ = A.loss x (m, i) ∅ := fun i =>
        drop_loss (p := (m, i)) (Finset.ne_of_mem_erase hm) x ∅
      simp only [e]
    · have e : ∀ i, (drop A q).loss x (q, i) ∅ = 0 := fun i => drop_loss_zero (p := (q, i)) rfl x ∅
      simp [e]
  unfold CVNet.CVArray.Dhat DhatOff
  rw [e]; field_simp

theorem drop_Dn (P : Measure Z) : (drop A q).Dn P = ((K : ℝ) - 1) / K * DnOff A P q := by
  have h1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have e : ∑ m, ∫ x, (drop A q).condVar P x m ∅ ∂CVNet.sampleLaw K b P
      = ∑ m ∈ univ.erase q, ∫ x, A.condVar P x m ∅ ∂CVNet.sampleLaw K b P := by
    rw [← Finset.sum_erase univ (a := q) (by simp only [drop_condVar_zero P, integral_zero])]
    exact Finset.sum_congr rfl fun m hm => by simp only [drop_condVar P (Finset.ne_of_mem_erase hm)]
  unfold CVNet.CVArray.Dn DnOff
  rw [e]; field_simp

theorem drop_s2 (hb : 0 < b) (P : Measure Z) : (drop A q).s2 P = ((K : ℝ) - 1) / K * s2Off A P q := by
  have h2 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold CVNet.CVArray.s2 s2Off
  simp only [drop_Rhat hK hb, drop_Rbar hK P, ← mul_sub, mul_pow]
  rw [integral_const_mul]
  field_simp

/-- **The missing term of the remaining folds**: `(K - 2) / K` times the contribution of one pair. -/
theorem drop_Cn (hb : 0 < b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hE : EqualPairs A P) {k : Fin K} (hkq : k ≠ q) :
    (drop A q).Cn P = ((K : ℝ) - 2) / K * pairTarget A P k q := by
  have h2 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h3 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : ∀ m m' : Fin K, (if m = m' then 0 else foldCov (drop A q) P m m')
      = if m = q then 0 else foldCov A P k q - (if m = m' then foldCov A P k q else 0) - (if m' = q then foldCov A P k q else 0) := by
    intro m m'
    by_cases h4 : m = q
    · rw [ite_eq_left h4]
      split_ifs
      · rfl
      · unfold foldCov
        refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_zero _ ℝ)
        show (∑ i, (drop A q).J P x (m, i) ∅) * (∑ j, (drop A q).J P x (m', j) ∅) = 0
        rw [Finset.sum_eq_zero fun i _ => drop_J_zero (p := (m, i)) P h4 x ∅, zero_mul]
    · rw [ite_eq_right h4]
      by_cases h5 : m = m'
      · subst h5; simp [h4]
      · rw [ite_eq_right h5, ite_eq_right h5]
        by_cases h6 : m' = q
        · rw [ite_eq_left h6, sub_zero, sub_self]
          unfold foldCov
          refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_zero _ ℝ)
          show (∑ i, (drop A q).J P x (m, i) ∅) * (∑ j, (drop A q).J P x (m', j) ∅) = 0
          rw [Finset.sum_eq_zero fun i _ => drop_J_zero (p := (m', i)) P h6 x ∅, mul_zero]
        · rw [ite_eq_right h6, sub_zero, sub_zero, show foldCov A P k q = foldCov A P m m' from hE k q m m' hkq h5]
          unfold foldCov
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          show (∑ i, (drop A q).J P x (m, i) ∅) * (∑ j, (drop A q).J P x (m', j) ∅) = _
          rw [Finset.sum_congr rfl fun i _ => drop_J (p := (m, i)) P h4 x ∅,
            Finset.sum_congr rfl fun i _ => drop_J (p := (m', i)) P h6 x ∅]
  have e2 : ∀ m : Fin K, (∑ m' : Fin K, if m = q then 0 else foldCov A P k q - (if m = m' then foldCov A P k q else 0)
        - (if m' = q then foldCov A P k q else 0))
      = ((K : ℝ) - 2) * foldCov A P k q - if m = q then ((K : ℝ) - 2) * foldCov A P k q else 0 := by
    intro m
    by_cases h4 : m = q
    · simp [h4]
    · simp only [h4, ite_false, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  rw [Cn_eq_foldCov _ P (drop_bdd hM0 hM)]
  simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold pairTarget
  field_simp

end Drop

end OneFit
