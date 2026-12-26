import CVNet.Unbounded.TruncationError
/-! # The error of the truncation in all statistics -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

namespace Env
variable {A A' : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {N J : ℕ} {R m : ℝ} {Y : (Pt K b → Z) → ℝ}

omit [IsProbabilityMeasure P] in
theorem R_nonneg (E : Env A P N J R Y) : 0 ≤ R :=
  (integral_nonneg fun x => pow_nonneg (zero_le_one.trans (E.one_le x)) J).trans E.momY

theorem inv_sqrt_le (hK : 2 ≤ K) (hb : 2 ≤ b) : (√((K : ℝ) * b))⁻¹ ≤ 1 ∧ 0 ≤ (√((K : ℝ) * b))⁻¹ := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h3 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr (by nlinarith)
  exact ⟨inv_le_one_of_one_le₀ h3, by positivity⟩

theorem abs_W_le (E : Env A P N J R Y) (hK : 2 ≤ K) (hb : 2 ≤ b) (hN : 1 ≤ N) (x : Pt K b → Z) :
    |NormalApprox.W A P x| ≤ 3 * ((K : ℝ) * b) * Y x := by
  obtain ⟨h1, h2⟩ := inv_sqrt_le hK hb
  rw [NormalApprox.W_eq A P hK hb x, abs_mul, abs_of_nonneg h2]
  have h3 := abs_sum_le_card univ fun p _ => E.abs_J_le hN x p (B := ∅) (by simp)
  rw [card_pt'] at h3
  calc _ ≤ 1 * ((K : ℝ) * b * (3 * Y x)) := mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
    _ = _ := by ring

theorem abs_W'_le (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) (hN : 1 ≤ N) (x : Pt K b → Z) :
    |m * NormalApprox.W A' P x| ≤ 3 * ((K : ℝ) * b) * Y x := by
  obtain ⟨h1, h2⟩ := inv_sqrt_le hK hb
  rw [NormalApprox.W_eq A' P hK hb x, mul_left_comm, abs_mul, abs_of_nonneg h2, Finset.mul_sum]
  have h3 := abs_sum_le_card univ fun p _ => E.abs_J'_le hc hN x p (B := ∅) (by simp)
  rw [card_pt'] at h3
  calc _ ≤ 1 * ((K : ℝ) * b * (3 * Y x)) := mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
    _ = _ := by ring

theorem W_err (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) {q : ℕ} (hq : q + 1 ≤ N) (x : Pt K b → Z) :
    |NormalApprox.W A P x - m * NormalApprox.W A' P x| ≤ 3 * ((K : ℝ) * b) * Y x ^ (q + 1) / m ^ q := by
  obtain ⟨h1, h2⟩ := inv_sqrt_le hK hb
  rw [NormalApprox.W_eq A P hK hb x, NormalApprox.W_eq A' P hK hb x, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg h2, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have h3 := abs_sum_le_card univ fun p _ => E.J_err hc hq x p (B := ∅) (by simp)
  rw [card_pt'] at h3
  calc _ ≤ 1 * ((K : ℝ) * b * (3 * Y x ^ (q + 1) / m ^ q)) := mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
    _ = _ := by ring

theorem measurable_W (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] : Measurable (NormalApprox.W A P) := by
  have h1 : Measurable A.Rhat := (Finset.measurable_fun_sum _ fun p _ => A.measurable_loss p ∅).div_const _
  have h2 : Measurable (A.Rbar P) := (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _
  exact (h1.sub h2).const_mul _

theorem W_L1 (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) {q : ℕ} (hq : q + 1 ≤ N) (hJ : q + 1 ≤ J) :
    Integrable (fun x => NormalApprox.W A P x - m * NormalApprox.W A' P x) (sampleLaw K b P) ∧
    ∫ x, |NormalApprox.W A P x - m * NormalApprox.W A' P x| ∂sampleLaw K b P ≤ 3 * ((K : ℝ) * b) / m ^ q * R := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  refine E.int_le ((measurable_W A P).sub ((measurable_W A' P).const_mul m)) (by positivity) hJ fun x => ?_
  refine (E.W_err hc hK hb hq x).trans (le_of_eq ?_)
  ring

omit [IsProbabilityMeasure P] in
theorem s2_eq_W (A : CVArray Z K b) (P : Measure Z) (hn : 0 < (K : ℝ) * b) : A.s2 P = ∫ x, NormalApprox.W A P x ^ 2 ∂sampleLaw K b P := by
  unfold CVArray.s2
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ = NormalApprox.W A P x ^ 2
  rw [NormalApprox.W, mul_pow, Real.sq_sqrt hn.le]

theorem s2_err (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) {q : ℕ} (hq : q + 1 ≤ N) (hJ : q + 2 ≤ J) :
    |A.s2 P - m ^ 2 * A'.s2 P| ≤ 18 * ((K : ℝ) * b) ^ 2 / m ^ q * R := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  have hn := NormalApprox.npos hK hb
  have hmW := (measurable_W A P)
  have hmW' := ((measurable_W A' P).const_mul m)
  have i1 := E.int_le (f := fun x => NormalApprox.W A P x ^ 2) (hmW.pow_const 2) (c := 9 * ((K : ℝ) * b) ^ 2) (by positivity) (k := 2) (by omega)
    fun x => by
      rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) (E.abs_W_le hK hb (by omega) x) 2).trans (le_of_eq (by ring))
  have i2 := E.int_le (f := fun x => (m * NormalApprox.W A' P x) ^ 2) (hmW'.pow_const 2) (c := 9 * ((K : ℝ) * b) ^ 2) (by positivity) (k := 2) (by omega)
    fun x => by
      rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) (E.abs_W'_le hc hK hb (by omega) x) 2).trans (le_of_eq (by ring))
  have h1 : A.s2 P - m ^ 2 * A'.s2 P = ∫ x, (NormalApprox.W A P x ^ 2 - (m * NormalApprox.W A' P x) ^ 2) ∂sampleLaw K b P := by
    rw [integral_sub i1.1 i2.1, s2_eq_W A P hn, s2_eq_W A' P hn, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show m ^ 2 * NormalApprox.W A' P x ^ 2 = (m * NormalApprox.W A' P x) ^ 2
    ring
  rw [h1]
  refine abs_integral_le_integral_abs.trans
    (E.int_le ((hmW.pow_const 2).sub (hmW'.pow_const 2)) (by positivity) hJ fun x => ?_).2
  change |NormalApprox.W A P x ^ 2 - (m * NormalApprox.W A' P x) ^ 2| ≤ _
  have h2 : NormalApprox.W A P x ^ 2 - (m * NormalApprox.W A' P x) ^ 2
      = (NormalApprox.W A P x - m * NormalApprox.W A' P x) * (NormalApprox.W A P x + m * NormalApprox.W A' P x) := by ring
  rw [h2, abs_mul]
  have h3 := E.W_err hc hK hb hq x
  have h4 : |NormalApprox.W A P x + m * NormalApprox.W A' P x| ≤ 6 * ((K : ℝ) * b) * Y x :=
    (abs_add_le _ _).trans (by linarith [E.abs_W_le hK hb (by omega) x, E.abs_W'_le hc hK hb (by omega) x])
  have hY := zero_le_one.trans (E.one_le x)
  refine (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ (Y x) (q + 1)]; ring

theorem Cn_err (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) {q : ℕ} (hq : q + 1 ≤ N) (hJ : q + 2 ≤ J) :
    |A.Cn P - m ^ 2 * A'.Cn P| ≤ 72 * ((K : ℝ) * b) / m ^ q * R := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  have hn := NormalApprox.npos hK hb
  have hcard : ∀ q : Pt K b, (insert q (∅ : Finset (Pt K b))).card ≤ 1 := fun q => by simp
  have hcard0 : (∅ : Finset (Pt K b)).card ≤ 1 := by simp
  have hT : ∀ (A : CVArray Z K b) (p q : Pt K b), Measurable fun x => (if p.1 = q.1 then 0 else A.dJ P x p q ∅ : ℝ) := by
    intro A p q
    split_ifs
    · exact measurable_const
    · exact (A.measurable_J P p ∅).sub (A.measurable_J P p _)
  have b1 : ∀ x p q, |(if p.1 = q.1 then 0 else A.dJ P x p q ∅ : ℝ)| ≤ 6 * Y x := by
    intro x p q
    have hY := zero_le_one.trans (E.one_le x)
    split_ifs
    · rw [abs_zero]; positivity
    · refine (abs_sub _ _).trans ?_
      linarith [E.abs_J_le (by omega) x p hcard0, E.abs_J_le (by omega) x p (hcard q)]
  have b2 : ∀ x p q, |m * (if p.1 = q.1 then 0 else A'.dJ P x p q ∅ : ℝ)| ≤ 6 * Y x := by
    intro x p q
    have hY := zero_le_one.trans (E.one_le x)
    split_ifs
    · rw [mul_zero, abs_zero]; positivity
    · unfold CVArray.dJ
      rw [mul_sub]
      refine (abs_sub _ _).trans ?_
      linarith [E.abs_J'_le hc (by omega) x p hcard0, E.abs_J'_le hc (by omega) x p (hcard q)]
  have b3 : ∀ x p q', |(if p.1 = q'.1 then 0 else A.dJ P x p q' ∅ : ℝ) - m * (if p.1 = q'.1 then 0 else A'.dJ P x p q' ∅ : ℝ)|
      ≤ 6 * Y x ^ (q + 1) / m ^ q := by
    intro x p q'
    have hY := zero_le_one.trans (E.one_le x)
    split_ifs
    · rw [mul_zero, sub_zero, abs_zero]; positivity
    · unfold CVArray.dJ
      have h1 := E.J_err hc hq x p hcard0
      have h2 := E.J_err hc hq x p (hcard q')
      have h3 : A.J P x p ∅ - A.J P x p (insert q' ∅) - m * (A'.J P x p ∅ - A'.J P x p (insert q' ∅))
          = (A.J P x p ∅ - m * A'.J P x p ∅) - (A.J P x p (insert q' ∅) - m * A'.J P x p (insert q' ∅)) := by ring
      rw [h3]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      ring
  have i1 := E.int_le (measurable_Qform (hT A)) (c := 36 * ((K : ℝ) * b)) (by positivity) (k := 2) (by omega) fun x =>
    (abs_Qform_le hn (by linarith [E.one_le x]) (b1 x)).trans (le_of_eq (by ring))
  have hQ' : ∀ x, m ^ 2 * Qform (fun p q => if p.1 = q.1 then 0 else A'.dJ P x p q ∅)
      = Qform (fun p q => m * (if p.1 = q.1 then 0 else A'.dJ P x p q ∅ : ℝ)) := fun x => (Qform_smul m _).symm
  have i2 := E.int_le (measurable_Qform fun p q => (hT A' p q).const_mul m) (c := 36 * ((K : ℝ) * b)) (by positivity) (k := 2) (by omega) fun x =>
    (abs_Qform_le hn (by linarith [E.one_le x]) (b2 x)).trans (le_of_eq (by ring))
  unfold CVArray.Cn
  rw [← integral_const_mul]
  simp only [hQ']
  rw [← integral_sub i1.1 i2.1]
  refine abs_integral_le_integral_abs.trans
    (E.int_le ((measurable_Qform (hT A)).sub (measurable_Qform fun p q => (hT A' p q).const_mul m)) (by positivity) hJ fun x => ?_).2
  refine (Qform_err hn (by linarith [E.one_le x]) (b1 x) (b2 x) (b3 x)).trans (le_of_eq ?_)
  rw [pow_succ (Y x) (q + 1)]; ring

omit [IsProbabilityMeasure P] in
theorem loss'_le (E : Env A P N J R Y) (hc : IsCut A A' m) (x : Pt K b → Z) (p : Pt K b) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    |m * A'.loss x p B| ≤ Y x := by
  unfold CVArray.loss; rw [hc.eq]
  exact (cut_abs_le hc.one_le _).trans (E.loss_le x p B hB)

omit [IsProbabilityMeasure P] in
theorem loss'_eq (E : Env A P N J R Y) (hc : IsCut A A' m) (x : Pt K b → Z) (p : Pt K b) {B : Finset (Pt K b)} (hB : B.card ≤ 1)
    (h : Y x < m) : m * A'.loss x p B = A.loss x p B := by
  unfold CVArray.loss; rw [hc.eq]
  exact cut_eq hc.one_le ((E.loss_le x p B hB).trans h.le)

theorem Dhat_err (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) (q : ℕ) (x : Pt K b → Z) :
    |A.Dhat x - m ^ 2 * A'.Dhat x| ≤ 16 / m ^ q * Y x ^ (q + 2) := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  have h := (quad_dhatL (K := K) (b := b) (by omega) hb).diff (v := fun p => A.loss x p ∅) (w := fun p => A'.loss x p ∅) hm0
    (zero_le_one.trans (E.one_le x)) (fun p => E.loss_le x p ∅ (by simp)) (fun p => E.loss'_le hc x p (by simp))
    (fun hY p => E.loss'_eq hc x p (by simp) hY) q
  refine h.trans (le_of_eq ?_)
  ring

omit [IsProbabilityMeasure P] in
theorem abs_Dhat_le (E : Env A P N J R Y) (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) : |A.Dhat x| ≤ 8 * Y x ^ 2 :=
  (quad_dhatL (K := K) (b := b) (by omega) hb).le (fun p => A.loss x p ∅) (Y x) (zero_le_one.trans (E.one_le x))
    fun p => E.loss_le x p ∅ (by simp)

theorem Qdel_err (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) (q : ℕ) (x : Pt K b → Z) :
    |Qform (center (A.delTable x)) - m ^ 2 * Qform (center (A'.delTable x))|
      ≤ 8 * ((K : ℝ) * b) * 2 ^ (q + 2) / m ^ q * Y x ^ (q + 2) := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  have hY := zero_le_one.trans (E.one_le x)
  have h := (quad_Qcen (K := K) (b := b) (by omega) hb).diff (v := fun p => A.delTable x p.1 p.2) (w := fun p => A'.delTable x p.1 p.2)
    (U := 2 * Y x) hm0 (by linarith)
    (fun p => by
      unfold CVArray.delTable
      split_ifs
      · rw [abs_zero]; linarith
      · refine (abs_sub _ _).trans ?_
        linarith [E.loss_le x p.1 ∅ (by simp), E.loss_le x p.1 {p.2} (by simp)])
    (fun p => by
      unfold CVArray.delTable
      split_ifs
      · rw [mul_zero, abs_zero]; linarith
      · rw [mul_sub]
        refine (abs_sub _ _).trans ?_
        linarith [E.loss'_le hc x p.1 (B := ∅) (by simp), E.loss'_le hc x p.1 (B := {p.2}) (by simp)])
    (fun hU p => by
      unfold CVArray.delTable
      split_ifs
      · rw [mul_zero]
      · rw [mul_sub, E.loss'_eq hc x p.1 (B := ∅) (by simp) (by linarith), E.loss'_eq hc x p.1 (B := {p.2}) (by simp) (by linarith)])
    q
  refine h.trans (le_of_eq ?_)
  rw [mul_pow]; ring

theorem measurable_Dhat (A : CVArray Z K b) : Measurable fun x => A.Dhat x := by
  unfold CVArray.Dhat
  refine (Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _).div_const _
  exact ((A.measurable_loss (k, i) ∅).sub ((Finset.measurable_fun_sum _ fun u _ => A.measurable_loss (k, u) ∅).div_const _)).pow_const 2

theorem measurable_delTable (A : CVArray Z K b) (p q : Pt K b) : Measurable fun x => A.delTable x p q := by
  unfold CVArray.delTable
  split_ifs
  · exact measurable_const
  · exact (A.measurable_loss p ∅).sub (A.measurable_loss p {q})

theorem measurable_Vhat (A : CVArray Z K b) : Measurable fun x => A.Vhat x :=
  (measurable_Dhat A).add (measurable_Qform fun p q => measurable_center q (fun p => measurable_delTable A p q) p)

theorem abs_Vhat_le (E : Env A P N J R Y) (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) : |A.Vhat x| ≤ (8 + 16 * ((K : ℝ) * b)) * Y x ^ 2 := by
  have hY := zero_le_one.trans (E.one_le x)
  have h1 := E.abs_Dhat_le hK hb x
  have h2 := (quad_Qcen (K := K) (b := b) (by omega) hb).le (fun p => A.delTable x p.1 p.2) (2 * Y x) (by linarith) fun p => by
      unfold CVArray.delTable
      split_ifs
      · rw [abs_zero]; linarith
      · refine (abs_sub _ _).trans ?_
        linarith [E.loss_le x p.1 ∅ (by simp), E.loss_le x p.1 {p.2} (by simp)]
  unfold CVArray.Vhat
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

theorem Vhat_L1 (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) {q : ℕ} (hJ : q + 2 ≤ J) :
    Integrable (fun x => A.Vhat x) (sampleLaw K b P) ∧ Integrable (fun x => A.Vhat x - m ^ 2 * A'.Vhat x) (sampleLaw K b P) ∧
    ∫ x, |A.Vhat x - m ^ 2 * A'.Vhat x| ∂sampleLaw K b P ≤ (16 + 32 * 2 ^ q * ((K : ℝ) * b)) / m ^ q * R := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  refine ⟨(E.int_le (measurable_Vhat A) (by positivity) (by omega) fun x => E.abs_Vhat_le hK hb x).1, ?_⟩
  refine E.int_le ((measurable_Vhat A).sub ((measurable_Vhat A').const_mul _)) (by positivity) hJ fun x => ?_
  change |A.Vhat x - m ^ 2 * A'.Vhat x| ≤ _
  have h1 := E.Dhat_err hc hK hb q x
  have h2 := E.Qdel_err hc hK hb q x
  have h3 : A.Vhat x - m ^ 2 * A'.Vhat x = (A.Dhat x - m ^ 2 * A'.Dhat x)
      + (Qform (center (A.delTable x)) - m ^ 2 * Qform (center (A'.delTable x))) := by unfold CVArray.Vhat; ring
  rw [h3]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [pow_add 2 q 2]; ring

end Env
end

end CVNet
