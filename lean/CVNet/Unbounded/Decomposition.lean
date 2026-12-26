import CVNet.Unbounded.History
import CVNet.Unbounded.Response
/-! # The decomposition of the true variance for unbounded scores -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

namespace Env
variable {A A' : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {N J : ℕ} {R m : ℝ} {Y : (Pt K b → Z) → ℝ}

theorem cen_le (E : Env A P N J R Y) (hc : IsCut A A' m) {q : ℕ} (hq : q + 1 ≤ N) (x : Pt K b → Z) (k : Fin K)
    {B : Finset (Pt K b)} (hB : B.card ≤ 1) (ζ : Z) :
    |A.φ x k B ζ - A.risk P x k B| ≤ |A.φ x k B ζ| + 2 * Y x ∧ |m * (A'.φ x k B ζ - A'.risk P x k B)| ≤ |A.φ x k B ζ| + 2 * Y x ∧
      |(A.φ x k B ζ - A.risk P x k B) - m * (A'.φ x k B ζ - A'.risk P x k B)| ≤ (|A.φ x k B ζ| ^ (q + 1) + 2 * Y x) / m ^ q := by
  refine ⟨(abs_sub _ _).trans (by linarith [E.abs_risk_le (by omega) x k hB]), ?_, ?_⟩
  · rw [mul_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ (E.abs_risk'_le hc (by omega) x k hB))
    rw [hc.eq]; exact cut_abs_le hc.one_le _
  · have h1 : (A.φ x k B ζ - A.risk P x k B) - m * (A'.φ x k B ζ - A'.risk P x k B)
        = (A.φ x k B ζ - m * A'.φ x k B ζ) - (A.risk P x k B - m * A'.risk P x k B) := by ring
    rw [h1, add_div]
    refine (abs_sub _ _).trans (add_le_add ?_ (E.risk_err hc hq x k hB))
    rw [hc.eq]; exact cut_err_le hc.one_le _ q

theorem int_sq (E : Env A P N J R Y) (hN : 2 ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    Integrable (fun ζ => (|A.φ x k B ζ| + 2 * Y x) ^ 2) P ∧ ∫ ζ, (|A.φ x k B ζ| + 2 * Y x) ^ 2 ∂P ≤ 14 * Y x ^ 2 := by
  have h2 := E.int_pow hN x k hB
  have h1 := E.int_pow (r := 1) (by omega) x k hB
  have hY := E.one_le x
  have e : (fun ζ => (|A.φ x k B ζ| + 2 * Y x) ^ 2) = fun ζ => |A.φ x k B ζ| ^ 2 + 4 * Y x * |A.φ x k B ζ| ^ 1 + 4 * Y x ^ 2 := by
    funext ζ; ring
  have i1 : Integrable (fun ζ => |A.φ x k B ζ| ^ 2 + 4 * Y x * |A.φ x k B ζ| ^ 1) P := h2.1.add (h1.1.const_mul _)
  rw [e]
  refine ⟨i1.add (integrable_const _), ?_⟩
  rw [integral_add i1 (integrable_const _), integral_add h2.1 (h1.1.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
  have h3 : 4 * Y x * ∫ ζ, |A.φ x k B ζ| ^ 1 ∂P ≤ 4 * Y x * (2 * Y x) := mul_le_mul_of_nonneg_left h1.2 (by linarith)
  nlinarith [h2.2]

theorem int_cen (E : Env A P N J R Y) (hc : IsCut A A' m) (hN : 2 ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    Integrable (fun ζ => (A.φ x k B ζ - A.risk P x k B) ^ 2) P ∧ Integrable (fun ζ => (m * (A'.φ x k B ζ - A'.risk P x k B)) ^ 2) P := by
  have h := E.int_sq hN x k hB
  have hc' := fun ζ => E.cen_le hc (q := 0) (by omega) x k hB ζ
  constructor
  · refine h.1.mono' (((meas_phi A x k B).sub measurable_const).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc' ζ).1 2
  · refine h.1.mono' ((((meas_phi A' x k B).sub measurable_const).const_mul m).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc' ζ).2.1 2

omit [IsProbabilityMeasure P] in
theorem condVar'_eq (A' : CVArray Z K b) (m : ℝ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) :
    m ^ 2 * A'.condVar P x k B = ∫ ζ, (m * (A'.φ x k B ζ - A'.risk P x k B)) ^ 2 ∂P := by
  unfold CVArray.condVar
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  show m ^ 2 * (A'.φ x k B ζ - A'.risk P x k B) ^ 2 = _
  ring

theorem abs_condVar_le (E : Env A P N J R Y) (hc : IsCut A A' m) (hN : 2 ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)}
    (hB : B.card ≤ 1) : |A.condVar P x k B| ≤ 14 * Y x ^ 2 ∧ |m ^ 2 * A'.condVar P x k B| ≤ 14 * Y x ^ 2 := by
  have h := E.int_sq hN x k hB
  have i := E.int_cen hc hN x k hB
  have hc' := fun ζ => E.cen_le hc (q := 0) (by omega) x k hB ζ
  constructor
  · unfold CVArray.condVar
    rw [abs_of_nonneg (integral_nonneg fun ζ => sq_nonneg _)]
    refine (integral_mono i.1 h.1 fun ζ => ?_).trans h.2
    show (A.φ x k B ζ - A.risk P x k B) ^ 2 ≤ (|A.φ x k B ζ| + 2 * Y x) ^ 2
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc' ζ).1 2
  · rw [condVar'_eq, abs_of_nonneg (integral_nonneg fun ζ => sq_nonneg _)]
    refine (integral_mono i.2 h.1 fun ζ => ?_).trans h.2
    show (m * (A'.φ x k B ζ - A'.risk P x k B)) ^ 2 ≤ (|A.φ x k B ζ| + 2 * Y x) ^ 2
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc' ζ).2.1 2

theorem condVar_err (E : Env A P N J R Y) (hc : IsCut A A' m) {q : ℕ} (hq : q + 2 ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)}
    (hB : B.card ≤ 1) : |A.condVar P x k B - m ^ 2 * A'.condVar P x k B| ≤ 28 * Y x ^ 2 / m ^ q := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  have hmq : 0 < m ^ q := by positivity
  have hY := E.one_le x
  have i := E.int_cen hc (by omega) x k hB
  have hc' := fun ζ => E.cen_le hc (q := q) (by omega) x k hB ζ
  have h2 := E.int_pow hq x k hB
  have h1 := E.int_pow (r := q + 1) (by omega) x k hB
  have h0 := E.int_pow (r := 1) (by omega) x k hB
  rw [condVar'_eq]
  unfold CVArray.condVar
  rw [← integral_sub i.1 i.2]
  have key : ∀ ζ, |(A.φ x k B ζ - A.risk P x k B) ^ 2 - (m * (A'.φ x k B ζ - A'.risk P x k B)) ^ 2|
      ≤ (2 * |A.φ x k B ζ| ^ (q + 2) + 4 * Y x * |A.φ x k B ζ| ^ (q + 1) + 4 * Y x * |A.φ x k B ζ| ^ 1 + 8 * Y x ^ 2) / m ^ q := by
    intro ζ
    obtain ⟨a1, a2, a3⟩ := hc' ζ
    have e : (A.φ x k B ζ - A.risk P x k B) ^ 2 - (m * (A'.φ x k B ζ - A'.risk P x k B)) ^ 2
        = ((A.φ x k B ζ - A.risk P x k B) - m * (A'.φ x k B ζ - A'.risk P x k B))
          * ((A.φ x k B ζ - A.risk P x k B) + m * (A'.φ x k B ζ - A'.risk P x k B)) := by ring
    rw [e, abs_mul]
    have a4 : |(A.φ x k B ζ - A.risk P x k B) + m * (A'.φ x k B ζ - A'.risk P x k B)| ≤ 2 * |A.φ x k B ζ| + 4 * Y x :=
      (abs_add_le _ _).trans (by linarith)
    refine (mul_le_mul a3 a4 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div]
    congr 1
    ring
  have i1 : Integrable (fun ζ => 2 * |A.φ x k B ζ| ^ (q + 2) + 4 * Y x * |A.φ x k B ζ| ^ (q + 1)) P := (h2.1.const_mul _).add (h1.1.const_mul _)
  have i2 : Integrable (fun ζ => 2 * |A.φ x k B ζ| ^ (q + 2) + 4 * Y x * |A.φ x k B ζ| ^ (q + 1) + 4 * Y x * |A.φ x k B ζ| ^ 1) P :=
    i1.add (h0.1.const_mul _)
  have i3 : Integrable (fun ζ => 2 * |A.φ x k B ζ| ^ (q + 2) + 4 * Y x * |A.φ x k B ζ| ^ (q + 1) + 4 * Y x * |A.φ x k B ζ| ^ 1 + 8 * Y x ^ 2) P :=
    i2.add (integrable_const _)
  refine abs_integral_le_integral_abs.trans ((integral_mono (i.1.sub i.2).abs (i3.div_const _) key).trans ?_)
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ hmq.le
  rw [integral_add i2 (integrable_const _), integral_add i1 (h0.1.const_mul _), integral_add (h2.1.const_mul _) (h1.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have c1 : 4 * Y x * ∫ ζ, |A.φ x k B ζ| ^ (q + 1) ∂P ≤ 4 * Y x * (2 * Y x) := mul_le_mul_of_nonneg_left h1.2 (by linarith)
  have c2 : 4 * Y x * ∫ ζ, |A.φ x k B ζ| ^ 1 ∂P ≤ 4 * Y x * (2 * Y x) := mul_le_mul_of_nonneg_left h0.2 (by linarith)
  nlinarith [h2.2]

theorem Dn_err (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) {q : ℕ} (hq : q + 2 ≤ N) (hJ : 2 ≤ J) :
    |A.Dn P - m ^ 2 * A'.Dn P| ≤ 28 / m ^ q * R := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hcard0 : (∅ : Finset (Pt K b)).card ≤ 1 := by simp
  have hN : 2 ≤ N := by omega
  have h1 : ∀ k : Fin K, |∫ x, A.condVar P x k ∅ ∂sampleLaw K b P - m ^ 2 * ∫ x, A'.condVar P x k ∅ ∂sampleLaw K b P| ≤ 28 / m ^ q * R := by
    intro k
    have i1 := E.int_le (A.measurable_condVar P k ∅) (c := 14) (by norm_num) hJ fun x => (E.abs_condVar_le hc hN x k hcard0).1
    have i2 := E.int_le ((A'.measurable_condVar P k ∅).const_mul (m ^ 2)) (c := 14) (by norm_num) hJ fun x => (E.abs_condVar_le hc hN x k hcard0).2
    rw [← integral_const_mul, ← integral_sub i1.1 i2.1]
    refine abs_integral_le_integral_abs.trans (E.int_le ((A.measurable_condVar P k ∅).sub ((A'.measurable_condVar P k ∅).const_mul (m ^ 2)))
      (by positivity) hJ fun x => ?_).2
    exact (E.condVar_err hc hq x k hcard0).trans (le_of_eq (by ring))
  have h2 : A.Dn P - m ^ 2 * A'.Dn P
      = (∑ k : Fin K, (∫ x, A.condVar P x k ∅ ∂sampleLaw K b P - m ^ 2 * ∫ x, A'.condVar P x k ∅ ∂sampleLaw K b P)) / K := by
    unfold CVArray.Dn
    rw [sum_sub_distrib, ← mul_sum]; ring
  rw [h2, abs_div, abs_of_pos hKr, div_le_iff₀ hKr]
  refine (abs_sum_le_card univ fun k _ => h1 k).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin]; ring

end Env

theorem nonpos_of_forall_div {a c : ℝ} (hc : 0 ≤ c) (h : ∀ m : ℝ, 1 ≤ m → a ≤ c / m) : a ≤ 0 := by
  by_contra hne
  have ha : 0 < a := not_le.mp hne
  have hm : 1 ≤ c / a + 1 := by have := div_nonneg hc ha.le; linarith
  have h1 := h (c / a + 1) hm
  rw [le_div_iff₀ (by linarith)] at h1
  have h2 : a * (c / a + 1) = c + a := by field_simp
  linarith

end

theorem MInstP.s2_decomp {κ : ConstP} (I : MInstP.{u} κ) : I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P ∧ I.cv.s2 I.P ≤ κ.K * I.cv.Dn I.P := by
  obtain ⟨R, hR0, hR⟩ := MInstP.env.{u} κ 3 3 (by norm_num) one_pos
  have E := hR I
  have hK := κ.two_le_K
  have hb := I.two_le_b
  have hn : 0 < (κ.K : ℝ) * I.b := I.n_pos
  have hKr : (0 : ℝ) < κ.K := by exact_mod_cast (by omega : 0 < κ.K)
  set S : ℝ := R * I.n ^ (1 : ℝ) with hS
  have hS0 : 0 ≤ S := E.R_nonneg
  have key : ∀ m : ℝ, ∀ hm : 1 ≤ m, |I.cv.s2 I.P - m ^ 2 * (I.cvc m hm).s2 I.P| ≤ 18 * ((κ.K : ℝ) * I.b) ^ 2 * S / m ∧
      |I.cv.Cn I.P - m ^ 2 * (I.cvc m hm).Cn I.P| ≤ 72 * ((κ.K : ℝ) * I.b) * S / m ∧
      |I.cv.Dn I.P - m ^ 2 * (I.cvc m hm).Dn I.P| ≤ 28 * S / m ∧
      (I.cvc m hm).s2 I.P = (I.cvc m hm).Dn I.P + (I.cvc m hm).Cn I.P ∧ (I.cvc m hm).s2 I.P ≤ κ.K * (I.cvc m hm).Dn I.P := by
    intro m hm
    have hc := I.isCutc m hm
    have h1 := E.s2_err hc hK hb (q := 1) (by norm_num) (by norm_num)
    have h2 := E.Cn_err hc hK hb (q := 1) (by norm_num) (by norm_num)
    have h3 := E.Dn_err hc hK (q := 1) (by norm_num) (by norm_num)
    have h4 := CVNet.s2_decomp hK (by omega : 1 ≤ I.b) I.P (I.cvc m hm) (I.cvc_bdd m hm)
    rw [pow_one] at h1 h2 h3
    exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring)), h3.trans (le_of_eq (by ring)), h4.1, h4.2⟩
  constructor
  · have h : |I.cv.s2 I.P - (I.cv.Dn I.P + I.cv.Cn I.P)| ≤ 0 := by
      refine nonpos_of_forall_div (c := 18 * ((κ.K : ℝ) * I.b) ^ 2 * S + 72 * ((κ.K : ℝ) * I.b) * S + 28 * S) (by positivity) fun m hm => ?_
      obtain ⟨h1, h2, h3, h4, -⟩ := key m hm
      have e : I.cv.s2 I.P - (I.cv.Dn I.P + I.cv.Cn I.P) = (I.cv.s2 I.P - m ^ 2 * (I.cvc m hm).s2 I.P)
          - (I.cv.Cn I.P - m ^ 2 * (I.cvc m hm).Cn I.P) - (I.cv.Dn I.P - m ^ 2 * (I.cvc m hm).Dn I.P) := by rw [h4]; ring
      rw [e, add_div, add_div]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  · have h : I.cv.s2 I.P - κ.K * I.cv.Dn I.P ≤ 0 := by
      refine nonpos_of_forall_div (c := 18 * ((κ.K : ℝ) * I.b) ^ 2 * S + κ.K * (28 * S)) (by positivity) fun m hm => ?_
      obtain ⟨h1, -, h3, -, h5⟩ := key m hm
      have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
      have a1 := (abs_le.mp h1).2
      have a3 := (abs_le.mp h3).1
      have a4 : m ^ 2 * (I.cvc m hm).s2 I.P ≤ m ^ 2 * (κ.K * (I.cvc m hm).Dn I.P) := mul_le_mul_of_nonneg_left h5 hm2
      have a5 : κ.K * (m ^ 2 * (I.cvc m hm).Dn I.P - I.cv.Dn I.P) ≤ κ.K * (28 * S / m) := mul_le_mul_of_nonneg_left (by linarith) hKr.le
      have a6 : κ.K * (m ^ 2 * (I.cvc m hm).Dn I.P - I.cv.Dn I.P) = m ^ 2 * (κ.K * (I.cvc m hm).Dn I.P) - κ.K * I.cv.Dn I.P := by ring
      rw [add_div, mul_div_assoc (κ.K : ℝ)]
      linarith
    linarith

theorem multistep_history_unbounded_decomp {κ : ConstP} (I : LInstP.{u} κ) :
    I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P ∧ I.cv.s2 I.P ≤ κ.K * I.cv.Dn I.P := by
  have h := I.toMInstP.s2_decomp
  rw [I.toMInstP_cv] at h
  exact h

theorem multistep_response_decomp {κ : ConstP} (I : LInstR.{u} κ) :
    I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P ∧ I.cv.s2 I.P ≤ κ.K * I.cv.Dn I.P := by
  have h := I.toMInstP.s2_decomp
  rw [I.toMInstP_cv] at h
  exact h

end CVNet
