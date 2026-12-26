import PolyPrice.CvLin
import PolyPrice.CvGram
import PolyPrice.CvInt
/-! # Comparison of covariances: conclusion -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {K b m r d : ℕ}

/-- Inverse shear: the first block of `t` is the table, the last entry is `√n` times (table
average minus target). -/
noncomputable def cvPsi (K b : ℕ) (t : Pt K b ⊕ Unit → ℝ) : (Pt K b → ℝ) × ℝ :=
  ((fun p => t (Sum.inl p)), mn (fun p => t (Sum.inl p)) + (-(√((K : ℝ) * b))⁻¹) * t (Sum.inr ()))

lemma measurable_cvPsi : Measurable (cvPsi K b) := by unfold cvPsi mn; fun_prop

lemma cv_mU (s β g : ℝ) : Measurable fun (q : UU K b m r d × (CvNx K b m → ℝ)) (a : Pt K b ⊕ Unit) =>
    dot (cvU s β g q.1 a) q.2 :=
  Measurable.of_eval fun a => measurable_dot₂ ((measurable_cvU s β g a).comp measurable_fst) measurable_snd

lemma cv_mR (s β g v : ℝ) : Measurable fun (q : UU K b m r d × (CvNx K b m ⊕ Unit → ℝ)) (a : Pt K b ⊕ Unit) =>
    dot (cvR s β g v q.1 a) q.2 :=
  Measurable.of_eval fun a => measurable_dot₂ ((measurable_cvR s β g v a).comp measurable_fst) measurable_snd

theorem cv_hard (hK : 2 ≤ K) (hb : 1 ≤ b) (tau lam kap : ℝ) :
    ((flM K b m r d).prod (gs (Pt K b))).map (fun q => (tabH tau lam kap q, tgt lam kap q.1))
      = (((uuM K b m r d).prod (gs (CvNx K b m))).map fun q a =>
          dot (cvU tau (lam * kap) (lam * √(1 - kap ^ 2)) q.1 a) q.2).map (cvPsi K b) := by
  have hsn : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 (nr_pos hK hb)
  have mF := cv_mU (K := K) (b := b) (m := m) (r := r) (d := d) tau (lam * kap) (lam * √(1 - kap ^ 2))
  rw [Measure.map_map measurable_cvPsi mF]
  refine cv_transport hb ((measurable_tabH _ _ _).prodMk ((measurable_tgt _ _).comp measurable_fst))
    (measurable_cvPsi.comp mF) fun q => Prod.ext ?_ ?_
  · funext p; exact cv_tabH hb tau lam kap q p
  · show tgt lam kap (cv_lift q).1
      = mn (fun p => dot (cU (fun _ => (1 : ℝ)) (cvH q.1.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2)
        + (-(√((K : ℝ) * b))⁻¹) * dot (fun i => (-√((K : ℝ) * b))
            * cW 1 (cvH q.1.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) i) q.2
    rw [cv_tgt, dot_smul_left, dot_cW_left, mn, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hsn.ne', one_mul]
    ring

theorem cv_ref (hK : 2 ≤ K) (hb : 1 ≤ b) (tau lam kap : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    gaussTarget (((flM K b m r d).prod (gs (Pt K b))).map fun q => tabE tau lam kap q) mn
        (Real.toNNReal (v / ((K : ℝ) * b)))
      = (((uuM K b m r d).prod (gs (CvNx K b m ⊕ Unit))).map fun q a =>
          dot (cvR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 a) q.2).map (cvPsi K b) := by
  have hn := nr_pos hK hb
  have mE : Measurable fun (q : UU K b m r d × (CvNx K b m → ℝ)) (p : Pt K b) =>
      dot (cU (fun _ => (1 : ℝ)) (cvE q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2 :=
    Measurable.of_eval fun p =>
      measurable_dot₂ ((cv_meas_cU (fun p => measurable_cvE p) _ _ _ p).comp measurable_fst) measurable_snd
  have h1 := cv_transport (m := m) (r := r) (d := d) hb (measurable_tabE tau lam kap) mE
    fun q => funext fun p => cv_tabE hb tau lam kap q p
  rw [h1]
  have mz : Measurable fun z : Unit → ℝ => (-(√((K : ℝ) * b))⁻¹) * (√v * z ()) := by fun_prop
  have h2 : (gs Unit).map (fun z => (-(√((K : ℝ) * b))⁻¹) * (√v * z ())) = gaussianReal 0 (Real.toNNReal (v / ((K : ℝ) * b))) := by
    have h3 := map_dot_one (fun _ : Unit => (-(√((K : ℝ) * b))⁻¹) * √v)
    have h4 : dot (fun _ : Unit => (-(√((K : ℝ) * b))⁻¹) * √v) (fun _ => (-(√((K : ℝ) * b))⁻¹) * √v) = v / ((K : ℝ) * b) := by
      simp only [NetPrice.dot, Finset.univ_unique, Finset.sum_singleton]
      have e1 := Real.mul_self_sqrt hv
      have e2 : (√((K : ℝ) * b))⁻¹ * (√((K : ℝ) * b))⁻¹ = ((K : ℝ) * b)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn.le]
      calc _ = ((√((K : ℝ) * b))⁻¹ * (√((K : ℝ) * b))⁻¹) * (√v * √v) := by ring
        _ = _ := by rw [e1, e2, div_eq_inv_mul]
    rw [h4] at h3
    rw [← h3]
    congr 1
    funext z
    simp [NetPrice.dot, mul_assoc]
  have h5 : MeasurePreserving (fun q : UU K b m r d × (CvNx K b m ⊕ Unit → ℝ) =>
      ((q.1, fun i => q.2 (Sum.inl i)), fun u => q.2 (Sum.inr u))) ((uuM K b m r d).prod (gs (CvNx K b m ⊕ Unit)))
      (((uuM K b m r d).prod (gs (CvNx K b m))).prod (gs Unit)) :=
    ((measurePreserving_prodAssoc (uuM K b m r d) (gs (CvNx K b m)) (gs Unit)).symm).comp
      ((MeasurePreserving.id (uuM K b m r d)).prod (cv_mp_sum (CvNx K b m) Unit))
  have mm : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
  rw [gaussTarget, ← h2, Measure.map_prod_map _ _ mE mz, Measure.map_map (measurable_gaussShift mm) (mE.prodMap mz),
    ← h5.map_eq, Measure.map_map ((measurable_gaussShift mm).comp (mE.prodMap mz)) h5.measurable,
    Measure.map_map measurable_cvPsi (cv_mR _ _ _ _)]
  congr 1
  funext q
  have e1 : ∀ p : Pt K b, dot (cvR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inl p)) q.2
      = dot (cU (fun _ => (1 : ℝ)) (cvE q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) (fun i => q.2 (Sum.inl i)) := by
    intro p
    rw [dot_sum_type]
    simp only [cvR, Sum.elim_inl, Sum.elim_inr]
    simp [NetPrice.dot]
  have e2 : dot (cvR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inr ())) q.2 = √v * q.2 (Sum.inr ()) := by
    rw [dot_sum_type]
    simp only [cvR, Sum.elim_inl, Sum.elim_inr]
    simp [NetPrice.dot]
  show ((fun p => dot (cU (fun _ => (1 : ℝ)) (cvE q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) (fun i => q.2 (Sum.inl i))),
      mn (fun p => dot (cU (fun _ => (1 : ℝ)) (cvE q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) (fun i => q.2 (Sum.inl i)))
        + (-(√((K : ℝ) * b))⁻¹) * (√v * q.2 (Sum.inr ())))
    = ((fun p => dot (cvR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inl p)) q.2),
        mn (fun p => dot (cvR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inl p)) q.2)
          + (-(√((K : ℝ) * b))⁻¹) * dot (cvR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inr ())) q.2)
  simp only [e1, e2]

lemma cv_cr_nonneg (hK : 2 ≤ K) (r : ℕ) : 0 ≤ cr K r := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold cr
  have : 0 ≤ ((K : ℝ) - 2) / ((K : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  positivity

lemma cv_lam_hard {tau : ℝ} (ht : 0 < tau) (K r : ℕ) : tau * (lamC K r tau * (1 / 2)) = -(1 + tau ^ 2 + cr K r) := by
  unfold lamC; field_simp

lemma cv_lam_easy {tau : ℝ} (ht : 0 < tau) (K r : ℕ) (hc : 0 ≤ cr K r) :
    cr K r + 2 * (tau * (lamC K r tau * (1 / 2))) = 2 * (tau * (lamC K r tau * kE K r tau)) := by
  have hv : 1 + tau ^ 2 + cr K r ≠ 0 := by positivity
  unfold lamC kE
  field_simp; ring

lemma cv_kE {tau : ℝ} (K r : ℕ) (hc : 0 ≤ cr K r) : 0 ≤ kE K r tau ∧ kE K r tau ≤ 1 := by
  have hv : 0 < 2 * (1 + tau ^ 2 + cr K r) := by positivity
  unfold kE
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hv]
  nlinarith [sq_nonneg tau]

lemma cv_rho_var (lam : ℝ) {kap : ℝ} (h0 : 0 ≤ kap) (h1 : kap ≤ 1) :
    (lam * kap) ^ 2 + (lam * √(1 - kap ^ 2)) ^ 2 = lam ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]; ring

end

theorem cv_explicit {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) {tau : ℝ} (ht : 0 < tau) {m b d : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hd0 : 0 < d) :
    TVLe (((flM K b m r d).prod (gs (Pt K b))).map fun q =>
        (tabH tau (lamC K r tau) (1 / 2) q, tgt (lamC K r tau) (1 / 2) q.1))
      (gaussTarget (refQ K b m r d tau) mn (Real.toNNReal ((1 + tau ^ 2 + cr K r) / ((K : ℝ) * b)))) (cvC K r / √m) := by
  have hcr := cv_cr_nonneg hK r
  have hv1 : 1 ≤ 1 + tau ^ 2 + cr K r := by nlinarith [sq_nonneg tau]
  have hv0 : 0 ≤ 1 + tau ^ 2 + cr K r := zero_le_one.trans hv1
  have h1 := cv_lam_hard ht K r
  have h2 := cv_lam_easy ht K r hcr
  obtain ⟨k0, k1⟩ := cv_kE (tau := tau) K r hcr
  have h3 : (lamC K r tau * (1 / 2)) ^ 2 + (lamC K r tau * √(1 - (1 / 2) ^ 2)) ^ 2
      = (lamC K r tau * kE K r tau) ^ 2 + (lamC K r tau * √(1 - kE K r tau ^ 2)) ^ 2 := by
    rw [cv_rho_var _ (by norm_num) (by norm_num), cv_rho_var _ k0 k1]
  rw [cv_hard hK hb, refQ, cv_ref hK hb _ _ _ hv0]
  refine TVLe.map ?_ measurable_cvPsi
  have hx : ∀ x : UU K b m r d,
      TVLe ((gs (CvNx K b m)).map fun n (a : Pt K b ⊕ Unit) =>
          dot (cvU tau (lamC K r tau * (1 / 2)) (lamC K r tau * √(1 - (1 / 2) ^ 2)) x a) n)
        ((gs (CvNx K b m ⊕ Unit)).map fun n (a : Pt K b ⊕ Unit) =>
          dot (cvR tau (lamC K r tau * kE K r tau) (lamC K r tau * √(1 - kE K r tau ^ 2)) (1 + tau ^ 2 + cr K r) x a) n)
        (√(cvF x)) := by
    intro x
    refine (tvLe_gramC _ _ (w := 1 / 2) (by norm_num) (cv_lower hr hv1 x)).mono (Real.sqrt_le_sqrt ?_)
    have h4 := cv_gramD hK hb hm h1 rfl h2 h3 hv0 x
    unfold cvF
    have e : (2 : ℝ) * ((1 / 2 : ℝ)⁻¹ ^ 2 * gramD
        (cvU tau (lamC K r tau * (1 / 2)) (lamC K r tau * √(1 - (1 / 2) ^ 2)) x)
        (cvR tau (lamC K r tau * kE K r tau) (lamC K r tau * √(1 - kE K r tau ^ 2)) (1 + tau ^ 2 + cr K r) x))
        = 8 * gramD (cvU tau (lamC K r tau * (1 / 2)) (lamC K r tau * √(1 - (1 / 2) ^ 2)) x)
          (cvR tau (lamC K r tau * kE K r tau) (lamC K r tau * √(1 - kE K r tau ^ 2)) (1 + tau ^ 2 + cr K r) x) := by
      norm_num; ring
    rw [e]
    linarith
  obtain ⟨i1, i2⟩ := integral_sqrt_le (uuM K b m r d) (mo_cvF (m := m) (r := r) hK hb hd0).int cvF_nonneg
  have h5 := tvLe_kernel (uuM K b m r d) (gs (CvNx K b m)) (gs (CvNx K b m ⊕ Unit)) (cv_mU _ _ _) (cv_mR _ _ _ _) i1 hx
  refine h5.mono (i2.trans ?_)
  rw [cvC, ← Real.sqrt_div' _ (Nat.cast_nonneg m)]
  exact Real.sqrt_le_sqrt (cvF_int hK hr hm hb hd0)

theorem cov : CovStmt := fun K r hK hr _tau ht _ =>
  ⟨cvC K r, Real.sqrt_nonneg _, fun _m _b _d hm hb hd =>
    cv_explicit hK hr ht hm hb (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hd)⟩

end PolyPrice
