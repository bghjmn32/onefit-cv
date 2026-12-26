import PolyPrice.AsymCov
/-! # The star-shaped pair: probabilistic core -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d b : ℕ}

lemma mp_as {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β)
    (ρ : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun q : α × (β × γ) => ((q.1, q.2.1), q.2.2)) (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) :=
  (measurePreserving_prodAssoc μ ν ρ).symm

lemma mp_sn {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) {ν : Measure β}
    {ρ : Measure γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {f : β → γ}
    (hf : MeasurePreserving f ν ρ) : MeasurePreserving (fun q : α × β => (q.1, f q.2)) (μ.prod ν) (μ.prod ρ) :=
  (MeasurePreserving.id μ).prod hf

/-- Recovers `(f, N)` from the features and the noise vector. -/
def lfS (q : Xf b m r d × (CvNx (r + 1) b m → ℝ)) : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) :=
  ((q.1, (cv_nz q.2).1), (cv_nz q.2).2)

lemma mp_lfS : MeasurePreserving (lfS : Xf b m r d × (CvNx (r + 1) b m → ℝ) → _)
    ((vrF (r + 1) b m r d).prod (gs (CvNx (r + 1) b m))) ((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))) := by
  have h1 : MeasurePreserving (cv_nz : (CvNx (r + 1) b m → ℝ) → _) (gs (CvNx (r + 1) b m))
      ((vrN (r + 1) b m).prod (gs (Pt (r + 1) b))) := cv_mp_nz
  exact (mp_as (vrF (r + 1) b m r d) (vrN (r + 1) b m) (gs (Pt (r + 1) b))).comp (mp_sn (vrF (r + 1) b m r d) h1)

theorem trS {C : Type*} [MeasurableSpace C] {T : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) → C} (hT : Measurable T)
    {F : Xf b m r d × (CvNx (r + 1) b m → ℝ) → C} (h : ∀ q, T (lfS q) = F q) :
    ((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map T = ((vrF (r + 1) b m r d).prod (gs (CvNx (r + 1) b m))).map F := by
  have h1 := mp_lfS (b := b) (m := m) (r := r) (d := d)
  rw [← h1.map_eq, Measure.map_map hT h1.measurable]
  congr 1
  funext q; exact h q

lemma dot_cGy (w : Fin b → ℝ) (f : Fl (r + 1) b m r d) :
    dot (cG w f.1) (fun i : Fin m × Pt (r + 1) b => f.2.1 i.1 i.2) = ∑ u, TcS f u * w u := by
  unfold NetPrice.dot
  rw [Fintype.sum_prod_type]
  have h1 : ∀ h : Fin m, ∑ a : Pt (r + 1) b, cG w f.1 (h, a) * f.2.1 h a
      = ∑ u, (√(m : ℝ))⁻¹ * (f.2.1 h (0, u) * PS f.1 h u) * w u := by
    intro h
    rw [sum_split]
    unfold cG
    simp only [ite_true, Fin.succ_ne_zero, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun u _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold TcS
  rw [Finset.mul_sum, Finset.sum_mul]

lemma sum_wR (p : Pt (r + 1) b) (F : Fin b → ℝ) : ∑ u, F u * wR p u = if p.1 = 0 then F p.2 else 0 := by
  unfold wR
  by_cases h : p.1 = 0
  · simp only [h, ite_true]
    rw [Finset.sum_eq_single p.2]
    · rw [ite_eq_left rfl, mul_one]
    · intro u _ hu; rw [ite_eq_right hu, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h, ite_false, mul_zero, Finset.sum_const_zero]

lemma dot_cRy (f : Fl (r + 1) b m r d) (N : Pt (r + 1) b → ℝ) (p : Pt (r + 1) b) :
    dot (cR f.1 p) (Sum.elim (fun i : Fin m × Pt (r + 1) b => f.2.1 i.1 i.2) N)
      = (if p.1 = 0 then TcS f p.2 else 0) + msk N p := by
  rw [dot_sum_type]
  simp only [cR, Sum.elim_inl, Sum.elim_inr]
  rw [dot_cGy, sum_wR]
  congr 1
  unfold msk
  by_cases h : p.1 = 0
  · simp only [h, ite_true]; simp [NetPrice.dot]
  · simp only [h, ite_false]; unfold NetPrice.dot; rw [sum_ide_mul]

lemma dot_cHy (f : Fl (r + 1) b m r d) (N : Pt (r + 1) b → ℝ) (p : Pt (r + 1) b) :
    dot (cH f.1 p) (Sum.elim (fun i : Fin m × Pt (r + 1) b => f.2.1 i.1 i.2) N)
      = (if p.1 = 0 then TcS f p.2 else (b : ℝ)⁻¹ * ∑ u, TcS f u) + (msk N p - fm (msk N) p.1) := by
  rw [dot_sum_type]
  simp only [cH, Sum.elim_inl, Sum.elim_inr]
  rw [dot_cGy, sum_wG]
  congr 1
  obtain ⟨k, i⟩ := p
  unfold msk fm
  by_cases h : k = 0
  · simp only [h, ite_true]; simp [NetPrice.dot]
  · simp only [h, ite_false]
    rw [dot_add_left, dot_smul_left]
    have a1 : dot (fun a : Pt (r + 1) b => ide a (k, i)) N = N (k, i) := by unfold NetPrice.dot; rw [sum_ide_mul]
    have a2 : dot (fun a : Pt (r + 1) b => 1 - dif a (k, i)) N = ∑ i, N (k, i) := by
      unfold NetPrice.dot
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simp [dif]
      · intro l _ hl; simp [dif, hl]
      · simp
    rw [a1, a2]; ring

lemma nz_split (x : Xf b m r d) (n : CvNx (r + 1) b m → ℝ) :
    n = Sum.elim (Sum.elim (fun i : Fin m × Pt (r + 1) b => (lfS (x, n)).1.2.1 i.1 i.2) (lfS (x, n)).2)
      (Sum.elim (lfS (x, n)).1.2.2.1 (lfS (x, n)).1.2.2.2) := by
  funext i; rcases i with (i | i) | i | i <;> rfl

lemma lin_tbE (tau lam kap : ℝ) (q : Xf b m r d × (CvNx (r + 1) b m → ℝ)) (p : Pt (r + 1) b) :
    tbE tau lam kap (lfS q) p = dot (cU (fun _ => (1 : ℝ)) (cR q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2 := by
  obtain ⟨x, n⟩ := q
  conv_rhs => rw [nz_split x n]
  have h := dot_cRy (lfS (x, n)).1 (lfS (x, n)).2 p
  have e : (lfS (x, n)).1.1 = x := rfl
  rw [e] at h
  rw [dot_cU_apply, h, one_mul]
  unfold tbE pE
  rw [cv_tkrh]

lemma lin_tbH (tau lam kap : ℝ) (q : Xf b m r d × (CvNx (r + 1) b m → ℝ)) (p : Pt (r + 1) b) :
    (tbH tau lam kap (lfS q)).1 p = dot (cU (fun _ => (1 : ℝ)) (cH q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2 := by
  obtain ⟨x, n⟩ := q
  conv_rhs => rw [nz_split x n]
  have h := dot_cHy (lfS (x, n)).1 (lfS (x, n)).2 p
  have e : (lfS (x, n)).1.1 = x := rfl
  rw [e] at h
  rw [dot_cU_apply, h, one_mul]
  unfold tbH pH
  simp only
  rw [cv_tkrh]

lemma lin_tgt (lam kap : ℝ) (q : Xf b m r d × (CvNx (r + 1) b m → ℝ)) :
    tgt lam kap (lfS q).1 = dot (cE (CvNz (r + 1) b m) (r + 1) b (lam * kap) (lam * √(1 - kap ^ 2))) q.2 := by
  obtain ⟨x, n⟩ := q
  conv_rhs => rw [nz_split x n]
  rw [dot_cE_apply, cv_mnrh]

lemma sU_m (s β g : ℝ) : Measurable fun (q : Xf b m r d × (CvNx (r + 1) b m → ℝ)) (a : Pt (r + 1) b ⊕ Unit) =>
    dot (sU s β g q.1 a) q.2 :=
  Measurable.of_eval fun a => measurable_dot₂ ((measurable_sU s β g a).comp measurable_fst) measurable_snd

lemma sR_m (s β g v : ℝ) : Measurable fun (q : Xf b m r d × (CvNx (r + 1) b m ⊕ Unit → ℝ)) (a : Pt (r + 1) b ⊕ Unit) =>
    dot (sR s β g v q.1 a) q.2 :=
  Measurable.of_eval fun a => measurable_dot₂ ((measurable_sR s β g v a).comp measurable_fst) measurable_snd

theorem law_hard (hr : 1 ≤ r) (hb : 1 ≤ b) (tau lam kap : ℝ) :
    ((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map (fun q => tbH tau lam kap q)
      = (((vrF (r + 1) b m r d).prod (gs (CvNx (r + 1) b m))).map fun q a =>
          dot (sU tau (lam * kap) (lam * √(1 - kap ^ 2)) q.1 a) q.2).map (cvPsi (r + 1) b) := by
  have hsn : 0 < √(((r + 1 : ℕ) : ℝ) * b) := Real.sqrt_pos.2 (nr_pos (by omega : 2 ≤ r + 1) hb)
  have mF := sU_m (b := b) (m := m) (r := r) (d := d) tau (lam * kap) (lam * √(1 - kap ^ 2))
  rw [Measure.map_map measurable_cvPsi mF]
  refine trS (measurable_tbH _ _ _) fun q => Prod.ext ?_ ?_
  · funext p; exact lin_tbH tau lam kap q p
  · show tgt lam kap (lfS q).1
      = mn (fun p => dot (cU (fun _ => (1 : ℝ)) (cH q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2)
        + (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * dot (fun i => (-√(((r + 1 : ℕ) : ℝ) * b))
            * cW 1 (cH q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) i) q.2
    rw [lin_tgt, dot_smul_left, dot_cW_left, mn, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hsn.ne', one_mul]
    ring

theorem law_ref (hr : 1 ≤ r) (hb : 1 ≤ b) (tau lam kap : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    gaussTarget (((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map fun q => tbE tau lam kap q) mn
        (Real.toNNReal (v / (((r + 1 : ℕ) : ℝ) * b)))
      = (((vrF (r + 1) b m r d).prod (gs (CvNx (r + 1) b m ⊕ Unit))).map fun q a =>
          dot (sR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 a) q.2).map (cvPsi (r + 1) b) := by
  have hn := nr_pos (by omega : 2 ≤ r + 1) hb
  have mE : Measurable fun (q : Xf b m r d × (CvNx (r + 1) b m → ℝ)) (p : Pt (r + 1) b) =>
      dot (cU (fun _ => (1 : ℝ)) (cR q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2 :=
    Measurable.of_eval fun p =>
      measurable_dot₂ ((cv_meas_cU (fun p => measurable_cR p) _ _ _ p).comp measurable_fst) measurable_snd
  have h1 := trS (b := b) (m := m) (r := r) (d := d) (measurable_tbE tau lam kap)
    (F := fun q p => dot (cU (fun _ => (1 : ℝ)) (cR q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2)
    fun q => funext fun p => lin_tbE tau lam kap q p
  rw [h1]
  have mz : Measurable fun z : Unit → ℝ => (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * (√v * z ()) := by fun_prop
  have h2 : (gs Unit).map (fun z => (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * (√v * z ()))
      = gaussianReal 0 (Real.toNNReal (v / (((r + 1 : ℕ) : ℝ) * b))) := by
    have h3 := map_dot_one (fun _ : Unit => (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * √v)
    have h4 : dot (fun _ : Unit => (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * √v) (fun _ => (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * √v)
        = v / (((r + 1 : ℕ) : ℝ) * b) := by
      simp only [NetPrice.dot, Finset.univ_unique, Finset.sum_singleton]
      have e1 := Real.mul_self_sqrt hv
      have e2 : (√(((r + 1 : ℕ) : ℝ) * b))⁻¹ * (√(((r + 1 : ℕ) : ℝ) * b))⁻¹ = (((r + 1 : ℕ) : ℝ) * b)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn.le]
      calc _ = ((√(((r + 1 : ℕ) : ℝ) * b))⁻¹ * (√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * (√v * √v) := by ring
        _ = _ := by rw [e1, e2, div_eq_inv_mul]
    rw [h4] at h3
    rw [← h3]
    congr 1
    funext z
    simp [NetPrice.dot, mul_assoc]
  have h5 : MeasurePreserving (fun q : Xf b m r d × (CvNx (r + 1) b m ⊕ Unit → ℝ) =>
      ((q.1, fun i => q.2 (Sum.inl i)), fun u => q.2 (Sum.inr u))) ((vrF (r + 1) b m r d).prod (gs (CvNx (r + 1) b m ⊕ Unit)))
      (((vrF (r + 1) b m r d).prod (gs (CvNx (r + 1) b m))).prod (gs Unit)) :=
    (mp_as (vrF (r + 1) b m r d) (gs (CvNx (r + 1) b m)) (gs Unit)).comp
      (mp_sn (vrF (r + 1) b m r d) (cv_mp_sum (CvNx (r + 1) b m) Unit))
  have mm : Measurable (mn : (Pt (r + 1) b → ℝ) → ℝ) := by unfold mn; fun_prop
  rw [gaussTarget, ← h2, Measure.map_prod_map _ _ mE mz, Measure.map_map (measurable_gaussShift mm) (mE.prodMap mz),
    ← h5.map_eq, Measure.map_map ((measurable_gaussShift mm).comp (mE.prodMap mz)) h5.measurable,
    Measure.map_map measurable_cvPsi (sR_m _ _ _ _)]
  congr 1
  funext q
  have e1 : ∀ p : Pt (r + 1) b, dot (sR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inl p)) q.2
      = dot (cU (fun _ => (1 : ℝ)) (cR q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) (fun i => q.2 (Sum.inl i)) := by
    intro p
    rw [dot_sum_type]
    simp only [sR, Sum.elim_inl, Sum.elim_inr]
    simp [NetPrice.dot]
  have e2 : dot (sR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inr ())) q.2 = √v * q.2 (Sum.inr ()) := by
    rw [dot_sum_type]
    simp only [sR, Sum.elim_inl, Sum.elim_inr]
    simp [NetPrice.dot]
  show ((fun p => dot (cU (fun _ => (1 : ℝ)) (cR q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) (fun i => q.2 (Sum.inl i))),
      mn (fun p => dot (cU (fun _ => (1 : ℝ)) (cR q.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) (fun i => q.2 (Sum.inl i)))
        + (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * (√v * q.2 (Sum.inr ())))
    = ((fun p => dot (sR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inl p)) q.2),
        mn (fun p => dot (sR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inl p)) q.2)
          + (-(√(((r + 1 : ℕ) : ℝ) * b))⁻¹) * dot (sR tau (lam * kap) (lam * √(1 - kap ^ 2)) v q.1 (Sum.inr ())) q.2)
  simp only [e1, e2]

end

/-- `λ = -2 (1 + τ² + r)/τ`. -/
noncomputable def lamS (r : ℕ) (tau : ℝ) : ℝ := -2 * (1 + tau ^ 2 + r) / tau

/-- Correlation on the easy side; on the hard side it is `1/2`. -/
noncomputable def kS (r : ℕ) (tau : ℝ) : ℝ := (1 + tau ^ 2 + (r : ℝ) / 2) / (2 * (1 + tau ^ 2 + r))

lemma lamS_hard {tau : ℝ} (ht : 0 < tau) (r : ℕ) : tau * (lamS r tau * (1 / 2)) = -(1 + tau ^ 2 + r) := by
  unfold lamS; field_simp

lemma lamS_easy {tau : ℝ} (ht : 0 < tau) (r : ℕ) :
    (r : ℝ) + 2 * (tau * (lamS r tau * (1 / 2))) = 2 * (tau * (lamS r tau * kS r tau)) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hv : 1 + tau ^ 2 + (r : ℝ) ≠ 0 := by positivity
  unfold lamS kS
  field_simp; ring

lemma kS_mem (r : ℕ) (tau : ℝ) : 0 ≤ kS r tau ∧ kS r tau ≤ 1 / 2 := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hv : 0 < 2 * (1 + tau ^ 2 + (r : ℝ)) := by positivity
  unfold kS
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hv]
  linarith

section
variable {m r d b : ℕ}

/-- Reference law: the easy table after exchanging the leaf noise. -/
noncomputable def QS (b m r d : ℕ) (tau : ℝ) : Measure (Pt (r + 1) b → ℝ) :=
  ((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map fun q => tbE tau (lamS r tau) (kS r tau) q

instance (b m r d : ℕ) (tau : ℝ) : IsProbabilityMeasure (QS b m r d tau) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_tbE _ _ _).aemeasurable).2 inferInstance

/-- Constant of the covariance comparison (before dividing by `√m`). -/
noncomputable def cC (r : ℕ) (tau : ℝ) : ℝ := √(56 * ((r : ℝ) + 1) ^ 2 / tau ^ 4 * (m4 * (1 + c4)) ^ r)

theorem covS (hr : 1 ≤ r) {tau : ℝ} (ht : 0 < tau) (ht1 : tau ≤ 1) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) :
    TVLe (((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map fun q => tbH tau (lamS r tau) (1 / 2) q)
      (gaussTarget (QS b m r d tau) mn (Real.toNNReal ((1 + tau ^ 2 + r) / (((r + 1 : ℕ) : ℝ) * b)))) (cC r tau / √m) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hv1 : 1 ≤ 1 + tau ^ 2 + (r : ℝ) := by nlinarith [sq_nonneg tau]
  have hv0 : 0 ≤ 1 + tau ^ 2 + (r : ℝ) := zero_le_one.trans hv1
  have h1 := lamS_hard ht r
  have h2 := lamS_easy ht r
  obtain ⟨k0, k1⟩ := kS_mem r tau
  have h3 : (lamS r tau * (1 / 2)) ^ 2 + (lamS r tau * √(1 - (1 / 2) ^ 2)) ^ 2
      = (lamS r tau * kS r tau) ^ 2 + (lamS r tau * √(1 - kS r tau ^ 2)) ^ 2 := by
    rw [cv_rho_var _ (by norm_num) (by norm_num), cv_rho_var _ k0 (by linarith)]
  have ht2 : tau ^ 2 ≤ 1 := by nlinarith
  have hw : 0 < tau ^ 2 / 2 := by positivity
  rw [law_hard hr hb, QS, law_ref hr hb _ _ _ hv0]
  refine TVLe.map ?_ measurable_cvPsi
  have hx : ∀ x : Xf b m r d,
      TVLe ((gs (CvNx (r + 1) b m)).map fun n (a : Pt (r + 1) b ⊕ Unit) =>
          dot (sU tau (lamS r tau * (1 / 2)) (lamS r tau * √(1 - (1 / 2) ^ 2)) x a) n)
        ((gs (CvNx (r + 1) b m ⊕ Unit)).map fun n (a : Pt (r + 1) b ⊕ Unit) =>
          dot (sR tau (lamS r tau * kS r tau) (lamS r tau * √(1 - kS r tau ^ 2)) (1 + tau ^ 2 + r) x a) n)
        (√(56 * ((r : ℝ) + 1) ^ 2 / tau ^ 4 * eS x)) := by
    intro x
    refine (tvLe_gramC _ _ (w := tau ^ 2 / 2) hw (lowS k0 k1 ht2 hv1 x)).mono (Real.sqrt_le_sqrt ?_)
    have h4 := gramS hr hb h1 rfl h2 h3 hv0 x
    have h5 := sum_eD hb x
    have h6 := sum_eV hb x
    have h7 := eS_nonneg x
    have h8 : gramD (sU tau (lamS r tau * (1 / 2)) (lamS r tau * √(1 - (1 / 2) ^ 2)) x)
        (sR tau (lamS r tau * kS r tau) (lamS r tau * √(1 - kS r tau ^ 2)) (1 + tau ^ 2 + r) x)
        ≤ 7 * ((r : ℝ) + 1) ^ 2 * eS x := by nlinarith
    calc 2 * ((tau ^ 2 / 2)⁻¹ ^ 2 * gramD (sU tau (lamS r tau * (1 / 2)) (lamS r tau * √(1 - (1 / 2) ^ 2)) x)
          (sR tau (lamS r tau * kS r tau) (lamS r tau * √(1 - kS r tau ^ 2)) (1 + tau ^ 2 + r) x))
        ≤ 2 * ((tau ^ 2 / 2)⁻¹ ^ 2 * (7 * ((r : ℝ) + 1) ^ 2 * eS x)) := by gcongr
      _ = _ := by field_simp; ring
  obtain ⟨m1, m2⟩ := eS_int (d := d) hr hm hb hd
  obtain ⟨i1, i2⟩ := integral_sqrt_le (vrF (r + 1) b m r d) (m1.cmul (56 * ((r : ℝ) + 1) ^ 2 / tau ^ 4)).int
    fun x => mul_nonneg (by positivity) (eS_nonneg x)
  have h5 := tvLe_kernel (vrF (r + 1) b m r d) (gs (CvNx (r + 1) b m)) (gs (CvNx (r + 1) b m ⊕ Unit)) (sU_m _ _ _)
    (sR_m _ _ _ _) i1 hx
  refine h5.mono (i2.trans ?_)
  rw [cC, ← Real.sqrt_div' _ (Nat.cast_nonneg m)]
  refine Real.sqrt_le_sqrt ?_
  rw [integral_const_mul]
  calc 56 * ((r : ℝ) + 1) ^ 2 / tau ^ 4 * ∫ x, eS x ∂vrF (r + 1) b m r d
      ≤ 56 * ((r : ℝ) + 1) ^ 2 / tau ^ 4 * ((m4 * (1 + c4)) ^ r / m) := mul_le_mul_of_nonneg_left m2 (by positivity)
    _ = _ := by ring

end

theorem coreS (r : ℕ) (hr : 1 ≤ r) {tau : ℝ} (ht : 0 < tau) (ht1 : tau ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ b : ℕ, 1 ≤ b → ∃ Q : Measure (Pt (r + 1) b → ℝ), IsProbabilityMeasure Q ∧
      TVLe ((flM (r + 1) b m r b).map (tabS false tau (lamS r tau) (kS r tau))) Q ε ∧
      TVLe ((flM (r + 1) b m r b).map fun f => (tabS true tau (lamS r tau) (1 / 2) f, tgt (lamS r tau) (1 / 2) f))
        (gaussTarget Q mn (Real.toNNReal ((1 + tau ^ 2 + r) / (((r + 1 : ℕ) : ℝ) * b)))) ε := by
  set C : ℝ := √(4 * r * lenC r) + cC r tau with hC
  have hC1 : 0 ≤ √(4 * r * lenC r) := Real.sqrt_nonneg _
  have hC2 : 0 ≤ cC r tau := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := add_nonneg hC1 hC2
  obtain ⟨m, hm⟩ := exists_nat_gt ((C / ε) ^ 2)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (sq_nonneg _) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hle : C / √m ≤ ε := by
    rw [div_le_iff₀ hsm]
    have h1 : C / ε < √m := Real.lt_sqrt_of_sq_lt hm
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hsplit : √(4 * r * lenC r) / √m + cC r tau / √m = C / √m := by rw [hC, add_div]
  have hle1 : √(4 * r * lenC r) / √m ≤ ε := by
    have : 0 ≤ cC r tau / √m := div_nonneg hC2 hsm.le
    linarith
  refine ⟨m, hm1, fun b hb => ⟨QS b m r b tau, inferInstance, ?_, ?_⟩⟩
  · exact (leafS_easy hr hm1 hb (le_refl b) tau (lamS r tau) (kS r tau)).mono hle1
  · refine ((leafS_hard hr hm1 hb (le_refl b) tau (lamS r tau) (1 / 2)).trans
      (covS hr ht ht1 hm1 hb (by omega))).mono ?_
    rw [hsplit]; exact hle

end PolyPrice.Asym
