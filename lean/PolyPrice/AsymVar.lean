import PolyPrice.AsymFlat
/-! # The star-shaped pair: variance identities -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d b : ℕ}

lemma sum_split (F : Pt (r + 1) b → ℝ) : ∑ p, F p = ∑ u, F (0, u) + ∑ s : Fin r, ∑ i, F (s.succ, i) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]

lemma vrS_red (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : Bool) (tau lam kap : ℝ) (f : Fl (r + 1) b m r d) :
    (((r + 1 : ℕ) : ℝ) * b) * (mn (tabS hd tau lam kap f) - tgt lam kap f) ^ 2
      = (((r + 1 : ℕ) : ℝ) * b)⁻¹ * (∑ p, TS hd f p + tau * ∑ p, f.2.2.1 p) ^ 2 := by
  have hK : 2 ≤ r + 1 := by omega
  have hn := (nr_pos hK hb).ne'
  have h1 : mn (tabS hd tau lam kap f) = (((r + 1 : ℕ) : ℝ) * b)⁻¹ * (∑ p, TS hd f p + tau * ∑ p, f.2.2.1 p)
      + lam * mn (fun p : Pt (r + 1) b => tk p.1 (rh kap f)) := by
    unfold mn tabS
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [h1, vr_tk hK hb, tgt, add_sub_cancel_right]
  field_simp

lemma TS_zero (hd : Bool) (f : Fl (r + 1) b m r d) (u : Fin b) : TS hd f (0, u) = TcS f u := by
  unfold TS; rw [lYs_zero, ite_eq_left rfl, add_zero]

lemma TS_succ (hd : Bool) (f : Fl (r + 1) b m r d) (s : Fin r) (i : Fin b) :
    TS hd f (s.succ, i) = lY (vS f) (bev hd f) (s.succ, i) := by
  unfold TS; rw [ite_eq_right (Fin.succ_ne_zero s), zero_add]

lemma sum_TS_hard (hb : 1 ≤ b) (hd : 0 < d) (f : Fl (r + 1) b m r d) :
    ∑ p, TS true f p = ((r : ℝ) + 1) * ∑ u, TcS f u := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    exact this.ne'
  rw [sum_split]
  simp only [TS_zero, TS_succ]
  have h1 : ∀ s : Fin r, ∑ i, lY (vS f) (bev true f) (s.succ, i) = ∑ u, TcS f u := by
    intro s
    have h := fm_leaf hb hd f s
    unfold fm at h
    exact mul_left_cancel₀ (inv_ne_zero hb0) h
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_TS (hd : Bool) (f : Fl (r + 1) b m r d) :
    ∑ p, TS hd f p = ∑ u, TcS f u + ∑ p, lY (vS f) (bev hd f) p := by
  rw [sum_split, sum_split (fun p => lY (vS f) (bev hd f) p)]
  simp only [TS_zero, TS_succ, lYs_zero, Finset.sum_const_zero, zero_add]

/-- Coefficients of `g`: only the samples of the central fold have one, equal to `c`. -/
noncomputable def cS (c : ℝ) (h : Fin m) (a : Pt (r + 1) b) (x : Xf b m r d) : ℝ :=
  if a.1 = 0 then c * (√(m : ℝ))⁻¹ * PS x h a.2 else 0

lemma sum_TcS (c : ℝ) (f : Fl (r + 1) b m r d) :
    c * ∑ u, TcS f u = ∑ h, ∑ a, cS c h a f.1 * f.2.1 h a := by
  have h1 : ∀ h : Fin m, ∑ a, cS c h a f.1 * f.2.1 h a = ∑ u, c * (√(m : ℝ))⁻¹ * PS f.1 h u * f.2.1 h (0, u) := by
    intro h
    rw [sum_split]
    unfold cS
    simp only [ite_true, Fin.succ_ne_zero, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold TcS
  rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

lemma PS_mom (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (h : Fin m) (u : Fin b) :
    Mo (vrF (r + 1) b m r d) (fun x => PS x h u) ∧ ∫ x, PS x h u ^ 2 ∂vrF (r + 1) b m r d = 1 := by
  obtain ⟨p1, p2⟩ := vr_PP (r := r) (le_refl 2) hb hd 0 (1, u)
  have mp := (mp_grp (K := 2) (b := b) (m := m) (r := r) (d := d) h).comp (mp_pj hr)
  have m1 : Mo (flM (r + 1) b m r d) (fun f => PS f.1 h u) := by
    simp only [PS_pj]; exact p1.comp mp
  have m2 : Mo (vrF (r + 1) b m r d) (fun x => PS x h u) :=
    mo_of_fst (ν := vrN (r + 1) b m) (measurable_PS h u) m1
  refine ⟨m2, ?_⟩
  have e3 : ∫ x, PS x h u ^ 2 ∂vrF (r + 1) b m r d = ∫ f, PS f.1 h u ^ 2 ∂flM (r + 1) b m r d :=
    (mp_int (measurePreserving_fst (μ := vrF (r + 1) b m r d) (ν := vrN (r + 1) b m)) (m2.pow 2).aes).symm
  rw [e3]
  simp only [PS_pj]
  exact (mp_int mp (p1.pow 2).aes).trans p2

lemma cS_mom (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (c : ℝ) (h : Fin m) (a : Pt (r + 1) b) :
    Mo (vrF (r + 1) b m r d) (cS c h a) ∧
      ∫ x, cS c h a x ^ 2 ∂vrF (r + 1) b m r d = if a.1 = 0 then c ^ 2 * (m : ℝ)⁻¹ else 0 := by
  obtain ⟨h1, h2⟩ := PS_mom (m := m) hr hb hd h a.2
  by_cases ha : a.1 = 0
  · have e : (cS c h a : Xf b m r d → ℝ) = fun x => c * (√(m : ℝ))⁻¹ * PS x h a.2 := by
      funext x; unfold cS; rw [ite_eq_left ha]
    rw [e, ite_eq_left ha]
    refine ⟨h1.cmul _, ?_⟩
    simp only [mul_pow]
    rw [integral_const_mul, h2, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  · have e : (cS c h a : Xf b m r d → ℝ) = fun _ => 0 := by
      funext x; unfold cS; rw [ite_eq_right ha]
    rw [e, ite_eq_right ha]
    exact ⟨Mo.const 0, by simp⟩

lemma sum_cS (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (c : ℝ) :
    ∑ h : Fin m, ∑ a, ∫ x, cS c h a x ^ 2 ∂vrF (r + 1) b m r d = c ^ 2 * b := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact this.ne'
  simp only [fun h a => (cS_mom (m := m) hr hb hd c h a).2]
  have h1 : ∑ a : Pt (r + 1) b, (if a.1 = 0 then c ^ 2 * (m : ℝ)⁻¹ else 0) = b * (c ^ 2 * (m : ℝ)⁻¹) := by
    rw [sum_split]
    simp only [ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem var_hardS (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (tau : ℝ) :
    ∫ f, (∑ p, TS true f p + tau * ∑ p, f.2.2.1 p) ^ 2 ∂flM (r + 1) b m r d
      = (((r + 1 : ℕ) : ℝ) * b) * (1 + tau ^ 2 + r) := by
  simp only [sum_TS_hard hb hd, sum_TcS]
  rw [vr_G (fun h a => (cS_mom hr hb hd _ h a).1) tau, sum_cS hm hr hb hd]
  push_cast
  ring

lemma cen_mom (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (tau : ℝ) :
    Mo (flM (r + 1) b m r d) (fun f => ∑ u, TcS f u + tau * ∑ p, f.2.2.1 p) ∧
      ∫ f, (∑ u, TcS f u + tau * ∑ p, f.2.2.1 p) ^ 2 ∂flM (r + 1) b m r d = b + tau ^ 2 * (((r + 1 : ℕ) : ℝ) * b) := by
  have hM := fun h a => cS_mom (m := m) hr hb hd 1 h a
  have hx : ∀ p, Mo (flM (r + 1) b m r d) (fun f => f.2.2.1 p) := fun p =>
    ((((mo_gs p).fst (ν := gs (Pt (r + 1) b))).snd (μ := gaussCoord (Fin m) (Pt (r + 1) b))).snd (μ := vrF (r + 1) b m r d))
  have e0 : ∀ f : Fl (r + 1) b m r d, ∑ u, TcS f u = ∑ h, ∑ a, cS 1 h a f.1 * f.2.1 h a := fun f => by
    rw [← sum_TcS, one_mul]
  constructor
  · simp only [e0]
    have hg : ∀ h a, Mo (flM (r + 1) b m r d) (fun f => f.2.1 h a) := fun h a =>
      ((mo_gc h a).fst (ν := (gs (Pt (r + 1) b)).prod (gs (Pt (r + 1) b)))).snd (μ := vrF (r + 1) b m r d)
    have hc : ∀ h a, Mo (flM (r + 1) b m r d) (fun f => cS 1 h a f.1) := fun h a => (hM h a).1.fst (ν := vrN (r + 1) b m)
    exact (Mo.sum _ fun h => Mo.sum _ fun a => (hc h a).mul (hg h a)).add ((Mo.sum _ hx).cmul tau)
  · simp only [e0]
    rw [vr_G (fun h a => (hM h a).1) tau, sum_cS hm hr hb hd]
    ring

lemma nu2_tot (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) :
    Mo (flM (r + 1) b m r d) (fun f => ∑ p : Pt (r + 1) b, nu2 (vS f) p.1) ∧
      ∫ f, ∑ p : Pt (r + 1) b, nu2 (vS f) p.1 ∂flM (r + 1) b m r d = r * b := by
  have hv : ∀ k : Fin (r + 1), Mo (flM (r + 1) b m r d) (fun f => nu2 (vS f) k) := by
    intro k
    refine Fin.cases ?_ (fun s => ?_) k
    · simp only [nu2_zero]; exact Mo.const 0
    · simp only [nu2_succ]; exact (nuS_mom hr hm hb hbd s).1
  refine ⟨Mo.sum _ fun p => hv p.1, ?_⟩
  rw [integral_finsetSum _ fun p _ => (hv p.1).int, sum_split]
  have h1 : ∀ s : Fin r, ∫ f, nu2 (vS f) s.succ ∂flM (r + 1) b m r d = 1 := fun s => by
    simp only [nu2_succ]; exact (nuS_mom hr hm hb hbd s).2.1
  have h0 : ∫ f, nu2 (vS f) 0 ∂flM (r + 1) b m r d = 0 := by simp only [nu2_zero, integral_zero]
  simp only [h1, h0, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

lemma easy_fub (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) {S : Fl (r + 1) b m r d → ℝ} (mS : Measurable S)
    (hS : Mo (flM (r + 1) b m r d) S) :
    ∫ q, (S q.1 + ∑ p, lY (vS q.1) q.2 p) ^ 2 ∂(flM (r + 1) b m r d).prod (ftM (r + 1) b m r d)
      = ∫ f, S f ^ 2 ∂flM (r + 1) b m r d + r * b := by
  obtain ⟨n1, n2⟩ := nu2_tot (m := m) (d := d) hr hm hb hbd
  have mG : Measurable fun q : Fl (r + 1) b m r d × Ft (r + 1) b m r d => (S q.1 + ∑ p, lY (vS q.1) q.2 p) ^ 2 := by
    refine Measurable.pow_const (Measurable.add (mS.comp measurable_fst) ?_) 2
    exact Finset.measurable_fun_sum _ fun p _ => (measurable_pi_apply p).comp measurable_lYs
  have hin : ∀ f : Fl (r + 1) b m r d, Integrable (fun X : Ft (r + 1) b m r d =>
      (S f + ∑ p, lY (vS f) X p) ^ 2) (ftM (r + 1) b m r d) := by
    intro f
    have h1 : ∀ p, Mo (ftM (r + 1) b m r d) (fun X => lY (vS f) X p) := fun p => by
      unfold lY NetPrice.dot
      refine (Mo.sum _ fun h => Mo.sum _ fun s => Mo.sum _ fun j => Mo.cmul _ ?_).cmul _
      exact (mo_gc p j).pi (h, s)
    exact (((Mo.const _).add (Mo.sum _ h1)).pow 2).int
  have i2 : Integrable (fun f => S f ^ 2 + ∑ p : Pt (r + 1) b, nu2 (vS f) p.1) (flM (r + 1) b m r d) :=
    (hS.pow 2).int.add n1.int
  have hI : Integrable (fun q : Fl (r + 1) b m r d × Ft (r + 1) b m r d => (S q.1 + ∑ p, lY (vS q.1) q.2 p) ^ 2)
      ((flM (r + 1) b m r d).prod (ftM (r + 1) b m r d)) := by
    rw [integrable_prod_iff mG.aestronglyMeasurable]
    refine ⟨ae_of_all _ hin, ?_⟩
    simp only [Real.norm_eq_abs, abs_pow, sq_abs, vr_inner]
    exact i2
  rw [integral_prod _ hI]
  simp only [vr_inner]
  rw [integral_add (hS.pow 2).int n1.int, n2]

theorem var_easyS (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) (tau : ℝ) :
    ∫ f, (∑ p, TS false f p + tau * ∑ p, f.2.2.1 p) ^ 2 ∂flM (r + 1) b m r d
      = (((r + 1 : ℕ) : ℝ) * b) * (1 + tau ^ 2) := by
  have hd : 0 < d := by omega
  obtain ⟨c1, c2⟩ := cen_mom (m := m) hr hm hb hd tau
  have mS : Measurable fun f : Fl (r + 1) b m r d => ∑ u, TcS f u + tau * ∑ p, f.2.2.1 p := by
    have h1 := fun u : Fin b => measurable_TcS (m := m) (r := r) (d := d) u
    fun_prop
  have mT : Measurable fun f : Fl (r + 1) b m r d => (∑ p, TS false f p + tau * ∑ p, f.2.2.1 p) ^ 2 := by
    have h1 := fun p : Pt (r + 1) b => measurable_TS (m := m) (r := r) (d := d) false p
    fun_prop
  rw [← mp_int (mp_nwE (K := r + 1) (b := b) (m := m) (r := r) (d := d)) mT.aestronglyMeasurable]
  have e : ∀ q : Fl (r + 1) b m r d × Ft (r + 1) b m r d,
      (∑ p, TS false (nwE q) p + tau * ∑ p, (nwE q).2.2.1 p) ^ 2
        = ((∑ u, TcS q.1 u + tau * ∑ p, q.1.2.2.1 p) + ∑ p, lY (vS q.1) q.2 p) ^ 2 := by
    intro q
    rw [sum_TS]
    have h1 : ∀ u, TcS (nwE q) u = TcS q.1 u := fun p => rfl
    have h2 : ∀ p, lY (vS (nwE q)) (bev false (nwE q)) p = lY (vS q.1) q.2 p := fun p => rfl
    have h3 : ∀ p, (nwE q).2.2.1 p = q.1.2.2.1 p := fun p => rfl
    simp only [h1, h2, h3]
    ring
  simp only [e]
  rw [easy_fub hr hm hb hbd mS c1, c2]
  push_cast
  ring

theorem var_S (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) (hd : Bool) (tau lam kap : ℝ) :
    ∫ f, (((r + 1 : ℕ) : ℝ) * b) * (mn (tabS hd tau lam kap f) - tgt lam kap f) ^ 2 ∂flM (r + 1) b m r d
      = 1 + tau ^ 2 + if hd then (r : ℝ) else 0 := by
  have hn := (nr_pos (by omega : 2 ≤ r + 1) hb).ne'
  simp only [vrS_red hr hb]
  rw [integral_const_mul]
  cases hd
  · rw [var_easyS hr hm hb hbd, inv_mul_cancel_left₀ hn]; simp
  · rw [var_hardS hr hm hb (by omega), inv_mul_cancel_left₀ hn]; simp

end
end PolyPrice.Asym
