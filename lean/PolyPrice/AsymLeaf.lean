import PolyPrice.AsymFlat
/-! # The star-shaped pair: leaf noise -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d b : ℕ}

/-- Sets the entries of the central fold to zero. -/
def msk (N : Pt (r + 1) b → ℝ) (p : Pt (r + 1) b) : ℝ := if p.1 = 0 then 0 else N p

lemma measurable_msk : Measurable (msk : (Pt (r + 1) b → ℝ) → _) := by
  refine Measurable.of_eval fun p => ?_
  unfold msk
  by_cases h : p.1 = 0
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact measurable_pi_apply p

/-- Coefficients of the change of scale: 1 in the central fold, `√ν` in the leaf folds. -/
noncomputable def scS (f : Fl (r + 1) b m r d) (p : Pt (r + 1) b) : ℝ := if p.1 = 0 then 1 else √(nu2 (vS f) p.1)

lemma scS_nonneg (f : Fl (r + 1) b m r d) (p : Pt (r + 1) b) : 0 ≤ scS f p := by
  unfold scS; split_ifs
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem tv_lYs (f : Fl (r + 1) b m r d) :
    TVLe ((ftM (r + 1) b m r d).map (lY (vS f))) ((gs (Pt (r + 1) b)).map msk)
      (√(2 * ∑ p : Pt (r + 1) b, (scS f p ^ 2 - 1) ^ 2)) := by
  have h := (tvLe_scale (fun p : Pt (r + 1) b => scS f p) fun p => scS_nonneg f p).map
    (f := (msk : (Pt (r + 1) b → ℝ) → _)) measurable_msk
  rw [Measure.map_map measurable_msk (by fun_prop)] at h
  have e : ((msk : (Pt (r + 1) b → ℝ) → _) ∘ fun (x : Pt (r + 1) b → ℝ) i => scS f i * x i)
      = fun N p => √(nu2 (vS f) p.1) * N p := by
    funext N p
    show (if p.1 = 0 then 0 else scS f p * N p) = _
    unfold scS
    by_cases hp : p.1 = 0
    · rw [ite_eq_left hp, hp, nu2_zero, Real.sqrt_zero, zero_mul]
    · rw [ite_eq_right hp, ite_eq_right hp]
  rw [e, ← map_lY] at h
  exact h

lemma sum_scS (f : Fl (r + 1) b m r d) :
    ∑ p : Pt (r + 1) b, (scS f p ^ 2 - 1) ^ 2 = (b : ℝ) * ∑ s, (nuS f s - 1) ^ 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  have h0 : ∀ i : Fin b, (scS f ((0 : Fin (r + 1)), i) ^ 2 - 1) ^ 2 = 0 := fun i => by
    unfold scS; rw [ite_eq_left rfl]; ring
  have h1 : ∀ (s : Fin r) (i : Fin b), (scS f (s.succ, i) ^ 2 - 1) ^ 2 = (nuS f s - 1) ^ 2 := fun s i => by
    unfold scS
    rw [ite_eq_right (Fin.succ_ne_zero s), Real.sq_sqrt (nu2_nonneg _ _), nu2_succ]
  simp only [h0, h1, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]

lemma errS (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) :
    Integrable (fun f : Fl (r + 1) b m r d => √(2 * ∑ p : Pt (r + 1) b, (scS f p ^ 2 - 1) ^ 2)) (flM (r + 1) b m r d) ∧
      ∫ f, √(2 * ∑ p : Pt (r + 1) b, (scS f p ^ 2 - 1) ^ 2) ∂flM (r + 1) b m r d ≤ √(4 * r * lenC r) / √m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hC := lenC_nonneg r
  have mo1 : ∀ s : Fin r, Mo (flM (r + 1) b m r d) (fun f => (nuS f s - 1) ^ 2) := fun s =>
    ((nuS_mom hr hm hb hbd s).1.sub (Mo.const 1)).pow 2
  simp only [sum_scS]
  have hi : Mo (flM (r + 1) b m r d) (fun f => 2 * ((b : ℝ) * ∑ s, (nuS f s - 1) ^ 2)) := ((Mo.sum _ mo1).cmul _).cmul 2
  obtain ⟨h1, h2⟩ := integral_sqrt_le (flM (r + 1) b m r d) hi.int fun f =>
    mul_nonneg zero_le_two (mul_nonneg hb0.le (Finset.sum_nonneg fun p _ => sq_nonneg _))
  refine ⟨h1, h2.trans ?_⟩
  rw [← Real.sqrt_div (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun s _ => (mo1 s).int]
  calc 2 * (b * ∑ s : Fin r, ∫ f, (nuS f s - 1) ^ 2 ∂flM (r + 1) b m r d)
      ≤ 2 * (b * ∑ _s : Fin r, 2 * lenC r * (b : ℝ)⁻¹ / m) := by
        gcongr with s _; exact (nuS_mom hr hm hb hbd s).2.2
    _ = 4 * r * lenC r / m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring

theorem leafS_core (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d)
    {E : Type*} [MeasurableSpace E] {Ψ : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) → E} (hΨ : Measurable Ψ) :
    TVLe (((flM (r + 1) b m r d).prod (ftM (r + 1) b m r d)).map fun q => Ψ (q.1, lY (vS q.1) q.2))
      (((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map fun q => Ψ (q.1, msk q.2)) (√(4 * r * lenC r) / √m) := by
  obtain ⟨h1, h2⟩ := errS (d := d) hr hm hb hbd
  have mF : Measurable fun q : Fl (r + 1) b m r d × Ft (r + 1) b m r d => Ψ (q.1, lY (vS q.1) q.2) :=
    hΨ.comp (measurable_fst.prodMk measurable_lYs)
  have mF' : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) => Ψ (q.1, msk q.2) :=
    hΨ.comp (measurable_fst.prodMk (measurable_msk.comp measurable_snd))
  refine (tvLe_kernel (flM (r + 1) b m r d) (ftM (r + 1) b m r d) (gs (Pt (r + 1) b)) mF mF' h1 fun f => ?_).mono h2
  have mA : Measurable fun y : Pt (r + 1) b → ℝ => Ψ (f, y) := hΨ.comp measurable_prodMk_left
  have h := (tv_lYs (b := b) f).map mA
  rw [Measure.map_map mA (measurable_lY _), Measure.map_map mA measurable_msk] at h
  exact h

/-- Post-processing on the easy side. -/
noncomputable def pE (tau lam kap : ℝ) (q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ)) (p : Pt (r + 1) b) : ℝ :=
  (if p.1 = 0 then TcS q.1 p.2 else 0) + q.2 p + tau * q.1.2.2.1 p + lam * tk p.1 (rh kap q.1)

lemma measurable_pE (tau lam kap : ℝ) : Measurable (pE tau lam kap : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) → _) := by
  refine Measurable.of_eval fun p => ?_
  unfold pE
  have h1 := (measurable_cen (m := m) (r := r) (d := d) p).comp
    (measurable_fst : Measurable (Prod.fst : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) → _))
  have h3 : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) => tk p.1 (rh kap q.1) :=
    (measurable_tkrh kap p.1).comp measurable_fst
  have h4 : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) => q.2 p := by fun_prop
  have h5 : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) => q.1.2.2.1 p := by fun_prop
  exact ((h1.add h4).add (h5.const_mul _)).add (h3.const_mul _)

/-- The easy table after exchanging the leaf noise. -/
noncomputable def tbE (tau lam kap : ℝ) (q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ)) : Pt (r + 1) b → ℝ :=
  pE tau lam kap (q.1, msk q.2)

lemma measurable_tbE (tau lam kap : ℝ) : Measurable (tbE tau lam kap : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) → _) :=
  (measurable_pE tau lam kap).comp (measurable_fst.prodMk (measurable_msk.comp measurable_snd))

theorem leafS_easy (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) (tau lam kap : ℝ) :
    TVLe ((flM (r + 1) b m r d).map fun f => tabS false tau lam kap f)
      (((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map fun q => tbE tau lam kap q) (√(4 * r * lenC r) / √m) := by
  have h := leafS_core (d := d) hr hm hb hbd (measurable_pE (b := b) (m := m) (r := r) (d := d) tau lam kap)
  have e1 : ((flM (r + 1) b m r d).prod (ftM (r + 1) b m r d)).map (fun q => pE tau lam kap (q.1, lY (vS q.1) q.2))
      = (flM (r + 1) b m r d).map fun f => tabS false tau lam kap f := by
    conv_rhs => rw [← (mp_nwE (K := r + 1) (b := b) (m := m) (r := r) (d := d)).map_eq]
    rw [Measure.map_map (measurable_tabS false tau lam kap) mp_nwE.measurable]
    rfl
  rw [e1] at h
  exact h

/-- Post-processing on the hard side: (table, target). -/
noncomputable def pH (tau lam kap : ℝ) (q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ)) : (Pt (r + 1) b → ℝ) × ℝ :=
  (fun p => (if p.1 = 0 then TcS q.1 p.2 else (b : ℝ)⁻¹ * ∑ u, TcS q.1 u) + (q.2 p - fm q.2 p.1)
      + tau * q.1.2.2.1 p + lam * tk p.1 (rh kap q.1), tgt lam kap q.1)

lemma measurable_pH (tau lam kap : ℝ) : Measurable (pH tau lam kap : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) → _) := by
  refine Measurable.prodMk (Measurable.of_eval fun p => ?_) ((measurable_tgt lam kap).comp measurable_fst)
  have h1 : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) =>
      if p.1 = 0 then TcS q.1 p.2 else (b : ℝ)⁻¹ * ∑ u, TcS q.1 u := by
    by_cases hp : p.1 = 0
    · simp only [hp, ite_true]; exact (measurable_TcS _).comp measurable_fst
    · simp only [hp, ite_false]
      exact (Finset.measurable_fun_sum _ fun u _ => (measurable_TcS u).comp measurable_fst).const_mul _
  have h3 : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) => tk p.1 (rh kap q.1) :=
    (measurable_tkrh kap p.1).comp measurable_fst
  have h4 : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) => q.2 p - fm q.2 p.1 := by unfold fm; fun_prop
  have h5 : Measurable fun q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) => q.1.2.2.1 p := by fun_prop
  exact ((h1.add h4).add (h5.const_mul _)).add (h3.const_mul _)

/-- (table, target) on the hard side after exchanging the leaf noise. -/
noncomputable def tbH (tau lam kap : ℝ) (q : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ)) : (Pt (r + 1) b → ℝ) × ℝ :=
  pH tau lam kap (q.1, msk q.2)

lemma measurable_tbH (tau lam kap : ℝ) : Measurable (tbH tau lam kap : Fl (r + 1) b m r d × (Pt (r + 1) b → ℝ) → _) :=
  (measurable_pH tau lam kap).comp (measurable_fst.prodMk (measurable_msk.comp measurable_snd))

lemma tabS_nwH (hb : 1 ≤ b) (hd : 0 < d) (tau lam kap : ℝ) (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d)
    (p : Pt (r + 1) b) : tabS true tau lam kap (nwH (f, X)) p = (pH tau lam kap (f, lY (vS f) X)).1 p := by
  have h1 : TS true (nwH (f, X)) p
      = (if p.1 = 0 then TcS f p.2 else (b : ℝ)⁻¹ * ∑ u, TcS f u) + (lY (vS f) X p - fm (lY (vS f) X) p.1) := by
    have e : bev true (nwH (f, X)) = fun σ => rf (f.1.2.1 σ) (X σ) := rfl
    unfold TS
    rw [e, vS_nwH hb, lY_rf, TcS_nwH hb]
    obtain ⟨k, i⟩ := p
    refine Fin.cases ?_ (fun s => ?_) k
    · have h0 : ∀ Y : Ft (r + 1) b m r d, fm (lY (vS f) Y) (0 : Fin (r + 1)) = 0 := fun Y => by
        unfold fm; simp only [lYs_zero, Finset.sum_const_zero, mul_zero]
      simp only [h0, ite_true, zero_add]
    · rw [fm_leaf hb hd f s]
      simp only [Fin.succ_ne_zero, ite_false, zero_add]
  show TS true (nwH (f, X)) p + tau * (nwH (f, X)).2.2.1 p + lam * tk p.1 (rh kap (nwH (f, X))) = _
  rw [h1]; rfl

theorem leafS_hard (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) (tau lam kap : ℝ) :
    TVLe ((flM (r + 1) b m r d).map fun f => (tabS true tau lam kap f, tgt lam kap f))
      (((flM (r + 1) b m r d).prod (gs (Pt (r + 1) b))).map fun q => tbH tau lam kap q) (√(4 * r * lenC r) / √m) := by
  have h := leafS_core (d := d) hr hm hb hbd (measurable_pH (b := b) (m := m) (r := r) (d := d) tau lam kap)
  have mT : Measurable fun f : Fl (r + 1) b m r d => (tabS true tau lam kap f, tgt lam kap f) :=
    (measurable_tabS true tau lam kap).prodMk (measurable_tgt lam kap)
  have e1 : ((flM (r + 1) b m r d).prod (ftM (r + 1) b m r d)).map (fun q => pH tau lam kap (q.1, lY (vS q.1) q.2))
      = (flM (r + 1) b m r d).map fun f => (tabS true tau lam kap f, tgt lam kap f) := by
    have hp := mp_nwH (K := r + 1) (b := b) (m := m) (r := r) (d := d) hb
    conv_rhs => rw [← hp.map_eq]
    rw [Measure.map_map mT hp.measurable]
    congr 1
    funext q
    obtain ⟨f, X⟩ := q
    refine Prod.ext (funext fun p => ?_) rfl
    exact (tabS_nwH hb (by omega) tau lam kap f X p).symm
  rw [e1] at h
  exact h

end
end PolyPrice.Asym
