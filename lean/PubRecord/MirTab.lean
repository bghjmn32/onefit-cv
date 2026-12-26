import PolyPrice.CvCov
import PolyPrice.LeafH
/-! # The mirrored table -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {K b m r d : ℕ}

/-- The mirrored table before squashing: the evaluation features are `-B`, so the leaf term
changes sign. -/
noncomputable def tabM (tau lam kap : ℝ) (f : Fl K b m r d) (p : Pt K b) : ℝ :=
  ctr f p - leaf true f p + tau * f.2.2.1 p + lam * tk p.1 (rh kap f)

/-- The mirrored table with the within-fold deviations of the leaf noise replaced by `ϱ (N_p -
N̄)`; the fold averages of the leaf term are kept. -/
noncomputable def tabMN (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) (p : Pt K b) : ℝ :=
  ctr q.1 p - fm (leaf true q.1) p.1 - rr r * (q.2 p - fm q.2 p.1) + tau * q.1.2.2.1 p + lam * tk p.1 (rh kap q.1)

/-- Post-processing used when the leaf noise is exchanged. -/
noncomputable def psM (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) (p : Pt K b) : ℝ :=
  ctr q.1 p - fm (leaf true q.1) p.1 - (q.2 p - fm q.2 p.1) + tau * q.1.2.2.1 p + lam * tk p.1 (rh kap q.1)

lemma measurable_tabM (tau lam kap : ℝ) : Measurable (tabM tau lam kap : Fl K b m r d → Pt K b → ℝ) := by
  refine Measurable.of_eval fun p => ?_
  unfold tabM
  have h1 := measurable_ctr (m := m) (r := r) (d := d) p
  have h2 := measurable_leaf (m := m) (r := r) (d := d) true p
  have h3 := measurable_tkrh (b := b) (m := m) (r := r) (d := d) kap p.1
  fun_prop

lemma measurable_psM (tau lam kap : ℝ) : Measurable (psM tau lam kap : Fl K b m r d × (Pt K b → ℝ) → Pt K b → ℝ) := by
  refine Measurable.of_eval fun p => ?_
  unfold psM
  have h1 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => ctr q.1 p := (measurable_ctr p).comp measurable_fst
  have h2 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => fm (leaf true q.1) p.1 := by
    unfold fm
    exact (Finset.measurable_sum _ fun i _ => (measurable_leaf true ((p.1, i) : Pt K b)).comp measurable_fst).const_mul _
  have h3 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => tk p.1 (rh kap q.1) :=
    (measurable_tkrh kap p.1).comp measurable_fst
  have h4 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.2 p - fm q.2 p.1 := by unfold fm; fun_prop
  have h5 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.1.2.2.1 p := by fun_prop
  exact (((h1.sub h2).sub h4).add (h5.const_mul _)).add (h3.const_mul _)

lemma psM_rr (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) :
    psM tau lam kap (q.1, fun p => rr r * q.2 p) = tabMN tau lam kap q := by
  funext p
  simp only [psM, tabMN, fm_mul, mul_sub]

lemma measurable_tabMN (tau lam kap : ℝ) : Measurable (tabMN tau lam kap : Fl K b m r d × (Pt K b → ℝ) → Pt K b → ℝ) := by
  have h : (tabMN tau lam kap : Fl K b m r d × (Pt K b → ℝ) → Pt K b → ℝ)
      = fun q => psM tau lam kap (q.1, fun p => rr r * q.2 p) := funext fun q => (psM_rr tau lam kap q).symm
  rw [h]
  exact (measurable_psM tau lam kap).comp (measurable_fst.prodMk (by fun_prop))

theorem leaf_mir (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d) (tau lam kap : ℝ) :
    TVLe ((flM K b m r d).map (tabM tau lam kap)) (((flM K b m r d).prod (gs (Pt K b))).map (tabMN tau lam kap))
      (√(8 * lenC r) / √m) := by
  have h := leaf_core hK hr hm hb hd (measurable_psM (K := K) (b := b) (m := m) (r := r) (d := d) tau lam kap)
  have e1 : ((flM K b m r d).prod (ftM K b m r d)).map (fun q => psM tau lam kap (q.1, lY (vF q.1) q.2))
      = (flM K b m r d).map (tabM tau lam kap) := by
    have hp := mp_nwH (K := K) (b := b) (m := m) (r := r) (d := d) hb
    conv_rhs => rw [← hp.map_eq]
    rw [Measure.map_map (measurable_tabM tau lam kap) hp.measurable]
    congr 1
    funext q p
    obtain ⟨f, X⟩ := q
    simp only [Function.comp, tabM, psM]
    rw [leaf_nwH hb, ctr_nwH hb, sub_add_eq_sub_sub]
    rfl
  have e2 : (fun q : Fl K b m r d × (Pt K b → ℝ) => psM tau lam kap (q.1, fun p => rr r * q.2 p)) = tabMN tau lam kap :=
    funext fun q => psM_rr tau lam kap q
  rw [e1, e2] at h
  exact h

/-- Coefficients of the mirrored table on the blocks `g` and `N`. -/
noncomputable def cvM (x : UU K b m r d) (p : Pt K b) : CvNz K b m → ℝ :=
  Sum.elim (fun i => cvA m r * (ide i.2 p * gP (gr2 x i.1) i.2 + (-(b : ℝ)⁻¹) * (dif i.2 p * gQ (gr2 x i.1) i.2 p.1)))
    (fun a => (-rr r) * (ide a p + (-(b : ℝ)⁻¹) * (1 - dif a p)))

lemma measurable_cvM (p : Pt K b) : Measurable fun x : UU K b m r d => cvM x p := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | a
  · exact (((cv_meas_gP i.1 i.2).const_mul _).add
      (((cv_meas_gQ i.1 i.2 p.1).const_mul _).const_mul _)).const_mul _
  · exact measurable_const

lemma cv_dotM (x : UU K b m r d) (p : Pt K b) (y : CvNz K b m → ℝ) :
    dot (cvM x p) y = cvA m r * ∑ h, gP (gr2 x h) p * y (Sum.inl (h, p))
      - cvA m r * (∑ h, (b : ℝ)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ p.1), gQ (gr2 x h) a p.1 * y (Sum.inl (h, a)))
      - rr r * (y (Sum.inr p) - fm (fun a => y (Sum.inr a)) p.1) := by
  rw [dot_sum_type]
  simp only [cvM, Sum.elim_inl, Sum.elim_inr]
  have e1 : dot (fun i : Fin m × Pt K b => cvA m r * (ide i.2 p * gP (gr2 x i.1) i.2
        + (-(b : ℝ)⁻¹) * (dif i.2 p * gQ (gr2 x i.1) i.2 p.1))) (fun i => y (Sum.inl i))
      = cvA m r * ∑ h, (gP (gr2 x h) p * y (Sum.inl (h, p))
          - (b : ℝ)⁻¹ * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ p.1), gQ (gr2 x h) a p.1 * y (Sum.inl (h, a))) := by
    rw [dot_smul_left]
    congr 1
    unfold NetPrice.dot
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e2 : ∀ a : Pt K b, (ide a p * gP (gr2 x h) a + (-(b : ℝ)⁻¹) * (dif a p * gQ (gr2 x h) a p.1)) * y (Sum.inl (h, a))
        = ide a p * (gP (gr2 x h) a * y (Sum.inl (h, a)))
          - (b : ℝ)⁻¹ * (dif a p * (gQ (gr2 x h) a p.1 * y (Sum.inl (h, a)))) := fun a => by ring
    simp only [e2]
    rw [Finset.sum_sub_distrib, sum_ide_mul, ← Finset.mul_sum, sum_dif_mul]
  have e3 : dot (fun a : Pt K b => (-rr r) * (ide a p + (-(b : ℝ)⁻¹) * (1 - dif a p))) (fun a => y (Sum.inr a))
      = (-rr r) * (y (Sum.inr p) - fm (fun a => y (Sum.inr a)) p.1) := by
    rw [dot_smul_left, dot_add_left, dot_smul_left]
    have a1 : dot (fun a => ide a p) (fun a => y (Sum.inr a)) = y (Sum.inr p) := by unfold NetPrice.dot; rw [sum_ide_mul]
    have a2 : dot (fun a => 1 - dif a p) (fun a => y (Sum.inr a)) = ∑ i, y (Sum.inr (p.1, i)) := by
      unfold NetPrice.dot
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · simp [dif]
      · intro k _ hk; simp [dif, hk]
      · simp
    rw [a1, a2, fm]; ring
  rw [e1, e3, Finset.sum_sub_distrib, mul_sub]
  ring

theorem cv_tabM (hb : 1 ≤ b) (tau lam kap : ℝ)
    (q : (UU K b m r d × (Ft K b m r d × Ft K b m r d)) × (CvNx K b m → ℝ)) (p : Pt K b) :
    tabMN tau lam kap (cv_lift q) p
      = dot (cU (fun _ => (1 : ℝ)) (cvM q.1.1) tau (lam * kap) (lam * √(1 - kap ^ 2)) p) q.2 := by
  conv_rhs => rw [cv_split q.2]
  rw [dot_cU_apply, cv_dotM, one_mul]
  unfold tabMN
  rw [cv_ctr hb, cv_leaf hb, cv_tkrh]
  rfl

end
end PubRecord
