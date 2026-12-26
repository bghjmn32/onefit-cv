import PolyPrice.Leaf
/-! # Leaf noise on the easy side -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {K b m r d : ℕ}

/-- Replaces `B'` by a fresh `X`. -/
def nwE (q : Fl K b m r d × Ft K b m r d) : Fl K b m r d := ((q.1.1.1, (q.1.1.2.1, q.2)), q.1.2)

lemma mp_nwE : MeasurePreserving (nwE : Fl K b m r d × Ft K b m r d → _) ((flM K b m r d).prod (ftM K b m r d))
    (flM K b m r d) := by
  have h1 := mp_x ((ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d)))
    ((Measure.pi fun _ : Fin m => gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b)))) (ftM K b m r d)
  have h2 := measurePreserving_prodAssoc (ftM K b m r d) ((ftM K b m r d).prod (ftM K b m r d)) (ftM K b m r d)
  have h3 : MeasurePreserving (Prod.fst : Ft K b m r d × Ft K b m r d → _) ((ftM K b m r d).prod (ftM K b m r d))
    (ftM K b m r d) := measurePreserving_fst
  have h4 := (MeasurePreserving.id (ftM K b m r d)).prod (h3.prod (MeasurePreserving.id (ftM K b m r d)))
  exact ((h4.comp h2).prod (MeasurePreserving.id _)).comp h1

lemma ctr_nwE (f : Fl K b m r d) (X : Ft K b m r d) (p : Pt K b) : ctr (nwE (f, X)) p = ctr f p := rfl

lemma leaf_nwE (f : Fl K b m r d) (X : Ft K b m r d) (p : Pt K b) : leaf false (nwE (f, X)) p = lY (vF f) X p := rfl

lemma rh_nwE (kap : ℝ) (f : Fl K b m r d) (X : Ft K b m r d) : rh kap (nwE (f, X)) = rh kap f := rfl

/-- Post-processing on the easy side. -/
noncomputable def psE (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) (p : Pt K b) : ℝ :=
  ctr q.1 p + q.2 p + tau * q.1.2.2.1 p + lam * tk p.1 (rh kap q.1)

lemma measurable_psE (tau lam kap : ℝ) : Measurable (psE tau lam kap : Fl K b m r d × (Pt K b → ℝ) → _) := by
  refine Measurable.of_eval fun p => ?_
  unfold psE
  have h1 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => ctr q.1 p := (measurable_ctr p).comp measurable_fst
  have h3 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => tk p.1 (rh kap q.1) :=
    (measurable_tkrh kap p.1).comp measurable_fst
  have h4 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.2 p := by fun_prop
  have h5 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.1.2.2.1 p := by fun_prop
  exact ((h1.add h4).add (h5.const_mul _)).add (h3.const_mul _)

end

theorem leaf_easy : LeafEasyStmt := by
  intro K r hK hr
  refine ⟨√(8 * lenC r), Real.sqrt_nonneg _, fun tau lam kap m b d hm hb hd => ?_⟩
  have h := leaf_core hK hr hm hb hd (measurable_psE (K := K) (b := b) (m := m) (r := r) (d := d) tau lam kap)
  have e1 : ((flM K b m r d).prod (ftM K b m r d)).map (fun q => psE tau lam kap (q.1, lY (vF q.1) q.2))
      = (flM K b m r d).map fun f => tab false tau lam kap f := by
    conv_rhs => rw [← (mp_nwE (K := K) (b := b) (m := m) (r := r) (d := d)).map_eq]
    rw [Measure.map_map (measurable_tab false tau lam kap) mp_nwE.measurable]
    congr 1
    funext q p
    simp only [Function.comp, tab_eq]
    rfl
  rw [e1] at h
  exact h

end PolyPrice
