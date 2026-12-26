import PolyPrice.LeafE
/-! # Leaf noise on the hard side -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

lemma lf_zip {S X Y : Type*} [Fintype S] [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (q : (S → X) × (S → Y)) s => (q.1 s, q.2 s))
      ((Measure.pi fun _ : S => μ).prod (Measure.pi fun _ : S => ν)) (Measure.pi fun _ : S => μ.prod ν) :=
  (measurePreserving_arrowProdEquivProdArrow X Y S (fun _ => μ) (fun _ => ν)).symm

section
variable {K b d : ℕ}

/-- Normalised fold sums `β_k = b^{-1/2} ∑_i B_{(k,i)}`. -/
noncomputable def fs (B : Pt K b → Fin d → ℝ) (k : Fin K) (j : Fin d) : ℝ := (√(b : ℝ))⁻¹ * ∑ i, B (k, i) j

@[fun_prop] lemma measurable_fs : Measurable (fs : (Pt K b → Fin d → ℝ) → Fin K → Fin d → ℝ) := by
  unfold fs; fun_prop

lemma mp_fs (hb : 1 ≤ b) : MeasurePreserving (fs : (Pt K b → Fin d → ℝ) → Fin K → Fin d → ℝ)
    (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Fin K) (Fin d)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨measurable_fs, ?_⟩
  have h := map_orth (ι := Pt K b) (τ := Fin K) (κ := Fin d) (fun k p => if p.1 = k then (√(b : ℝ))⁻¹ else 0)
    (fun k l => by
      unfold NetPrice.dot
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
      · by_cases h : k = l
        · subst h
          simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_inv, Real.mul_self_sqrt hb'.le, mul_inv_cancel₀ hb'.ne']
        · simp [h]
      · intro k' _ hk'; simp [hk']
      · simp)
  rw [← h]
  congr 1
  funext B k j
  unfold fs
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp only [ite_true]; rw [Finset.mul_sum]
  · intro k' _ hk'; simp [hk']
  · simp

/-- Keeps the fold averages and replaces the within-fold deviations. -/
noncomputable def rf (B X : Pt K b → Fin d → ℝ) (p : Pt K b) (j : Fin d) : ℝ :=
  (b : ℝ)⁻¹ * ∑ i, B (p.1, i) j + (X p j - (b : ℝ)⁻¹ * ∑ i, X (p.1, i) j)

lemma rf_eq (hb : 1 ≤ b) (B X : Pt K b → Fin d → ℝ) : rf B X = reY (fs B) X := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  funext p j
  unfold rf reY fs
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hb'.le]

lemma mp_rf (hb : 1 ≤ b) : MeasurePreserving (fun q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => rf q.1 q.2)
    ((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))) (gaussCoord (Pt K b) (Fin d)) := by
  have h1 : MeasurePreserving (fun q : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => reY q.1 q.2)
      ((gaussCoord (Fin K) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))) (gaussCoord (Pt K b) (Fin d)) :=
    ⟨measurable_reY, map_reY hb⟩
  have h2 := h1.comp ((mp_fs (K := K) (d := d) hb).prod (MeasurePreserving.id (gaussCoord (Pt K b) (Fin d))))
  have e : (fun q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => rf q.1 q.2)
      = (fun q : (Fin K → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => reY q.1 q.2) ∘ Prod.map fs id := by
    funext q; exact rf_eq hb q.1 q.2
  rw [e]; exact h2

lemma rf_sum (hb : 1 ≤ b) (B X : Pt K b → Fin d → ℝ) (l : Fin K) (j : Fin d) :
    ∑ i, rf B X (l, i) j = ∑ i, B (l, i) j := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold rf
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp; ring

lemma wv_rf (hb : 1 ≤ b) (c : ℝ) (B X : Pt K b → Fin d → ℝ) (k : Fin K) : wv c (rf B X) k = wv c B k := by
  funext j
  unfold wv
  rw [sum_off k fun a => rf B X a j, sum_off k fun a => B a j]
  simp only [rf_sum hb]

end

section
variable {K b m r d : ℕ}

/-- In every slot, keeps the fold averages of `B` and replaces the within-fold deviations. -/
noncomputable def nwH (q : Fl K b m r d × Ft K b m r d) : Fl K b m r d :=
  ((q.1.1.1, (fun σ => rf (q.1.1.2.1 σ) (q.2 σ), q.1.1.2.2)), q.1.2)

lemma mp_rfs (hb : 1 ≤ b) : MeasurePreserving (fun (q : Ft K b m r d × Ft K b m r d) σ => rf (q.1 σ) (q.2 σ))
    ((ftM K b m r d).prod (ftM K b m r d)) (ftM K b m r d) := by
  have h1 := lf_zip (S := Sl m r) (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d))
  have h2 : MeasurePreserving (fun (G : Sl m r → (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ)) σ => rf (G σ).1 (G σ).2)
      (Measure.pi fun _ : Sl m r => (gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)))
      (Measure.pi fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)) :=
    measurePreserving_pi (fun _ : Sl m r => (gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d)))
      (fun _ => gaussCoord (Pt K b) (Fin d)) fun _ => mp_rf hb
  exact h2.comp h1

lemma mp_nwH (hb : 1 ≤ b) : MeasurePreserving (nwH : Fl K b m r d × Ft K b m r d → _)
    ((flM K b m r d).prod (ftM K b m r d)) (flM K b m r d) := by
  have h1 := mp_x ((ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d)))
    ((Measure.pi fun _ : Fin m => gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b)))) (ftM K b m r d)
  have h2 := measurePreserving_prodAssoc (ftM K b m r d) ((ftM K b m r d).prod (ftM K b m r d)) (ftM K b m r d)
  have h3 := mp_x (ftM K b m r d) (ftM K b m r d) (ftM K b m r d)
  have h4 := ((mp_rfs (K := K) (m := m) (r := r) (d := d) hb).prod (MeasurePreserving.id (ftM K b m r d))).comp h3
  have h5 := (MeasurePreserving.id (ftM K b m r d)).prod h4
  exact ((h5.comp h2).prod (MeasurePreserving.id _)).comp h1

lemma yy_nwH (hb : 1 ≤ b) (f : Fl K b m r d) (X : Ft K b m r d) (h : Fin m) (s : Fin r) (k : Fin K) (p : Pt K b) :
    yy (nwH (f, X)) h s k p = yy f h s k p := by
  have : wv (cw K b d) ((nwH (f, X)).1.2.1 (h, s)) k = wv (cw K b d) (f.1.2.1 (h, s)) k := wv_rf hb _ _ _ _
  unfold yy
  rw [this]; rfl

lemma vv_nwH (hb : 1 ≤ b) (f : Fl K b m r d) (X : Ft K b m r d) (h : Fin m) (s : Fin r) (k : Fin K) :
    vv (nwH (f, X)) h s k = vv f h s k := by
  unfold vv
  simp only [yy_nwH hb]; rfl

lemma ctr_nwH (hb : 1 ≤ b) (f : Fl K b m r d) (X : Ft K b m r d) (p : Pt K b) : ctr (nwH (f, X)) p = ctr f p := by
  unfold ctr
  simp only [yy_nwH hb]; rfl

lemma fm_lY (v : Sl m r → Fin K → Fin d → ℝ) (X : Ft K b m r d) (k : Fin K) :
    fm (lY v X) k = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ s, dot (v (h, s) k) (fun j => (b : ℝ)⁻¹ * ∑ i, X (h, s) (k, i) j) := by
  unfold fm lY
  simp only [dot_smul_right, dot_sum_right]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]

lemma leaf_nwH (hb : 1 ≤ b) (f : Fl K b m r d) (X : Ft K b m r d) (p : Pt K b) :
    leaf true (nwH (f, X)) p = fm (leaf true f) p.1 + (lY (vF f) X p - fm (lY (vF f) X) p.1) := by
  have e1 : leaf true f = lY (vF f) f.1.2.1 := rfl
  have e2 : leaf true (nwH (f, X)) p = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ s,
      dot (vF f (h, s) p.1) (rf (f.1.2.1 (h, s)) (X (h, s)) p) := by
    unfold leaf
    simp only [vv_nwH hb]; rfl
  rw [e1, e2, fm_lY, fm_lY]
  unfold lY
  rw [← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e3 : rf (f.1.2.1 (h, s)) (X (h, s)) p = fun j => (b : ℝ)⁻¹ * ∑ i, f.1.2.1 (h, s) (p.1, i) j
      + (X (h, s) p j + (-1) * ((b : ℝ)⁻¹ * ∑ i, X (h, s) (p.1, i) j)) := by
    funext j; unfold rf; ring
  rw [e3, dot_add_right, dot_add_right, dot_smul_right (-1)]
  ring

/-- Post-processing on the hard side: (table, target). -/
noncomputable def psH (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) : (Pt K b → ℝ) × ℝ :=
  (fun p => ctr q.1 p + fm (leaf true q.1) p.1 + (q.2 p - fm q.2 p.1) + tau * q.1.2.2.1 p + lam * tk p.1 (rh kap q.1),
    tgt lam kap q.1)

lemma measurable_psH (tau lam kap : ℝ) : Measurable (psH tau lam kap : Fl K b m r d × (Pt K b → ℝ) → _) := by
  refine Measurable.prodMk (Measurable.of_eval fun p => ?_) ((measurable_tgt lam kap).comp measurable_fst)
  have h1 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => ctr q.1 p := (measurable_ctr p).comp measurable_fst
  have h2 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => fm (leaf true q.1) p.1 := by
    unfold fm
    exact (Finset.measurable_sum _ fun i _ => (measurable_leaf true ((p.1, i) : Pt K b)).comp measurable_fst).const_mul _
  have h3 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => tk p.1 (rh kap q.1) :=
    (measurable_tkrh kap p.1).comp measurable_fst
  have h4 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.2 p - fm q.2 p.1 := by unfold fm; fun_prop
  have h5 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.1.2.2.1 p := by fun_prop
  exact (((h1.add h2).add h4).add (h5.const_mul _)).add (h3.const_mul _)

lemma fm_mul (c : ℝ) (e : Pt K b → ℝ) (k : Fin K) : fm (fun p => c * e p) k = c * fm e k := by
  unfold fm; rw [← Finset.mul_sum]; ring

end

theorem leaf_hard : LeafHardStmt := by
  intro K r hK hr
  refine ⟨√(8 * lenC r), Real.sqrt_nonneg _, fun tau lam kap m b d hm hb hd => ?_⟩
  have h := leaf_core hK hr hm hb hd (measurable_psH (K := K) (b := b) (m := m) (r := r) (d := d) tau lam kap)
  have mT : Measurable fun f : Fl K b m r d => (tab true tau lam kap f, tgt lam kap f) :=
    (measurable_tab true tau lam kap).prodMk (measurable_tgt lam kap)
  have e1 : ((flM K b m r d).prod (ftM K b m r d)).map (fun q => psH tau lam kap (q.1, lY (vF q.1) q.2))
      = (flM K b m r d).map fun f => (tab true tau lam kap f, tgt lam kap f) := by
    have hp := mp_nwH (K := K) (b := b) (m := m) (r := r) (d := d) hb
    conv_rhs => rw [← hp.map_eq]
    rw [Measure.map_map mT hp.measurable]
    congr 1
    funext q
    obtain ⟨f, X⟩ := q
    refine Prod.ext (funext fun p => ?_) rfl
    simp only [Function.comp, tab_eq, psH]
    rw [leaf_nwH hb, ctr_nwH hb, ← add_assoc]
    rfl
  have e2 : (fun q : Fl K b m r d × (Pt K b → ℝ) => psH tau lam kap (q.1, fun p => rr r * q.2 p))
      = fun q => (tabH tau lam kap q, tgt lam kap q.1) := by
    funext q
    refine Prod.ext (funext fun p => ?_) rfl
    simp only [psH, tabH, fm_mul, mul_sub]
  rw [e1, e2] at h
  exact h

end PolyPrice
