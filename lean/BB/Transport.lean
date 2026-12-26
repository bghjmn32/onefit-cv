import BB.Lvl
/-! # Change of encoding -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- A code: a measurable embedding `i` with a measurable left inverse `j`. -/
structure Code (Y Y' : Type*) [MeasurableSpace Y] [MeasurableSpace Y'] where
  i : Y → Y'
  j : Y' → Y
  emb : MeasurableEmbedding i
  mj : Measurable j
  inv : Function.LeftInverse j i

/-- Encodes a standard Borel space into `ℝ`. -/
noncomputable def Code.real (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] : Code Y ℝ where
  i := embeddingReal Y
  j := (measurableEmbedding_embeddingReal Y).invFun
  emb := measurableEmbedding_embeddingReal Y
  mj := (measurableEmbedding_embeddingReal Y).measurable_invFun
  inv := (measurableEmbedding_embeddingReal Y).leftInverse_invFun

section Tr
variable {N K b : ℕ} {Y O Y' O' : Type*} [MeasurableSpace Y] [MeasurableSpace O] [MeasurableSpace Y']
  [MeasurableSpace O'] (cY : Code Y Y') (cO : Code O O')

/-- Encodes the label. -/
def trPt {N : ℕ} {Y Y' : Type*} (f : Y → Y') (z : Fin N × Y) : Fin N × Y' := (z.1, f z.2)
/-- Encodes all labels of a data set. -/
def trDat {N K b : ℕ} {Y Y' : Type*} (f : Y → Y') (d : Pt K b → Fin N × Y) : Pt K b → Fin N × Y' :=
  fun p => trPt f (d p)
/-- The rule: decode the labels, train, then encode the output. -/
def trRule (A : BBRule (Fin N) Y O) : BBRule (Fin N) Y' O' := fun S x => cO.i (A (S.map (trPt cY.j)) x)
/-- The evaluation loss: decode, then score. -/
def trEv (ev : O → Y → ℝ) : O' → Y' → ℝ := fun o y => ev (cO.j o) (cY.j y)
/-- Encodes an observation. -/
def trObs (o : ObsSpace K b (Fin N) Y O) : ObsSpace K b (Fin N) Y' O' :=
  (trDat cY.i o.1, fun k x => cO.i (o.2.1 k x), fun x => cO.i (o.2.2 x))
/-- Encodes a pair (rule, population). -/
noncomputable def trM (M : BBRule (Fin N) Y O × Measure (Fin N × Y)) :
    BBRule (Fin N) Y' O' × Measure (Fin N × Y') := (trRule cY cO M.1, M.2.map (trPt cY.i))

variable {ev : O → Y → ℝ} {A : BBRule (Fin N) Y O} {P : Measure (Fin N × Y)}

omit [MeasurableSpace O] [MeasurableSpace O'] in
lemma trPt_inv (z : Fin N × Y) : trPt cY.j (trPt cY.i z) = z := by
  unfold trPt; rw [cY.inv]

omit [MeasurableSpace O] [MeasurableSpace O'] in
lemma map_inv (S : Multiset (Fin N × Y)) : (S.map (trPt cY.i)).map (trPt cY.j) = S := by
  rw [Multiset.map_map]
  simp [trPt_inv]

lemma trainSet_tr {Y Y' : Type*} (f : Y → Y') (d : Pt K b → Fin N × Y) (k : Fin K) :
    trainSet (trDat f d) k = (trainSet d k).map (trPt f) := by
  unfold trainSet trDat; rw [Multiset.map_map]; rfl

lemma fullSet_tr {Y Y' : Type*} (f : Y → Y') (d : Pt K b → Fin N × Y) :
    fullSet (trDat f d) = (fullSet d).map (trPt f) := by
  unfold fullSet trDat; rw [Multiset.map_map]; rfl

lemma lossOf_tr' (S' : Multiset (Fin N × Y')) (z : Fin N × Y) :
    lossOf (trRule cY cO A) (trEv cY cO ev) S' (trPt cY.i z) = lossOf A ev (S'.map (trPt cY.j)) z := by
  show ev (cO.j (cO.i (A (S'.map (trPt cY.j)) z.1))) (cY.j (cY.i z.2)) = _
  rw [cO.inv, cY.inv]; rfl

lemma lossOf_tr (S : Multiset (Fin N × Y)) (z : Fin N × Y) :
    lossOf (trRule cY cO A) (trEv cY cO ev) (S.map (trPt cY.i)) (trPt cY.i z) = lossOf A ev S z := by
  rw [lossOf_tr', map_inv]

lemma lossTable_tr (d : Pt K b → Fin N × Y) :
    lossTable (lossOf (trRule cY cO A) (trEv cY cO ev)) (trDat cY.i d) = lossTable (lossOf A ev) d := by
  funext p
  unfold lossTable
  rw [trainSet_tr]
  exact lossOf_tr cY cO _ _

lemma obs_tr (d : Pt K b → Fin N × Y) : obs (trRule cY cO A) (trDat cY.i d) = trObs cY cO (obs A d) := by
  unfold obs trObs trRule
  simp only [trainSet_tr, fullSet_tr, map_inv]

lemma tblOf_tr (o : ObsSpace K b (Fin N) Y O) : tblOf (trEv cY cO ev) (trObs cY cO o) = tblOf ev o := by
  funext p
  show ev (cO.j (cO.i (o.2.1 p.1 (o.1 p).1))) (cY.j (cY.i (o.1 p).2)) = _
  rw [cO.inv, cY.inv]; rfl

omit [MeasurableSpace O] [MeasurableSpace O'] in
lemma emb_trPt : MeasurableEmbedding (trPt (N := N) cY.i) := MeasurableEmbedding.id.prodMap cY.emb

lemma measurable_trPt {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] {f : Y → Y'} (hf : Measurable f) :
    Measurable (trPt (N := N) f) := measurable_fst.prodMk (hf.comp measurable_snd)

lemma measurable_trDat {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] {f : Y → Y'} (hf : Measurable f) :
    Measurable (trDat (N := N) (K := K) (b := b) f) :=
  Measurable.of_eval fun p => (measurable_trPt hf).comp (measurable_pi_apply p)

omit [MeasurableSpace O] [MeasurableSpace O'] in
lemma trDat_inv (d : Pt K b → Fin N × Y) : trDat cY.j (trDat cY.i d) = d := by
  funext p; exact trPt_inv cY _

omit [MeasurableSpace O] [MeasurableSpace O'] in
lemma emb_trDat : MeasurableEmbedding (trDat (N := N) (K := K) (b := b) cY.i) := by
  refine MeasurableEmbedding.of_measurable_inverse (measurable_trDat cY.emb.measurable) ?_
    (measurable_trDat cY.mj) (trDat_inv cY)
  have e : range (trDat (N := N) (K := K) (b := b) cY.i) = ⋂ p, {d' | (d' p).2 ∈ range cY.i} := by
    ext d'
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨d, rfl⟩ p; exact ⟨(d p).2, rfl⟩
    · intro h
      choose y hy using h
      exact ⟨fun p => ((d' p).1, y p), funext fun p => Prod.ext rfl (hy p)⟩
  rw [e]
  exact MeasurableSet.iInter fun p =>
    (measurable_snd.comp (measurable_pi_apply p)) cY.emb.measurableSet_range

omit [MeasurableSpace O] [MeasurableSpace O'] in
lemma sampleLaw_tr [IsProbabilityMeasure P] :
    sampleLaw K b (P.map (trPt cY.i)) = (sampleLaw K b P).map (trDat cY.i) := by
  have hm := (emb_trPt (N := N) cY).measurable
  have : IsProbabilityMeasure (P.map (trPt cY.i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  exact (Measure.pi_map_pi (μ := fun _ : Pt K b => P) (f := fun _ => trPt cY.i) fun _ => hm.aemeasurable).symm

lemma foldRisk_tr (d : Pt K b → Fin N × Y) (k : Fin K) :
    foldRisk (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) (trDat cY.i d) k
      = foldRisk (lossOf A ev) P d k := by
  unfold foldRisk
  rw [(emb_trPt cY).integral_map, trainSet_tr]
  exact integral_congr_ae (ae_of_all _ fun z => lossOf_tr cY cO _ _)

lemma Rbar_tr (d : Pt K b → Fin N × Y) :
    Rbar (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) (trDat cY.i d)
      = Rbar (lossOf A ev) P d := by
  unfold Rbar; simp only [foldRisk_tr]

lemma resid_tr (d : Pt K b → Fin N × Y) (p : Pt K b) :
    resid (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) (trDat cY.i d) p
      = resid (lossOf A ev) P d p := by
  unfold resid; rw [lossTable_tr, foldRisk_tr]

lemma mom_tr [IsProbabilityMeasure P] (p q : Pt K b) :
    ∫ x, resid (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) x p
        * resid (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) x q
          ∂sampleLaw K b (P.map (trPt cY.i))
      = ∫ x, resid (lossOf A ev) P x p * resid (lossOf A ev) P x q ∂sampleLaw K b P := by
  rw [sampleLaw_tr, (emb_trDat cY).integral_map]
  simp only [resid_tr]

lemma Dn_tr [IsProbabilityMeasure P] :
    Dn K b (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) = Dn K b (lossOf A ev) P := by
  unfold Dn
  simp only [sq (resid _ _ _ _), mom_tr]

lemma Cn_tr [IsProbabilityMeasure P] :
    Cn K b (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) = Cn K b (lossOf A ev) P := by
  unfold Cn
  simp only [mom_tr]

lemma measurable_trObs : Measurable (trObs (N := N) (K := K) (b := b) cY cO) := by
  refine ((measurable_trDat cY.emb.measurable).comp measurable_fst).prodMk (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun k => Measurable.of_eval fun x => cO.emb.measurable.comp (by fun_prop)
  · exact Measurable.of_eval fun x => cO.emb.measurable.comp (by fun_prop)

lemma Regular.tr (h : Regular K b ev A P) :
    Regular K b (trEv cY cO ev) (trRule cY cO A) (P.map (trPt cY.i)) where
  prob := by
    have := h.prob
    exact (Measure.isProbabilityMeasure_map_iff (emb_trPt cY).measurable.aemeasurable).2 inferInstance
  unif := by
    rw [Measure.map_map measurable_fst (emb_trPt cY).measurable]
    exact h.unif
  meas_obs := by
    have e : (fun d' : Pt K b → Fin N × Y' => obs (trRule cY cO A) d')
        = fun d' => (d', (trObs cY cO (obs A (trDat cY.j d'))).2) := by
      funext d'
      unfold obs trObs trRule
      simp only [trainSet_tr, fullSet_tr]
    show Measurable fun d' : Pt K b → Fin N × Y' => obs (trRule cY cO A) d'
    rw [e]
    exact measurable_id.prodMk (measurable_snd.comp ((measurable_trObs cY cO).comp
      (h.meas_obs.comp (measurable_trDat cY.mj))))
  meas_tgt := by
    have e : Rbar (K := K) (b := b) (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i))
        = fun d' => Rbar (lossOf A ev) P (trDat cY.j d') := by
      funext d'
      unfold Rbar foldRisk
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(emb_trPt cY).integral_map, trainSet_tr]
      exact integral_congr_ae (ae_of_all _ fun z => lossOf_tr' cY cO _ _)
    rw [e]; exact h.meas_tgt.comp (measurable_trDat cY.mj)
  int_loss := fun S' => by
    rw [(emb_trPt cY).integrable_map_iff]
    exact (h.int_loss (S'.map (trPt cY.j))).congr (ae_of_all _ fun z => (lossOf_tr' cY cO S' z).symm)
  int_mom := fun p q => by
    have := h.prob
    rw [sampleLaw_tr, (emb_trDat cY).integrable_map_iff]
    exact (h.int_mom p q).congr (ae_of_all _ fun d => by
      simp only [Function.comp_apply, resid_tr])

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Pulls a confidence set back to the original encoding. -/
def trC (C : Set ((ObsSpace K b (Fin N) Y' O' × 𝒰) × ℝ)) : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ) :=
  {q | ((trObs cY cO q.1.1, q.1.2), q.2) ∈ C}

lemma measurableSet_trC {C : Set ((ObsSpace K b (Fin N) Y' O' × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    MeasurableSet (trC cY cO C) := by
  have h : Measurable fun q : (ObsSpace K b (Fin N) Y O × 𝒰) × ℝ => ((trObs cY cO q.1.1, q.1.2), q.2) :=
    (((measurable_trObs cY cO).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact h hC

omit [MeasurableSpace O] [MeasurableSpace O'] in
lemma prod_tr [IsProbabilityMeasure P] (ν : Measure 𝒰) [SFinite ν] :
    (sampleLaw K b (P.map (trPt cY.i))).prod ν
      = ((sampleLaw K b P).prod ν).map (Prod.map (trDat cY.i) id) := by
  rw [sampleLaw_tr]
  have := Measure.map_prod_map (sampleLaw K b P) ν (emb_trDat (N := N) (K := K) (b := b) cY).measurable
    measurable_id
  rwa [Measure.map_id] at this

lemma cover_tr [IsProbabilityMeasure P] (ν : Measure 𝒰) [SFinite ν]
    (C : Set ((ObsSpace K b (Fin N) Y' O' × 𝒰) × ℝ)) :
    bbCover (trRule cY cO A) (trEv cY cO ev) (P.map (trPt cY.i)) ν C = bbCover A ev P ν (trC cY cO C) := by
  unfold bbCover
  rw [prod_tr, ((emb_trDat cY).prodMap MeasurableEmbedding.id).map_apply]
  congr 1
  ext q
  show ((obs (trRule cY cO A) (trDat cY.i q.1), q.2),
      Rbar (lossOf (trRule cY cO A) (trEv cY cO ev)) (P.map (trPt cY.i)) (trDat cY.i q.1)) ∈ C ↔ _
  rw [obs_tr, Rbar_tr]; rfl

lemma width_tr [IsProbabilityMeasure P] (ν : Measure 𝒰) [SFinite ν]
    (C : Set ((ObsSpace K b (Fin N) Y' O' × 𝒰) × ℝ)) :
    bbWidth (trRule cY cO A) (P.map (trPt cY.i)) ν C = bbWidth A P ν (trC cY cO C) := by
  unfold bbWidth
  rw [prod_tr, ((emb_trDat cY).prodMap MeasurableEmbedding.id).lintegral_map]
  refine lintegral_congr fun q => ?_
  show volume {r : ℝ | ((obs (trRule cY cO A) (trDat cY.i q.1), q.2), r) ∈ C} = _
  rw [obs_tr]; rfl

omit [MeasurableSpace 𝒰] in
lemma trC_rhatI (w : ℝ) :
    trC (𝒰 := 𝒰) cY cO (rhatI K b (trEv cY cO ev) w) = rhatI (X := Fin N) K b ev w := by
  ext q
  show |q.2 - Rhat (tblOf (trEv cY cO ev) (trObs cY cO q.1.1))| ≤ w ↔ |q.2 - Rhat (tblOf ev q.1.1)| ≤ w
  rw [tblOf_tr]

lemma Lvl.tr {σ c ρ : ℝ} {J : ℕ} {M : BBRule (Fin N) Y O × Measure (Fin N × Y)}
    (h : Lvl K b ev σ c ρ J M) : Lvl K b (trEv cY cO ev) σ c ρ J (trM cY cO M) := by
  have := h.reg.prob
  have pull : ∀ B : Set (Pt K b → Fin N × Y'), (sampleLaw K b (M.2.map (trPt cY.i))).real B
      = (sampleLaw K b M.2).real (trDat cY.i ⁻¹' B) := fun B => by
    rw [sampleLaw_tr, measureReal_def, (emb_trDat cY).map_apply, measureReal_def]
  refine ⟨h.reg.tr cY cO, fun p => ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · show MemLp (fun x => lossTable (lossOf (trRule cY cO M.1) (trEv cY cO ev)) x p) 2
      (sampleLaw K b (M.2.map (trPt cY.i)))
    rw [sampleLaw_tr, (emb_trDat cY).memLp_map_measure_iff]
    refine (h.sq p).ae_eq (ae_of_all _ fun d => ?_)
    show _ = lossTable (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (trDat cY.i d) p
    rw [lossTable_tr]
  · show |Dn K b (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (M.2.map (trPt cY.i)) - σ ^ 2| ≤ _
    rw [Dn_tr]; exact h.D
  · show |Cn K b (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (M.2.map (trPt cY.i)) - c * σ ^ 2| ≤ _
    rw [Cn_tr]; exact h.C
  · have h1 := h.cdf j hj
    show |(sampleLaw K b (M.2.map (trPt cY.i))).real _ - _| ≤ ρ
    rw [pull]
    have e : trDat cY.i ⁻¹' {x : Pt K b → Fin N × Y' | Rhat (lossTable (lossOf (trRule cY cO M.1) (trEv cY cO ev)) x)
          - Rbar (lossOf (trRule cY cO M.1) (trEv cY cO ev)) (M.2.map (trPt cY.i)) x
            ≤ denseSeq ℝ j * (σ * √((1 + c) / ((K : ℝ) * b)))}
        = {x : Pt K b → Fin N × Y | Rhat (lossTable (lossOf M.1 ev) x) - Rbar (lossOf M.1 ev) M.2 x
            ≤ denseSeq ℝ j * (σ * √((1 + c) / ((K : ℝ) * b)))} := by
      ext d
      simp only [mem_preimage, mem_ofPred_eq, lossTable_tr, Rbar_tr]
    rw [show (trM cY cO M).1 = trRule cY cO M.1 from rfl, show (trM cY cO M).2 = M.2.map (trPt cY.i) from rfl, e]
    exact h1
  · have h1 := h.dh j hj
    show (sampleLaw K b (M.2.map (trPt cY.i))).real _ ≤ _
    rw [pull]
    have e : trDat cY.i ⁻¹' {x : Pt K b → Fin N × Y' | 1 / ((j : ℝ) + 1) * σ ^ 2
          < |Dhat (lossTable (lossOf (trRule cY cO M.1) (trEv cY cO ev)) x) - σ ^ 2|}
        = {x : Pt K b → Fin N × Y | 1 / ((j : ℝ) + 1) * σ ^ 2 < |Dhat (lossTable (lossOf M.1 ev) x) - σ ^ 2|} := by
      ext d
      simp only [mem_preimage, mem_ofPred_eq, lossTable_tr]
    rw [show (trM cY cO M).1 = trRule cY cO M.1 from rfl, e]
    exact h1

end Tr
end PriceOfTable.BB
