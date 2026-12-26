import PriceLean.Final
import PriceLean.Trunc
/-! # The full loss matrix, training losses included, does not help -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {Z : Type*} {K b : ℕ}

open Classical in
/-- Turns any rule into one that memorises its training points: every point carries an additional
real coordinate, and the reported loss is 0 when that coordinate occurs in the training sample. -/
noncomputable def memo (ℓ : Rule Z) : Rule (Z × ℝ) := fun S z =>
  if z.2 ∈ S.map Prod.snd then 0 else ℓ (S.map Prod.fst) z.1

lemma memo_train (ℓ : Rule Z) (S : Multiset (Z × ℝ)) (z : Z × ℝ) (h : z ∈ S) : memo ℓ S z = 0 := by
  unfold memo; exact ite_eq_left (Multiset.mem_map_of_mem Prod.snd h)

/-- The full loss matrix: loss of the `k`-th model at the `p`-th point, whether or not `p` lies
in fold `k`. -/
def fullLoss (ℓ : Rule Z) (x : Pt K b → Z) : Fin K → Pt K b → ℝ := fun k p => ℓ (trainSet x k) (x p)

/-- Fills in the full matrix from the loss table, with 0 at training entries. -/
def fill (T : Pt K b → ℝ) : Fin K → Pt K b → ℝ := fun k p => if p.1 = k then T p else 0

lemma measurable_fill : Measurable (fill : (Pt K b → ℝ) → _) := by
  refine Measurable.of_eval fun k => Measurable.of_eval fun p => ?_
  unfold fill
  by_cases h : p.1 = k
  · simpa [h] using measurable_pi_apply p
  · simp [h]

lemma fullLoss_eq_fill {ℓ : Rule Z} (h0 : ∀ S z, z ∈ S → ℓ S z = 0) (x : Pt K b → Z) :
    fullLoss ℓ x = fill (lossTable ℓ x) := by
  funext k p
  unfold fill
  by_cases h : p.1 = k
  · subst h; simp [fullLoss, lossTable]
  · rw [ite_eq_right h]
    exact h0 _ _ (Multiset.mem_map_of_mem x (by simpa [outFold] using h))

section Full
variable [MeasurableSpace Z] {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Law of the full loss matrix. -/
noncomputable def fullLaw (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : Measure (Fin K → Pt K b → ℝ) :=
  (sampleLaw K b P).map (fullLoss ℓ)

/-- Coverage of a confidence set that reads the full loss matrix, possibly with an independent
seed. -/
noncomputable def coverageFull (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Fin K → Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ :=
  ((sampleLaw K b P).prod ν).real {q | ((fullLoss ℓ q.1, q.2), Rbar ℓ P q.1) ∈ C}

/-- Expected width of a confidence set that reads the full loss matrix. -/
noncomputable def meanWidthFull (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Fin K → Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((fullLoss ℓ q.1, q.2), r) ∈ C} ∂((sampleLaw K b P).prod ν)

/-- Rewrites a confidence set that reads the full matrix as one that reads only the loss table. -/
def fillPre (C : Set (((Fin K → Pt K b → ℝ) × 𝒰) × ℝ)) : Set (((Pt K b → ℝ) × 𝒰) × ℝ) :=
  {q | ((fill q.1.1, q.1.2), q.2) ∈ C}

lemma measurableSet_fillPre {C : Set (((Fin K → Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    MeasurableSet (fillPre C) := by
  have : Measurable fun q : ((Pt K b → ℝ) × 𝒰) × ℝ => ((fill q.1.1, q.1.2), q.2) :=
    ((measurable_fill.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact this hC

lemma coverageFull_eq {ℓ : Rule Z} (h0 : ∀ S z, z ∈ S → ℓ S z = 0) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Fin K → Pt K b → ℝ) × 𝒰) × ℝ)) :
    coverageFull K b ℓ P ν C = coverage K b ℓ P ν (fillPre C) := by
  unfold coverageFull coverage fillPre
  simp only [fullLoss_eq_fill h0, mem_ofPred_eq]

lemma meanWidthFull_eq {ℓ : Rule Z} (h0 : ∀ S z, z ∈ S → ℓ S z = 0) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Fin K → Pt K b → ℝ) × 𝒰) × ℝ)) :
    meanWidthFull K b ℓ P ν C = meanWidth K b ℓ P ν (fillPre C) := by
  unfold meanWidthFull meanWidth fillPre
  simp only [fullLoss_eq_fill h0, mem_ofPred_eq]

end Full

section Transfer
variable [MeasurableSpace Z]

/-- The population with an additional independent `N(0,1)` coordinate. -/
noncomputable def lift (P : Measure Z) : Measure (Z × ℝ) := P.prod (gaussianReal 0 1)

instance (P : Measure Z) [IsProbabilityMeasure P] : IsProbabilityMeasure (lift P) := by
  unfold lift; infer_instance

/-- Forgets the additional coordinate of a sample. -/
def forget (x : Pt K b → Z × ℝ) : Pt K b → Z := fun p => (x p).1

lemma forget_mp (P : Measure Z) [IsProbabilityMeasure P] :
    MeasurePreserving (forget (K := K) (b := b)) (sampleLaw K b (lift P)) (sampleLaw K b P) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_fst

omit [MeasurableSpace Z] in
lemma trainSet_forget (x : Pt K b → Z × ℝ) (k : Fin K) :
    (trainSet x k).map Prod.fst = trainSet (forget x) k := by
  unfold trainSet; rw [Multiset.map_map]; rfl

variable {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma snd_notMem_ae (S : Multiset ℝ) : ∀ᵐ z ∂lift P, z.2 ∉ S := by
  have h : ∀ᵐ u ∂gaussianReal 0 1, u ∉ S := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have := (Multiset.finite_toSet S).measure_zero (gaussianReal 0 1)
    exact measure_eq_zero_iff_ae_notMem.1 this
  exact Measure.quasiMeasurePreserving_snd.ae h

omit [IsProbabilityMeasure P] in
lemma memo_new_ae (x : Pt K b → Z × ℝ) (k : Fin K) :
    ∀ᵐ z ∂lift P, memo ℓ (trainSet x k) z = ℓ (trainSet (forget x) k) z.1 := by
  filter_upwards [snd_notMem_ae (P := P) ((trainSet x k).map Prod.snd)] with z hz
  unfold memo; rw [ite_eq_right hz, trainSet_forget]

lemma foldRisk_memo (x : Pt K b → Z × ℝ) (k : Fin K) :
    foldRisk (memo ℓ) (lift P) x k = foldRisk ℓ P (forget x) k := by
  unfold foldRisk
  rw [integral_congr_ae (memo_new_ae (ℓ := ℓ) (P := P) x k)]
  unfold lift
  rw [integral_fun_fst (fun z => ℓ (trainSet (forget x) k) z)]
  simp

lemma Rbar_memo (x : Pt K b → Z × ℝ) : Rbar (memo ℓ) (lift P) x = Rbar ℓ P (forget x) := by
  unfold Rbar; simp only [foldRisk_memo]

lemma clash_null {p q : Pt K b} (h : q ≠ p) :
    sampleLaw K b (lift P) {x | (x q).2 = (x p).2} = 0 := by
  have mE : MeasurableSet {x : Pt K b → Z × ℝ | (x q).2 = (x p).2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have mp := update_mp (K := K) (b := b) (lift P) p
  rw [← mp.measure_preimage mE.nullMeasurableSet, Measure.measure_prod_null (mp.measurable mE)]
  refine ae_of_all _ fun x => ?_
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h0 : lift P (Prod.snd ⁻¹' {(x q).2}) = 0 :=
    Measure.quasiMeasurePreserving_snd.preimage_null (measure_singleton _)
  refine measure_mono_null (fun z hz => ?_) h0
  have hz' : (Function.update x p z q).2 = (Function.update x p z p).2 := by simpa using hz
  rw [Function.update_of_ne h, Function.update_self] at hz'
  exact hz'.symm

lemma table_memo_ae : ∀ᵐ x ∂sampleLaw K b (lift P),
    lossTable (memo ℓ) x = lossTable ℓ (forget x) := by
  have h : ∀ᵐ x ∂sampleLaw K b (lift P), ∀ p q : Pt K b, q ≠ p → (x q).2 ≠ (x p).2 := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    by_cases hq : q = p
    · exact ae_of_all _ fun x h => (h hq).elim
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (clash_null (P := P) hq)] with x hx _
      exact hx
  filter_upwards [h] with x hx
  funext p
  unfold lossTable memo
  have : (x p).2 ∉ (trainSet x p.1).map Prod.snd := by
    unfold trainSet
    simp only [Multiset.mem_map, not_exists, not_and, forall_exists_index, and_imp]
    rintro z q hq rfl
    have hq' : q.1 ≠ p.1 := by simpa [outFold] using hq
    exact hx p q fun h => hq' (h ▸ rfl)
  rw [ite_eq_right this, trainSet_forget]; rfl

lemma resid_memo_ae (p : Pt K b) : ∀ᵐ x ∂sampleLaw K b (lift P),
    resid (memo ℓ) (lift P) x p = resid ℓ P (forget x) p := by
  filter_upwards [table_memo_ae (ℓ := ℓ) (P := P)] with x hx
  unfold resid; rw [hx, foldRisk_memo]

lemma measurable_table_memo (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) :
    Measurable (lossTable (K := K) (b := b) (memo ℓ)) := by
  classical
  have mf : Measurable (forget (Z := Z) (K := K) (b := b)) := by unfold forget; fun_prop
  refine Measurable.of_eval fun p => ?_
  have e : (fun x : Pt K b → Z × ℝ => lossTable (memo ℓ) x p) = fun x =>
      if ∃ q ∈ outFold K b p.1, (x q).2 = (x p).2 then 0 else lossTable ℓ (forget x) p := by
    funext x
    unfold lossTable memo
    rw [trainSet_forget]
    have : (x p).2 ∈ (trainSet x p.1).map Prod.snd ↔ ∃ q ∈ outFold K b p.1, (x q).2 = (x p).2 := by
      unfold trainSet; simp
    simp only [this]; rfl
  rw [e]
  refine Measurable.ite ?_ measurable_const ((measurable_pi_apply p).comp (hℓ.comp mf))
  have : {x : Pt K b → Z × ℝ | ∃ q ∈ outFold K b p.1, (x q).2 = (x p).2}
      = ⋃ q ∈ outFold K b p.1, {x | (x q).2 = (x p).2} := by ext x; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun q _ => measurableSet_eq_fun (by fun_prop) (by fun_prop)

lemma tableLaw_memo (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) :
    tableLaw K b (memo ℓ) (lift P) = tableLaw K b ℓ P := by
  unfold tableLaw
  rw [Measure.map_congr (table_memo_ae (ℓ := ℓ) (P := P)), ← (forget_mp P).map_eq,
    Measure.map_map hℓ (forget_mp P).measurable]
  rfl

section Sets
variable {𝒰 : Type*} [MeasurableSpace 𝒰] {ν : Measure 𝒰} [IsProbabilityMeasure ν]

lemma coverage_memo (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) : coverage K b (memo ℓ) (lift P) ν C = coverage K b ℓ P ν C := by
  unfold coverage
  have mp : MeasurePreserving (Prod.map (forget (Z := Z) (K := K) (b := b)) (id : 𝒰 → 𝒰))
      ((sampleLaw K b (lift P)).prod ν) ((sampleLaw K b P).prod ν) :=
    (forget_mp P).prod (MeasurePreserving.id ν)
  have mS : MeasurableSet {q : (Pt K b → Z) × 𝒰 | ((lossTable ℓ q.1, q.2), Rbar ℓ P q.1) ∈ C} := by
    have : Measurable fun q : (Pt K b → Z) × 𝒰 => ((lossTable ℓ q.1, q.2), Rbar ℓ P q.1) :=
      ((hℓ.comp measurable_fst).prodMk measurable_snd).prodMk (hR.comp measurable_fst)
    exact this hC
  rw [← mp.measureReal_preimage mS.nullMeasurableSet]
  refine measureReal_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (table_memo_ae (ℓ := ℓ) (P := P))] with q hq
  change ((lossTable (memo ℓ) q.1, q.2), Rbar (memo ℓ) (lift P) q.1) ∈ C ↔
    ((lossTable ℓ (forget q.1), q.2), Rbar ℓ P (forget q.1)) ∈ C
  rw [hq, Rbar_memo]

lemma meanWidth_memo (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    meanWidth K b (memo ℓ) (lift P) ν C = meanWidth K b ℓ P ν C := by
  unfold meanWidth
  have mp : MeasurePreserving (Prod.map (forget (Z := Z) (K := K) (b := b)) (id : 𝒰 → 𝒰))
      ((sampleLaw K b (lift P)).prod ν) ((sampleLaw K b P).prod ν) :=
    (forget_mp P).prod (MeasurePreserving.id ν)
  have mf : Measurable fun q : (Pt K b → Z) × 𝒰 => volume {r : ℝ | ((lossTable ℓ q.1, q.2), r) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp ((hℓ.comp measurable_fst).prodMk measurable_snd)
  rw [← mp.lintegral_comp mf]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (table_memo_ae (ℓ := ℓ) (P := P))] with q hq
  change volume {r : ℝ | ((lossTable (memo ℓ) q.1, q.2), r) ∈ C}
    = volume {r : ℝ | ((lossTable ℓ (forget q.1), q.2), r) ∈ C}
  rw [hq]

end Sets

lemma Regular.memo (h : Regular K b ℓ P) : Regular K b (memo ℓ) (lift P) where
  newLoss x k := by
    refine Integrable.congr ?_ ((memo_new_ae (ℓ := ℓ) (P := P) x k).mono fun z hz => hz.symm)
    unfold lift
    exact (h.newLoss (forget x) k).comp_fst _
  loss p := by
    refine MemLp.ae_eq ?_ ((h.loss p).comp_measurePreserving (forget_mp P))
    filter_upwards [table_memo_ae (ℓ := ℓ) (P := P)] with x hx
    simp only [Function.comp_apply, hx]
  resid p := by
    refine MemLp.ae_eq ?_ ((h.resid p).comp_measurePreserving (forget_mp P))
    filter_upwards [resid_memo_ae (ℓ := ℓ) (P := P) p] with x hx
    simp only [Function.comp_apply, hx]
  risk k := by
    have := (forget_mp (K := K) (b := b) P).integrable_comp_of_integrable (h.risk k)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, foldRisk_memo]
  target := by
    have : Rbar (K := K) (b := b) (PriceOfTable.memo ℓ) (lift P) = Rbar ℓ P ∘ forget := by
      funext x; exact Rbar_memo x
    rw [this]; exact h.target.comp (forget_mp P).measurable

lemma integral_forget {f : (Pt K b → Z) → ℝ} (hf : AEStronglyMeasurable f (sampleLaw K b P)) :
    ∫ x, f (forget x) ∂sampleLaw K b (lift P) = ∫ x, f x ∂sampleLaw K b P := by
  have h := (forget_mp (K := K) (b := b) P).map_eq
  rw [← h] at hf ⊢
  exact (integral_map (forget_mp P).measurable.aemeasurable hf).symm

lemma Dn_memo (h : ∀ p : Pt K b, MemLp (fun x => resid ℓ P x p) 2 (sampleLaw K b P)) :
    Dn K b (memo ℓ) (lift P) = Dn K b ℓ P := by
  unfold Dn
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← integral_forget (P := P) ((h p).integrable_sq.aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [resid_memo_ae (ℓ := ℓ) (P := P) p] with x hx
  rw [hx]

lemma Cn_memo (h : ∀ p : Pt K b, MemLp (fun x => resid ℓ P x p) 2 (sampleLaw K b P)) :
    Cn K b (memo ℓ) (lift P) = Cn K b ℓ P := by
  unfold Cn
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rfl
  rw [← integral_forget (P := P) (f := fun x => resid ℓ P x p * resid ℓ P x q)
    ((h p).integrable_mul (h q)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [resid_memo_ae (ℓ := ℓ) (P := P) p, resid_memo_ae (ℓ := ℓ) (P := P) q] with x h1 h2
  rw [h1, h2]

lemma mean_foldRisk_memo (h : Regular K b ℓ P) (k : Fin K) :
    ∫ x, foldRisk (memo ℓ) (lift P) x k ∂sampleLaw K b (lift P)
      = ∫ x, foldRisk ℓ P x k ∂sampleLaw K b P := by
  simp only [foldRisk_memo]
  exact integral_forget (P := P) (f := fun x => foldRisk ℓ P x k) (h.risk k).aestronglyMeasurable

lemma measurable_fullLoss_memo (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) :
    Measurable (fullLoss (K := K) (b := b) (memo ℓ)) := by
  have : fullLoss (K := K) (b := b) (memo ℓ) = fill ∘ lossTable (memo ℓ) := by
    funext x; exact fullLoss_eq_fill (memo_train ℓ) x
  rw [this]; exact measurable_fill.comp (measurable_table_memo hℓ)

lemma fullLaw_memo (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) :
    fullLaw K b (memo ℓ) (lift P) = (tableLaw K b ℓ P).map fill := by
  have : fullLoss (K := K) (b := b) (memo ℓ) = fill ∘ lossTable (memo ℓ) := by
    funext x; exact fullLoss_eq_fill (memo_train ℓ) x
  unfold fullLaw
  rw [this, ← Measure.map_map measurable_fill (measurable_table_memo hℓ)]
  congr 1
  exact tableLaw_memo hℓ

end Transfer

theorem price_full_matrix {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z),
      Measurable (fullLoss (K := K) (b := b) ℓ) ∧ (∀ S z, z ∈ S → ℓ S z = 0) ∧
      ∀ c₀ cs D : ℝ, -1 < c₀ → c₀ ≤ 0 → 0 ≤ cs → cs < mu K b → 0 < D →
      ∃ P : ℝ → ℝ → Measure Z, (∀ c θ, IsProbabilityMeasure (P c θ)) ∧
        ∀ θ : ℝ,
          (∀ c ∈ Icc c₀ cs, Regular K b ℓ (P c θ) ∧ Dn K b ℓ (P c θ) = D ∧ Cn K b ℓ (P c θ) = c * D ∧
            ∀ k, ∫ x, foldRisk ℓ (P c θ) x k ∂sampleLaw K b (P c θ) = θ) ∧
          (∀ c ∈ Icc c₀ cs, ∀ c' ∈ Icc c₀ cs,
            TVLe (fullLaw K b ℓ (P c θ)) (fullLaw K b ℓ (P c' θ)) ε) ∧
          (∀ (α : ℝ) (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
            ∀ C : Set (((Fin K → Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C →
              1 - α ≤ coverageFull K b ℓ (P cs θ) ν C → ∀ c ∈ Icc c₀ cs,
                ENNReal.ofReal (priceWidth ((K : ℝ) * b) α ε cs D)
                  ≤ meanWidthFull K b ℓ (P c θ) ν C) := by
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb hε
  refine ⟨Z × ℝ, inferInstance, memo ℓ, measurable_fullLoss_memo hℓ, memo_train ℓ, ?_⟩
  intro c₀ cs D h₀ hc₀ hcs₀ hcs hD
  obtain ⟨P, pP, G⟩ := H c₀ cs D h₀ hc₀ hcs₀ hcs hD
  refine ⟨fun c θ => lift (P c θ), fun c θ => inferInstance, fun θ => ?_⟩
  obtain ⟨g1, g2, -, -, g5, -, -⟩ := G θ
  have hcsI : cs ∈ Icc c₀ cs := ⟨hc₀.trans hcs₀, le_rfl⟩
  refine ⟨fun c hc => ?_, fun c hc c' hc' => ?_, fun α 𝒰 _ ν _ C hC hcov c hc => ?_⟩
  · obtain ⟨r, d, e, m⟩ := g1 c hc
    exact ⟨r.memo, (Dn_memo r.resid).trans d, (Cn_memo r.resid).trans e,
      fun k => (mean_foldRisk_memo r k).trans (m k)⟩
  · rw [fullLaw_memo hℓ, fullLaw_memo hℓ]
    exact (g2 c hc c' hc').map measurable_fill
  · have mC := measurableSet_fillPre hC
    rw [coverageFull_eq (memo_train ℓ), coverage_memo hℓ (g1 cs hcsI).1.target mC] at hcov
    rw [meanWidthFull_eq (memo_train ℓ), meanWidth_memo hℓ mC]
    exact g5 α 𝒰 _ ν inferInstance _ mC hcov c hc

end PriceOfTable
