import PriceLean.LimitPair
/-! # Balanced mixtures of two classes -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section Pop
variable {ι : Type*} [Fintype ι]

/-- Two classes of weight one half each: one is `P`, the other is `P` with every point negated. -/
noncomputable def twoClass (P : Measure (ℝ × (ι → ℝ))) : Measure (ℝ × (ι → ℝ)) :=
  (2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • P.map fun z => -z

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The sign that belongs to the coin. -/
def csg (u : Bool) : ℝ := if u then 1 else -1

lemma measurable_sgsmul : Measurable fun q : Bool × (ℝ × (ι → ℝ)) => csg q.1 • q.2 :=
  ((measurable_from_top (f := csg)).comp measurable_fst).smul measurable_snd

lemma measurable_negz : Measurable fun z : ℝ × (ι → ℝ) => -z := continuous_neg.measurable

lemma coin_map (P : Measure (ℝ × (ι → ℝ))) [IsProbabilityMeasure P] :
    (coin.prod P).map (fun q => csg q.1 • q.2) = twoClass P := by
  have m1 : ∀ u : Bool, Measurable (Prod.mk u : ℝ × (ι → ℝ) → Bool × (ℝ × (ι → ℝ))) := fun u => measurable_prodMk_left
  have e : ∀ u : Bool, ((Measure.dirac u).prod P).map (fun q => csg q.1 • q.2) = P.map fun z => csg u • z := fun u => by
    rw [Measure.dirac_prod, Measure.map_map measurable_sgsmul (m1 u)]; rfl
  unfold coin twoClass
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.map_add _ _ measurable_sgsmul,
    Measure.map_smul, Measure.map_smul, e, e]
  have e1 : (fun z : ℝ × (ι → ℝ) => csg true • z) = id := by funext z; simp [csg]
  have e2 : (fun z : ℝ × (ι → ℝ) => csg false • z) = fun z => -z := by funext z; simp [csg]
  rw [e1, e2, Measure.map_id]
  all_goals exact measurable_sgsmul.aemeasurable

instance (P : Measure (ℝ × (ι → ℝ))) [IsProbabilityMeasure P] : IsProbabilityMeasure (twoClass P) := by
  rw [← coin_map]
  exact (Measure.isProbabilityMeasure_map_iff measurable_sgsmul.aemeasurable).2 inferInstance

lemma integral_twoClass {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P] {g : ℝ × (ι → ℝ) → ℝ} (mg : Measurable g)
    (hg : ∀ z, g (-z) = g z) : ∫ z, g z ∂twoClass P = ∫ z, g z ∂P := by
  have e : ∀ q : Bool × (ℝ × (ι → ℝ)), g (csg q.1 • q.2) = g q.2 := by
    rintro ⟨u, z⟩
    cases u
    · simp [csg, hg]
    · simp [csg]
  rw [← coin_map, integral_map measurable_sgsmul.aemeasurable mg.aestronglyMeasurable]
  simp only [e]
  have h : (coin.prod P).map Prod.snd = P := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  conv_rhs => rw [← h]
  rw [integral_map measurable_snd.aemeasurable mg.aestronglyMeasurable]

lemma twoClass_mean_zero {P : Measure (ℝ × (ι → ℝ))} {g : ℝ × (ι → ℝ) → ℝ} (mg : Measurable g) (hi : Integrable g P)
    (hg : ∀ z, g (-z) = -g z) : ∫ z, g z ∂twoClass P = 0 := by
  have i2 : Integrable g (P.map fun z => -z) := by
    rw [integrable_map_measure mg.aestronglyMeasurable measurable_negz.aemeasurable]
    exact hi.neg.congr (ae_of_all _ fun z => (hg z).symm)
  unfold twoClass
  rw [integral_add_measure (hi.smul_measure (by simp)) (i2.smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_map measurable_negz.aemeasurable mg.aestronglyMeasurable]
  simp only [hg, integral_neg, smul_neg, add_neg_cancel]

/-- The rule does not see the negation of whole points: multiplying training points by individual
signs `±1`, or the test point by `±1`, leaves the loss unchanged. -/
structure SignInv (ℓ : Rule (ℝ × (ι → ℝ))) : Prop where
  train : ∀ (M : Multiset (Bool × (ℝ × (ι → ℝ)))) z, ℓ (M.map fun q => csg q.1 • q.2) z = ℓ (M.map Prod.snd) z
  test : ∀ S z, ℓ S (-z) = ℓ S z

variable {K b : ℕ} {ℓ : Rule (ℝ × (ι → ℝ))}

/-- Multiplies every point by its own sign. -/
def flipS (u : Pt K b → Bool) (x : Pt K b → ℝ × (ι → ℝ)) : Pt K b → ℝ × (ι → ℝ) := fun p => csg (u p) • x p

omit [Fintype ι] in
lemma SignInv.trainSet (h : SignInv ℓ) (u : Pt K b → Bool) (x : Pt K b → ℝ × (ι → ℝ)) (k : Fin K) (z : ℝ × (ι → ℝ)) :
    ℓ (trainSet (flipS u x) k) z = ℓ (PriceOfTable.trainSet x k) z := by
  have e1 : PriceOfTable.trainSet (flipS u x) k
      = ((outFold K b k).val.map fun p => (u p, x p)).map fun q => csg q.1 • q.2 := by
    rw [PriceOfTable.trainSet, Multiset.map_map]; rfl
  have e2 : PriceOfTable.trainSet x k = ((outFold K b k).val.map fun p => (u p, x p)).map Prod.snd := by
    rw [PriceOfTable.trainSet, Multiset.map_map]; rfl
  rw [e1, e2, h.train]

omit [Fintype ι] in
lemma SignInv.atSign (h : SignInv ℓ) (S : Multiset (ℝ × (ι → ℝ))) (u : Bool) (z : ℝ × (ι → ℝ)) :
    ℓ S (PriceOfTable.csg u • z) = ℓ S z := by
  cases u
  · simpa [PriceOfTable.csg] using h.test S z
  · simp [PriceOfTable.csg]

omit [Fintype ι] in
lemma SignInv.table (h : SignInv ℓ) (u : Pt K b → Bool) (x : Pt K b → ℝ × (ι → ℝ)) :
    lossTable ℓ (flipS u x) = lossTable ℓ x := by
  funext p
  unfold lossTable
  rw [h.trainSet]
  exact h.atSign _ _ _

lemma SignInv.fold (h : SignInv ℓ) (mz : ∀ S, Measurable (ℓ S)) (P : Measure (ℝ × (ι → ℝ))) [IsProbabilityMeasure P]
    (u : Pt K b → Bool) (x : Pt K b → ℝ × (ι → ℝ)) (k : Fin K) :
    foldRisk ℓ (twoClass P) (flipS u x) k = foldRisk ℓ P x k := by
  unfold foldRisk
  simp only [h.trainSet]
  exact integral_twoClass (mz _) (h.test _)

lemma measurable_flipS : Measurable fun q : (Pt K b → Bool) × (Pt K b → ℝ × (ι → ℝ)) => flipS q.1 q.2 := by
  refine Measurable.of_eval fun p => ?_
  have m1 : Measurable fun q : (Pt K b → Bool) × (Pt K b → ℝ × (ι → ℝ)) => (q.1 p, q.2 p) :=
    ((measurable_pi_apply p).comp measurable_fst).prodMk ((measurable_pi_apply p).comp measurable_snd)
  exact (measurable_sgsmul (ι := ι)).comp m1

lemma sampleLaw_twoClass (P : Measure (ℝ × (ι → ℝ))) [IsProbabilityMeasure P] :
    sampleLaw K b (twoClass P) = ((Measure.pi fun _ : Pt K b => coin).prod (sampleLaw K b P)).map fun q => flipS q.1 q.2 := by
  have mf := measurable_flipS (K := K) (b := b) (ι := ι)
  have inst : ∀ _ : Pt K b, SigmaFinite ((coin.prod P).map fun q => csg q.1 • q.2) := fun _ => by
    rw [coin_map]; infer_instance
  have e1 : sampleLaw K b (twoClass P)
      = (Measure.pi fun _ : Pt K b => coin.prod P).map fun w p => csg (w p).1 • (w p).2 := by
    unfold sampleLaw
    rw [← coin_map]
    exact (Measure.pi_map_pi (hμ := inst) fun _ => measurable_sgsmul.aemeasurable).symm
  have e2 := (measurePreserving_arrowProdEquivProdArrow Bool (ℝ × (ι → ℝ)) (Pt K b) (fun _ => coin) (fun _ => P)).map_eq
  rw [e1]
  unfold sampleLaw
  rw [← e2, Measure.map_map mf (MeasurableEquiv.arrowProdEquivProdArrow Bool (ℝ × (ι → ℝ)) (Pt K b)).measurable]
  rfl

lemma twoClass_map {E : Type*} [MeasurableSpace E] {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P]
    {F G : (Pt K b → ℝ × (ι → ℝ)) → E} (mF : Measurable F) (mG : Measurable G) (h : ∀ u x, F (flipS u x) = G x) :
    (sampleLaw K b (twoClass P)).map F = (sampleLaw K b P).map G := by
  have mf := measurable_flipS (K := K) (b := b) (ι := ι)
  have e : (F ∘ fun q : (Pt K b → Bool) × (Pt K b → ℝ × (ι → ℝ)) => flipS q.1 q.2) = G ∘ Prod.snd := by
    funext q; exact h q.1 q.2
  rw [sampleLaw_twoClass, Measure.map_map mF mf, e, ← Measure.map_map mG measurable_snd, Measure.map_snd_prod, measure_univ,
    one_smul]

lemma twoClass_integral {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P] {F G : (Pt K b → ℝ × (ι → ℝ)) → ℝ}
    (mF : Measurable F) (mG : Measurable G) (h : ∀ u x, F (flipS u x) = G x) :
    ∫ x, F x ∂sampleLaw K b (twoClass P) = ∫ x, G x ∂sampleLaw K b P := by
  have e1 := integral_map (μ := sampleLaw K b (twoClass P)) mF.aemeasurable
    (measurable_id (α := ℝ)).aestronglyMeasurable
  have e2 := integral_map (μ := sampleLaw K b P) mG.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
  simp only [id] at e1 e2
  rw [← e1, ← e2, twoClass_map mF mG h]

variable (h : SignInv ℓ) (mz : ∀ S, Measurable (ℓ S)) (mT : Measurable (lossTable (K := K) (b := b) ℓ)) (hb : 1 ≤ b)
  (P : Measure (ℝ × (ι → ℝ))) [IsProbabilityMeasure P]
include h mz mT hb

lemma twoClass_EJJ (p q : Pt K b) : ∫ x, resid ℓ (twoClass P) x p * resid ℓ (twoClass P) x q ∂sampleLaw K b (twoClass P)
    = ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P := by
  have mJ : ∀ (Q : Measure (ℝ × (ι → ℝ))) (_ : IsProbabilityMeasure Q) p,
      Measurable fun x : Pt K b → ℝ × (ι → ℝ) => resid ℓ Q x p := fun Q _ p =>
    ((measurable_pi_apply p).comp mT).sub (measurable_foldRisk_gen hb mT p.1)
  have e : ∀ u x (p : Pt K b), resid ℓ (twoClass P) (flipS u x) p = resid ℓ P x p := fun u x p => by
    unfold resid; rw [h.table, h.fold mz]
  exact twoClass_integral ((mJ _ inferInstance p).mul (mJ _ inferInstance q)) ((mJ _ inferInstance p).mul (mJ _ inferInstance q))
    fun u x => by rw [e, e]

lemma twoClass_Dn : Dn K b ℓ (twoClass P) = Dn K b ℓ P := by
  unfold Dn
  simp only [pow_two, twoClass_EJJ h mz mT hb P]

lemma twoClass_Cn : Cn K b ℓ (twoClass P) = Cn K b ℓ P := by
  unfold Cn
  simp only [twoClass_EJJ h mz mT hb P]

lemma twoClass_joint : jointLaw K b ℓ (twoClass P) = jointLaw K b ℓ P := by
  unfold jointLaw
  refine twoClass_map (mT.prodMk (measurable_Rbar_gen hb mT)) (mT.prodMk (measurable_Rbar_gen hb mT)) fun u x => ?_
  unfold Rbar
  simp only [h.table, h.fold mz]

omit mz hb in
lemma twoClass_table : tableLaw K b ℓ (twoClass P) = tableLaw K b ℓ P :=
  twoClass_map mT mT fun u x => h.table u x

lemma twoClass_err : (sampleLaw K b (twoClass P)).map (fun x => Rhat (lossTable ℓ x) - Rbar ℓ (twoClass P) x)
    = (sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x := by
  refine twoClass_map ((measurable_Rhat.comp mT).sub (measurable_Rbar_gen hb mT))
    ((measurable_Rhat.comp mT).sub (measurable_Rbar_gen hb mT)) fun u x => ?_
  unfold Rbar
  simp only [h.table, h.fold mz]

omit mz hb in
lemma twoClass_memLp (p : Pt K b) (hP : MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b (twoClass P)) := by
  have m1 : Measurable fun x : Pt K b → ℝ × (ι → ℝ) => lossTable ℓ x p := (measurable_pi_apply p).comp mT
  have e := twoClass_map (P := P) m1 m1 fun u x => by rw [h.table]
  have a := memLp_map_measure_iff (μ := sampleLaw K b (twoClass P)) (p := 2) (f := fun x => lossTable ℓ x p) (g := (id : ℝ → ℝ))
    measurable_id.aestronglyMeasurable m1.aemeasurable
  have c := memLp_map_measure_iff (μ := sampleLaw K b P) (p := 2) (f := fun x => lossTable ℓ x p) (g := (id : ℝ → ℝ))
    measurable_id.aestronglyMeasurable m1.aemeasurable
  exact a.1 (by rw [e]; exact c.2 hP)

omit mz hb in
lemma twoClass_dhat (s : ℝ) : (sampleLaw K b (twoClass P)).real {x | s < |Dhat (lossTable ℓ x) - 1|}
    = (sampleLaw K b P).real {x | s < |Dhat (lossTable ℓ x) - 1|} := by
  have mD : MeasurableSet {T : Pt K b → ℝ | s < |Dhat T - 1|} :=
    measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  have e : ∀ Q : Measure (ℝ × (ι → ℝ)), (sampleLaw K b Q).real {x | s < |Dhat (lossTable ℓ x) - 1|}
      = (tableLaw K b ℓ Q).real {T | s < |Dhat T - 1|} := fun Q => by
    unfold tableLaw; rw [map_measureReal_apply mT mD]; rfl
  rw [e, e, twoClass_table h mT P]

omit mT P [IsProbabilityMeasure P] in
theorem LearnerPair.twoClass {η : ℝ} {P₀ P₁ : Measure (ℝ × (ι → ℝ))} (H : LearnerPair K b ℓ η P₀ P₁) :
    LearnerPair K b ℓ η (PriceOfTable.twoClass P₀) (PriceOfTable.twoClass P₁) := by
  have := H.prob₀
  have := H.prob₁
  have mT := H.meas
  exact
    { prob₀ := inferInstance
      prob₁ := inferInstance
      meas := mT
      sq₀ := fun p => twoClass_memLp h mT P₀ p (H.sq₀ p)
      sq₁ := fun p => twoClass_memLp h mT P₁ p (H.sq₁ p)
      D₀ := by rw [twoClass_Dn h mz mT hb]; exact H.D₀
      D₁ := by rw [twoClass_Dn h mz mT hb]; exact H.D₁
      C₀ := by rw [twoClass_Cn h mz mT hb]; exact H.C₀
      C₁ := by rw [twoClass_Cn h mz mT hb]; exact H.C₁
      table := by rw [twoClass_table h mT, twoClass_table h mT]; exact H.table
      err₀ := by rw [twoClass_err h mz mT hb]; exact H.err₀
      err₁ := by rw [twoClass_err h mz mT hb]; exact H.err₁
      hard := by rw [twoClass_joint h mz mT hb, twoClass_table h mT]; exact H.hard
      dhat₀ := fun s => by rw [twoClass_dhat h mT]; exact H.dhat₀ s
      dhat₁ := fun s => by rw [twoClass_dhat h mT]; exact H.dhat₁ s }

end Pop

end PriceOfTable
