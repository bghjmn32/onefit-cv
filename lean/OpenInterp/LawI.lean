import OpenInterp.Iface
/-! # The law of a sample as an image of labels, normal numbers and coins

Labels are read as Boolean coins. Then the map from the random draws to the sample is injective, hence a measurable
embedding, and every event and every function of the sample, measurable or not, can be read on the draws. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

variable {K b q N : ℕ}

/-! ## The draws -/

/-- A fair Boolean coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

lemma coin_map : coin.map sg = signCoin := by
  have m : Measurable sg := measurable_of_countable _
  have h : ∀ t : Bool, ((2⁻¹ : ℝ≥0∞) • Measure.dirac t).map sg = (2⁻¹ : ℝ≥0∞) • Measure.dirac (sg t) := fun t => by
    rw [Measure.map_smul, Measure.map_dirac' m]
    exact m.aemeasurable
  unfold coin signCoin
  rw [Measure.map_add _ _ m, h, h]
  simp [sg]

instance : IsProbabilityMeasure coin := ⟨by unfold coin; simp [ENNReal.inv_two_add_inv_two]⟩

/-- Independent fair labels, as Boolean coins. -/
noncomputable def coins (K b : ℕ) : Measure (Pt K b → Bool) := Measure.pi fun _ => coin

instance : IsProbabilityMeasure (coins K b) := by unfold coins; infer_instance

/-- The labels. -/
def lab (t : Pt K b → Bool) : Pt K b → ℝ := fun i => sg (t i)

lemma measurable_lab : Measurable (lab (K := K) (b := b)) :=
  Measurable.of_eval fun i => (measurable_of_countable sg).comp (measurable_pi_apply i)

lemma lab_signs (t : Pt K b → Bool) : Signs (lab t) := fun i => sg_cases (t i)

/-- Labels, normal numbers and signs of the features. -/
abbrev Src (K b q : ℕ) := (Pt K b → Bool) × (Pt K b → ℝ) × (Fin q → Pt K b → ℝ)

instance : IsProbabilityMeasure (drawI K b q) := by unfold drawI; infer_instance

/-- Law of all the draws behind a sample. -/
noncomputable def srcI (K b q : ℕ) : Measure (Src K b q) := (coins K b).prod (drawI K b q)

instance : IsProbabilityMeasure (srcI K b q) := by unfold srcI; infer_instance

/-- The sample built from the draws; `pt` builds one data point. -/
def mkI (pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ) (w : Src K b q) (i : Pt K b) : Feat N × ℝ :=
  pt (sg (w.1 i), w.2.1 i, fun u => w.2.2 u i)

section Sample
variable {pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ}

lemma measurable_mkI (mpt : Measurable pt) : Measurable (mkI (K := K) (b := b) pt) := by
  have ms : Measurable sg := measurable_of_countable _
  refine Measurable.of_eval fun i => mpt.comp ?_
  have h1 : Measurable fun w : Src K b q => sg (w.1 i) := ms.comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable fun w : Src K b q => w.2.1 i := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun w : Src K b q => fun u => w.2.2 u i := Measurable.of_eval fun u =>
    (measurable_pi_apply i).comp ((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd))
  exact h1.prodMk (h2.prodMk h3)

lemma srcLaw_eq : srcLaw K b q = (srcI K b q).map (Prod.map lab id) := by
  have h1 : labelLaw K b = (coins K b).map lab := by
    have h := Measure.pi_map_pi (μ := fun _ : Pt K b => coin) (f := fun _ => sg)
      fun _ => (measurable_of_countable sg).aemeasurable
    simp only [coin_map] at h
    exact h.symm
  have h2 := Measure.map_prod_map (coins K b) (drawI K b q) (f := lab) (g := id) measurable_lab measurable_id
  rw [Measure.map_id, ← h1] at h2
  exact h2

/-- **The law of a sample.** -/
theorem sampleLaw_mkI (mpt : Measurable pt) : sampleLaw K b ((ptLaw q).map pt) = (srcI K b q).map (mkI pt) := by
  have h1 := Measure.pi_map_pi (μ := fun _ : Pt K b => ptLaw q) (f := fun _ => pt) fun _ => mpt.aemeasurable
  have m2 : Measurable fun (w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin q → Pt K b → ℝ)) (i : Pt K b) =>
      pt (w.1 i, w.2.1 i, fun u => w.2.2 u i) := by
    refine Measurable.of_eval fun i => mpt.comp ?_
    fun_prop
  have m3 : Measurable (Prod.map lab id : Src K b q → _) := measurable_lab.prodMap measurable_id
  unfold sampleLaw
  rw [← h1]
  have e : (fun (z : Pt K b → ℝ × ℝ × (Fin q → ℝ)) i => pt (z i))
      = (fun (w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin q → Pt K b → ℝ)) (i : Pt K b) =>
          pt (w.1 i, w.2.1 i, fun u => w.2.2 u i))
        ∘ fun z => ((fun j => (z j).1), (fun j => (z j).2.1), fun u j => (z j).2.2 u) := rfl
  rw [e, ← Measure.map_map m2 pi_ptLaw.measurable, pi_ptLaw.map_eq, srcLaw_eq, Measure.map_map m2 m3]
  rfl

/-- Different draws give different data points. -/
def Inj (pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ) : Prop :=
  ∀ (s t : Bool) (g g' : ℝ) (ζ ζ' : Fin q → ℝ), pt (sg s, g, ζ) = pt (sg t, g', ζ') → s = t ∧ g = g' ∧ ζ = ζ'

instance : StandardBorelSpace (Feat N × ℝ) := by
  have h1 : StandardBorelSpace (Fin N → ℝ) := inferInstance
  have h2 : StandardBorelSpace (ℝ × (Fin N → ℝ)) := inferInstance
  have h3 : StandardBorelSpace (ℝ × ℝ × (Fin N → ℝ)) := inferInstance
  exact inferInstanceAs (StandardBorelSpace ((ℝ × ℝ × (Fin N → ℝ)) × ℝ))

instance : StandardBorelSpace (Pt K b → Feat N × ℝ) := inferInstance

instance : StandardBorelSpace (Src K b q) := by
  have h1 : StandardBorelSpace (Pt K b → Bool) := inferInstance
  have h2 : StandardBorelSpace (Pt K b → ℝ) := inferInstance
  have h3 : StandardBorelSpace (Fin q → Pt K b → ℝ) := inferInstance
  have h4 : StandardBorelSpace ((Pt K b → ℝ) × (Fin q → Pt K b → ℝ)) := inferInstance
  exact inferInstanceAs (StandardBorelSpace ((Pt K b → Bool) × (Pt K b → ℝ) × (Fin q → Pt K b → ℝ)))

lemma embed_mkI (mpt : Measurable pt) (inj : Inj pt) : MeasurableEmbedding (mkI (K := K) (b := b) pt) := by
  have cs : MeasurableSpace.CountablySeparated (Pt K b → Feat N × ℝ) := inferInstance
  refine (measurable_mkI mpt).measurableEmbedding fun w w' e => ?_
  have h := fun i => inj _ _ _ _ _ _ (congrFun e i)
  refine Prod.ext (funext fun i => (h i).1) (Prod.ext (funext fun i => (h i).2.1) (funext fun u => funext fun i => ?_))
  exact congrFun (h i).2.2 u

/-- The probability of any event of the sample, measurable or not. -/
lemma real_sample (mpt : Measurable pt) (inj : Inj pt) (S : Set (Pt K b → Feat N × ℝ)) :
    (sampleLaw K b ((ptLaw q).map pt)).real S = (srcI K b q).real (mkI pt ⁻¹' S) := by
  rw [sampleLaw_mkI mpt, measureReal_def, (embed_mkI mpt inj).map_apply, measureReal_def]

section Seed
variable {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]

lemma sample_seed (mpt : Measurable pt) :
    (sampleLaw K b ((ptLaw q).map pt)).prod ν = ((srcI K b q).prod ν).map (Prod.map (mkI pt) id) := by
  have := Measure.map_prod_map (srcI K b q) ν (measurable_mkI mpt) measurable_id
  rw [Measure.map_id] at this
  rw [sampleLaw_mkI mpt, this]

/-- The probability of any event of the sample and the seed. -/
lemma measure_seed (mpt : Measurable pt) (inj : Inj pt) (S : Set ((Pt K b → Feat N × ℝ) × 𝒰)) :
    ((sampleLaw K b ((ptLaw q).map pt)).prod ν) S = ((srcI K b q).prod ν) (Prod.map (mkI pt) id ⁻¹' S) := by
  rw [sample_seed ν mpt, ((embed_mkI mpt inj).prodMap MeasurableEmbedding.id).map_apply]

/-- The expectation of any function of the sample and the seed. -/
lemma lintegral_seed (mpt : Measurable pt) (inj : Inj pt) (F : (Pt K b → Feat N × ℝ) × 𝒰 → ℝ≥0∞) :
    ∫⁻ x, F x ∂((sampleLaw K b ((ptLaw q).map pt)).prod ν) = ∫⁻ w, F (mkI pt w.1, w.2) ∂((srcI K b q).prod ν) := by
  rw [sample_seed ν mpt, ((embed_mkI mpt inj).prodMap MeasurableEmbedding.id).lintegral_map]
  rfl

/-- Move the labels into the seed. -/
noncomputable def mvLab : Src K b q × 𝒰 ≃ᵐ ((Pt K b → ℝ) × (Fin q → Pt K b → ℝ)) × ((Pt K b → Bool) × 𝒰) :=
  (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl 𝒰)).trans MeasurableEquiv.prodAssoc

lemma mp_mvLab : MeasurePreserving (mvLab (K := K) (b := b) (q := q) (𝒰 := 𝒰)) ((srcI K b q).prod ν)
    ((drawI K b q).prod ((coins K b).prod ν)) := by
  have h1 : MeasurePreserving Prod.swap (srcI K b q) ((drawI K b q).prod (coins K b)) := by
    unfold srcI; exact Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc (drawI K b q) (coins K b) ν).comp (h1.prod (MeasurePreserving.id ν))

end Seed
end Sample

/-! ## The good event -/

lemma finite_good : {ζ : Fin q → Pt K b → ℝ | Good ζ}.Finite :=
  (Set.finite_range fun (s : Fin q → Typ K b) u => sv (s u)).subset fun ζ hζ =>
    ⟨fun u => pat (ζ u), funext fun u => sv_pat (hζ.1 u)⟩

lemma measurableSet_good : MeasurableSet {ζ : Fin q → Pt K b → ℝ | Good ζ} := finite_good.measurableSet

lemma gd_good {β : Type*} [Zero β] {ζ : Fin q → Pt K b → ℝ} (h : Good ζ) (o : β) : gd ζ o = o := by
  unfold gd; exact ite_eq_left h

lemma gd_bad {β : Type*} [Zero β] {ζ : Fin q → Pt K b → ℝ} (h : ¬ Good ζ) (o : β) : gd ζ o = 0 := by
  unfold gd; exact ite_eq_right h

/-- Functions that vanish off the good event are measurable as soon as every section is: there are finitely many good
sign matrices. -/
lemma measurable_gd {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] [Zero β] {F : X → (Fin q → Pt K b → ℝ) → β}
    (hF : ∀ ζ, Good ζ → Measurable fun x => F x ζ) :
    Measurable fun c : X × (Fin q → Pt K b → ℝ) => gd c.2 (F c.1 c.2) := by
  intro B hB
  have e : (fun c : X × (Fin q → Pt K b → ℝ) => gd c.2 (F c.1 c.2)) ⁻¹' B
      = (⋃ ζ ∈ {ζ : Fin q → Pt K b → ℝ | Good ζ}, ((fun x => F x ζ) ⁻¹' B) ×ˢ {ζ})
        ∪ (Set.univ ×ˢ {ζ : Fin q → Pt K b → ℝ | Good ζ}ᶜ ∩ {_c | (0 : β) ∈ B}) := by
    ext ⟨x, ζ⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq, exists_prop]
    by_cases h : Good ζ
    · rw [gd_good h]
      constructor
      · intro hx; exact Or.inl ⟨ζ, h, hx, rfl⟩
      · rintro (⟨ζ', _, hx, rfl⟩ | ⟨h', _⟩)
        · exact hx
        · exact absurd h h'
    · rw [gd_bad h]
      constructor
      · intro hx; exact Or.inr ⟨h, hx⟩
      · rintro (⟨ζ', h', _, rfl⟩ | ⟨_, hx⟩)
        · exact absurd h' h
        · exact hx
  rw [e]
  refine (finite_good.measurableSet_biUnion fun ζ hζ => (hF ζ hζ hB).prod (measurableSet_singleton ζ)).union ?_
  exact (MeasurableSet.univ.prod measurableSet_good.compl).inter (MeasurableSet.const _)

/-- The solution of the interpolation equations makes residuals and target continuous. -/
lemma continuous_out (h1 : SolFacts) {a : ℝ} (ha : 0 < a) {ζ : Fin q → Pt K b → ℝ} (hζ : Good ζ) {X : Type*}
    [TopologicalSpace X] {A m v : X → ℝ} {r : X → Pt K b → ℝ} (hA : Continuous A) (A0 : ∀ x, 0 ≤ A x) (hr : Continuous r)
    (hm : Continuous m) (hv : Continuous v) :
    Continuous fun x => ((resI (A x) a ζ (r x), rskI (A x) a ζ (r x) (m x) (v x)) : (Pt K b → ℝ) × ℝ) := by
  have hs : ∀ (k : Fin K) (j : Pt K b), Continuous fun x => sol (A x) a ζ (r x) k j := fun k j => by
    have h2 := ((h1 K b q a ζ ha hζ).2 k).comp_continuous (hA.prodMk hr) fun x => ⟨A0 x, trivial⟩
    exact (continuous_apply j).comp h2
  have hr' : ∀ j, Continuous fun x => r x j := fun j => (continuous_apply j).comp hr
  refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
  · unfold resI Phi
    have := hs i.1
    have h3 := hr' i
    fun_prop
  · unfold rskI meanI varI
    fun_prop

/-! ## The two populations -/

section Pops
variable (p q : ℕ)

lemma measurable_ptH (ν σ : ℝ) : Measurable (ptH p q ν σ) := by
  have h : ∀ u : Fin (p + q), Measurable fun z : ℝ × ℝ × (Fin p → ℝ) =>
      (Fin.append z.2.2 fun _ => 0 : Fin (p + q) → ℝ) u := fun u => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  unfold ptH dat
  exact Measurable.prodMk (Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
    (Measurable.of_eval fun u => measurable_fst.mul (h u)))) (by fun_prop)

lemma measurable_ptE (m σ d : ℝ) : Measurable (ptE p q m σ d) := by
  have h : ∀ u : Fin (p + q), Measurable fun z : ℝ × ℝ × (Fin q → ℝ) =>
      (Fin.append (fun _ => 0) fun u => d * z.2.2 u : Fin (p + q) → ℝ) u := fun u => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  unfold ptE dat
  exact Measurable.prodMk (Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
    (Measurable.of_eval fun u => measurable_fst.mul (h u)))) (by fun_prop)

instance (ν σ : ℝ) : IsProbabilityMeasure (popH p q ν σ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_ptH p q ν σ).aemeasurable).2 inferInstance

instance (m σ d : ℝ) : IsProbabilityMeasure (popE p q m σ d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_ptE p q m σ d).aemeasurable).2 inferInstance

lemma sg_ne (s : Bool) : sg s ≠ 0 := by rcases sg_cases s with h | h <;> rw [h] <;> norm_num

lemma inj_ptH (ν : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : Inj (ptH p q ν σ) := by
  intro s t g g' ζ ζ' e
  obtain rfl := sg_inj (congrArg Prod.snd e : sg s = sg t)
  have e1 : sg s * (1 - (1 - σ * g)) = sg s * (1 - (1 - σ * g')) := congrArg (fun z => z.1.1) e
  have e2 : (fun u => sg s * (Fin.append ζ fun _ => 0 : Fin (p + q) → ℝ) u)
      = fun u => sg s * (Fin.append ζ' fun _ => 0 : Fin (p + q) → ℝ) u := congrArg (fun z => z.1.2.2) e
  refine ⟨rfl, ?_, funext fun u => ?_⟩
  · have h := mul_left_cancel₀ (sg_ne s) e1
    exact mul_left_cancel₀ hσ (by linarith : σ * g = σ * g')
  · have h := mul_left_cancel₀ (sg_ne s) (congrFun e2 (Fin.castAdd q u))
    simpa only [Fin.append_left] using h

lemma inj_ptE (m : ℝ) {σ d : ℝ} (hσ : σ ≠ 0) (hd : d ≠ 0) : Inj (ptE p q m σ d) := by
  intro s t g g' ζ ζ' e
  obtain rfl := sg_inj (congrArg Prod.snd e : sg s = sg t)
  have e1 : sg s * (1 - (m - σ * g)) = sg s * (1 - (m - σ * g')) := congrArg (fun z => z.1.1) e
  have e2 : (fun u => sg s * (Fin.append (fun _ => 0) fun u => d * ζ u : Fin (p + q) → ℝ) u)
      = fun u => sg s * (Fin.append (fun _ => 0) fun u => d * ζ' u : Fin (p + q) → ℝ) u := congrArg (fun z => z.1.2.2) e
  refine ⟨rfl, ?_, funext fun u => ?_⟩
  · have h := mul_left_cancel₀ (sg_ne s) e1
    exact mul_left_cancel₀ hσ (by linarith : σ * g = σ * g')
  · have h := mul_left_cancel₀ (sg_ne s) (congrFun e2 (Fin.natAdd p u))
    simp only [Fin.append_right] at h
    exact mul_left_cancel₀ hd h

/-- Labels are fair coins. -/
lemma label_law {N : ℕ} {pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ} (mpt : Measurable pt) (h : ∀ z, (pt z).2 = z.1) :
    ((ptLaw q).map pt).map Prod.snd = signCoin := by
  rw [Measure.map_map measurable_snd mpt]
  have : Prod.snd ∘ pt = Prod.fst := funext h
  rw [this]
  unfold ptLaw
  simp

/-- A fair sign times an independent normal number is normal and independent of the sign. -/
lemma flip_gauss : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.1 * z.2)) (signCoin.prod (gaussianReal 0 1))
    (signCoin.prod (gaussianReal 0 1)) := by
  refine (MeasurePreserving.id signCoin).skew_product (g := fun a c : ℝ => a * c) (by fun_prop) ?_
  filter_upwards [signCoin_ae] with a ha
  rcases ha with rfl | rfl
  · simp
  · have := gaussianReal_map_neg (μ := 0) (v := 1)
    simpa using this

/-- **On the hard family the base score carries no information on the label.** -/
theorem base_indep (ν σ : ℝ) : (popH p q ν σ).map (fun z => (z.1.1, z.2))
    = ((popH p q ν σ).map fun z => z.1.1).prod signCoin := by
  have mP := measurable_ptH p q ν σ
  have ms : Measurable fun x : ℝ => σ * x := measurable_const_mul σ
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (gaussianReal 0 1).map fun x => σ * x := ⟨_, rfl⟩
  have pμ : IsProbabilityMeasure μ := by
    rw [hμ]; exact (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  have m1 : Measurable fun z : Feat (p + q) × ℝ => (z.1.1, z.2) := by fun_prop
  have key : (popH p q ν σ).map (fun z => (z.1.1, z.2)) = μ.prod signCoin := by
    unfold popH
    rw [Measure.map_map m1 mP]
    have e : ((fun z : Feat (p + q) × ℝ => (z.1.1, z.2)) ∘ ptH p q ν σ)
        = (Prod.map (fun x => σ * x) id) ∘ Prod.swap ∘ (fun z : ℝ × ℝ => (z.1, z.1 * z.2))
          ∘ fun z : ℝ × ℝ × (Fin p → ℝ) => (z.1, z.2.1) := by
      funext z
      show (z.1 * (1 - (1 - σ * z.2.1)), z.1) = (σ * (z.1 * z.2.1), z.1)
      congr 1; ring
    have h1 : MeasurePreserving (fun z : ℝ × ℝ × (Fin p → ℝ) => (z.1, z.2.1)) (ptLaw p) (signCoin.prod (gaussianReal 0 1)) :=
      (MeasurePreserving.id signCoin).prod measurePreserving_fst
    have h2 := (Measure.measurePreserving_swap (μ := signCoin) (ν := gaussianReal 0 1)).comp (flip_gauss.comp h1)
    have h3 : MeasurePreserving (Prod.map (fun x => σ * x) id) ((gaussianReal 0 1).prod signCoin) (μ.prod signCoin) :=
      MeasurePreserving.prod ⟨ms, hμ.symm⟩ (MeasurePreserving.id signCoin)
    rw [e]
    exact (h3.comp h2).map_eq
  have fst : (popH p q ν σ).map (fun z => z.1.1) = μ := by
    have h : (popH p q ν σ).map (fun z => z.1.1) = ((popH p q ν σ).map fun z => (z.1.1, z.2)).map Prod.fst := by
      rw [Measure.map_map measurable_fst m1]; rfl
    rw [h, key]; simp
  rw [key, fst]

end Pops

end OpenInterp
