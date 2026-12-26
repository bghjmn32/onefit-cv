import ZO.Hard
/-! # Random code tables on the circle group -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- The circle group `ℝ/ℤ`. -/
abbrev 𝕋 := UnitAddCircle

/-- The representative in `[0,1)`. -/
noncomputable def rep (x : 𝕋) : ℝ := ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Ico (0 : ℝ) (0 + 1)) : ℝ)

lemma measurable_rep : Measurable rep :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

lemma rep_nonneg (x : 𝕋) : 0 ≤ rep x := (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2.1
lemma rep_lt_one (x : 𝕋) : rep x < 1 := by
  have := (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2.2
  simpa [rep] using this

instance : IsProbabilityMeasure (volume : Measure 𝕋) := ⟨UnitAddCircle.measure_univ⟩

lemma rep_mk {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : rep (r : 𝕋) = r := by
  have hx : r ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hr
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx)

lemma rep_mp : MeasurePreserving rep volume unif := by
  refine ⟨measurable_rep, ?_⟩
  have h := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [← h, Measure.map_map measurable_rep (UnitAddCircle.measurePreserving_mk 0).measurable]
  have e1 : (volume.restrict (Ioc (0 : ℝ) (0 + 1))) = volume.restrict (Ico (0 : ℝ) 1) := by
    rw [zero_add]; exact restrict_Ico_eq_restrict_Ioc.symm
  rw [e1]
  have e2 : (volume.restrict (Ico (0 : ℝ) 1)).map (rep ∘ ((↑) : ℝ → 𝕋)) = (volume.restrict (Ico (0 : ℝ) 1)).map id := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    exact rep_mk hr
  rw [e2, Measure.map_id]
  rfl

/-- A code table: a number on the circle for every set of identifiers. -/
abbrev Pad (N : ℕ) := Finset (Fin N) → 𝕋

/-- The random numbers carried by one data point: the number `v` of the point, its own coin `y`,
a code table for the switches and a code table for the fold. -/
abbrev Rnd (N : ℕ) := (𝕋 × 𝕋) × (Pad N × Pad N)

section inst
variable (N b : ℕ)

instance : BorelSpace (Pad N × Pad N) := Prod.borelSpace
instance : BorelSpace (Rnd N) := Prod.borelSpace
instance : BorelSpace (𝕋 × (Fin b → 𝕋)) := Prod.borelSpace
instance : (volume : Measure (𝕋 × 𝕋)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
instance : (volume : Measure (Pad N × Pad N)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
instance : (volume : Measure (Rnd N)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
instance : (volume : Measure (𝕋 × (Fin b → 𝕋))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
instance : MeasurableAdd (Rnd N) := inferInstance
instance : MeasurableAdd (𝕋 × (Fin b → 𝕋)) := inferInstance
instance : IsProbabilityMeasure (volume : Measure (Rnd N)) := by
  show IsProbabilityMeasure ((volume : Measure (𝕋 × 𝕋)).prod (volume : Measure (Pad N × Pad N))); infer_instance
instance : IsProbabilityMeasure (volume : Measure (𝕋 × (Fin b → 𝕋))) := by
  show IsProbabilityMeasure ((volume : Measure 𝕋).prod (volume : Measure (Fin b → 𝕋))); infer_instance
instance (ι : Type*) [Fintype ι] : (volume : Measure (ι → Rnd N)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure fun _ => volume
instance (ι : Type*) [Fintype ι] : (volume : Measure (ι → 𝕋 × (Fin b → 𝕋))).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure fun _ => volume
end inst

variable {K b N : ℕ}

/-- The hash of a set `E` of identifiers. -/
noncomputable def hsh (F : Pt K b → Pad N) (id : Pt K b → Fin N) (E : Finset (Pt K b)) : 𝕋 :=
  ∑ a ∈ E, F a (E.image id)

/-- The target group of the hash map. -/
abbrev Tgt (K b : ℕ) := (Tup K b → 𝕋) × (Pt K b → 𝕋) × (Fin K → 𝕋 × (Fin b → 𝕋))

instance (K b : ℕ) : BorelSpace ((Pt K b → 𝕋) × (Fin K → 𝕋 × (Fin b → 𝕋))) := Prod.borelSpace
instance (K b : ℕ) : BorelSpace (Tgt K b) := Prod.borelSpace
instance (K b : ℕ) : (volume : Measure ((Pt K b → 𝕋) × (Fin K → 𝕋 × (Fin b → 𝕋)))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume
instance (K b : ℕ) : (volume : Measure (Tgt K b)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume

/-- For given identifiers, maps all random numbers to (switches, coins, random numbers of folds
and points). -/
noncomputable def hom (K b N : ℕ) (id : Pt K b → Fin N) : (Pt K b → Rnd N) →+ Tgt K b where
  toFun g := (fun E => hsh (fun a => (g a).2.1) id E.1, fun i => (g i).1.2,
    fun t => (hsh (fun a => (g a).2.2) id (outFold K b t), fun i => (g (t, i)).1.1))
  map_zero' := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext E; simp [hsh]
    · funext t; simp [hsh]; rfl
  map_add' g h := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext E; simp [hsh, Finset.sum_add_distrib]
    · funext t
      refine Prod.ext ?_ rfl
      simp [hsh, Finset.sum_add_distrib]

lemma continuous_hom (id : Pt K b → Fin N) : Continuous (hom K b N id) := by
  have h1 : ∀ E : Finset (Pt K b), Continuous fun g : Pt K b → Rnd N => hsh (fun a => (g a).2.1) id E := fun E => by
    unfold hsh
    refine continuous_finsetSum _ fun a _ => ?_
    fun_prop
  have h2 : ∀ E : Finset (Pt K b), Continuous fun g : Pt K b → Rnd N => hsh (fun a => (g a).2.2) id E := fun E => by
    unfold hsh
    refine continuous_finsetSum _ fun a _ => ?_
    fun_prop
  show Continuous fun g : Pt K b → Rnd N => ((fun E : Tup K b => hsh (fun a => (g a).2.1) id E.1, fun i => (g i).1.2,
    fun t => (hsh (fun a => (g a).2.2) id (outFold K b t), fun i => (g (t, i)).1.1)) : Tgt K b)
  refine (continuous_pi fun E => h1 _).prodMk (Continuous.prodMk (by fun_prop) (continuous_pi fun t => ?_))
  exact (h2 _).prodMk (by fun_prop)

lemma hsh_surj {ι : Type*} [Fintype ι] {id : Pt K b → Fin N} (hid : Function.Injective id)
    (J : ι → Finset (Pt K b)) (hJ : Function.Injective J) (hne : ∀ j, (J j).Nonempty) (c : ι → 𝕋) :
    ∃ F : Pt K b → Pad N, ∀ j, hsh F id (J j) = c j := by
  classical
  choose r hr using hne
  refine ⟨fun a T => ∑ j, if T = (J j).image id ∧ a = r j then c j else 0, fun j => ?_⟩
  unfold hsh
  have inj : ∀ j' : ι, (J j).image id = (J j').image id ↔ j = j' := fun j' =>
    ⟨fun h => hJ (Finset.image_injective hid h), fun h => by rw [h]⟩
  have : ∀ a, (∑ j', if (J j).image id = (J j').image id ∧ a = r j' then c j' else 0) = if a = r j then c j else 0 := fun a => by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      rw [ite_eq_right]
      exact fun h => hne ((inj j').1 h.1).symm
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [this]
  rw [Finset.sum_ite_eq' (J j) (r j) fun _ => c j, ite_eq_left (hr j)]

lemma hom_surj (hK : 2 ≤ K) (hb : 0 < b) {id : Pt K b → Fin N} (hid : Function.Injective id) :
    Function.Surjective (hom K b N id) := by
  rintro ⟨x, y, w⟩
  obtain ⟨F, hF⟩ := hsh_surj hid (fun E : Tup K b => E.1) Subtype.val_injective (fun E => E.2) x
  have oi : Function.Injective (outFold K b) := fun t t' h => by
    by_contra hne
    have : ((t, ⟨0, hb⟩) : Pt K b) ∈ outFold K b t' := by simp [outFold, hne]
    rw [← h] at this
    simp [outFold] at this
  have one : ∀ t : Fin K, (outFold K b t).Nonempty := fun t => by
    obtain ⟨t', ht'⟩ : ∃ t' : Fin K, t' ≠ t := by
      have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.2 hK
      exact exists_ne t
    exact ⟨(t', ⟨0, hb⟩), by simp [outFold, ht']⟩
  obtain ⟨F', hF'⟩ := hsh_surj hid (outFold K b) oi one fun t => (w t).1
  refine ⟨fun i => (((w i.1).2 i.2, y i), (F i, F' i)), ?_⟩
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · funext E; exact hF E
  · funext t; exact Prod.ext (hF' t) rfl

theorem hom_mp (hK : 2 ≤ K) (hb : 0 < b) {id : Pt K b → Fin N} (hid : Function.Injective id) :
    MeasurePreserving (hom K b N id) (volume : Measure (Pt K b → Rnd N)) (volume : Measure (Tgt K b)) :=
  AddMonoidHom.measurePreserving (continuous_hom id) (hom_surj hK hb hid) (by simp)

end PriceOfTable.ZO
