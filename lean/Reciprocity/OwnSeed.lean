import Reciprocity.Readings
/-! # Fits that draw their own randomness

Here a learner reads its training rows as a list, so that it may depend on their order, as stochastic gradient descent and the bootstrap
do. The seed of a fit is a pair: `u` is shared by all fits, `w` is drawn afresh for each fit. `IsMean T κ Q` says that the loss averaged
over `w` is the function `Q` of the multiset of rows, so the order of the rows does not matter on average. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Defs
variable {Z 𝒮 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒮]

/-- The loss minus the risk of the same model. -/
noncomputable def glL (T : 𝒮 → List Z → Z → ℝ) (P : Measure Z) (s : 𝒮) (l : List Z) (z : Z) : ℝ := T s l z - ∫ ζ, T s l ζ ∂P

/-- The loss of a model trained on `n` rows is measurable and square integrable at a new row. -/
structure SqAtL (T : 𝒮 → List Z → Z → ℝ) (P : Measure Z) (σ : Measure 𝒮) (n : ℕ) : Prop where
  meas : Measurable fun q : 𝒮 × (Fin n → Z) × Z => T q.1 (List.ofFn q.2.1) q.2.2
  sq : MemLp (fun q : 𝒮 × (Fin n → Z) × Z => T q.1 (List.ofFn q.2.1) q.2.2) 2 (σ.prod ((Measure.pi fun _ : Fin n => P).prod P))

/-- The centred loss, at a fresh row, of the model trained on the rows `l` of the sample. -/
noncomputable def freshL (T : 𝒮 → List Z → Z → ℝ) (P : Measure Z) {ι : Type*} (l : List ι) (q : (ι → Z) × (𝒮 × Z)) : ℝ :=
  glL T P q.2.1 (l.map q.1) q.2.2

/-- The second moment of the centred loss of a model trained on `n` rows. -/
noncomputable def ownD (T : 𝒮 → List Z → Z → ℝ) (P : Measure Z) (σ : Measure 𝒮) (n : ℕ) : ℝ :=
  ∫ q : 𝒮 × (Fin n → Z) × Z, glL T P q.1 (List.ofFn q.2.1) q.2.2 ^ 2 ∂σ.prod ((Measure.pi fun _ : Fin n => P).prod P)

/-- The loss averaged over the fresh seed is the function `Q` of the multiset of rows. -/
def IsMean {𝒰 𝒲 : Type*} [MeasurableSpace 𝒲] (T : 𝒰 × 𝒲 → List Z → Z → ℝ) (κ : Measure 𝒲) (Q : 𝒰 → Multiset Z → Z → ℝ) : Prop :=
  ∀ u (l : List Z) z, Q u (l : Multiset Z) z = ∫ w, T (u, w) l z ∂κ

omit [MeasurableSpace Z] in
/-- If the averaged loss does not depend on the order of the rows, it is a function of the multiset of rows. -/
lemma exists_mean {𝒰 𝒲 : Type*} [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ} {κ : Measure 𝒲}
    (h : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, T (u, w) l z ∂κ = ∫ w, T (u, w) l' z ∂κ) :
    ∃ Q : 𝒰 → Multiset Z → Z → ℝ, IsMean T κ Q :=
  ⟨fun u S z => Quotient.liftOn S (fun l => ∫ w, T (u, w) l z ∂κ) fun a b e => h u z a b e, fun _ _ _ => rfl⟩

end Defs

section Lists
variable {ι Z : Type*}

lemma rows_ofFn {n : ℕ} (x : Fin n → Z) : rows x = (List.ofFn x : Multiset Z) := Fin.univ_val_map x

/-- A list of the elements of a finite set is an injective enumeration. -/
lemma enumL {l : List ι} {A : Finset ι} (hl : (l : Multiset ι) = A.val) {n : ℕ} (hA : A.card = n) :
    ∃ t : Fin n → ι, Function.Injective t ∧ (∀ a, t a ∈ A) ∧ ∀ x : ι → Z, l.map x = List.ofFn (x ∘ t) := by
  have hn : l.length = n := by rw [← hA, Finset.card_def, ← hl, Multiset.coe_card]
  subst hn
  have nd : l.Nodup := by rw [← Multiset.coe_nodup, hl]; exact A.nodup
  refine ⟨l.get, List.nodup_iff_injective_get.1 nd, fun a => ?_, fun x => ?_⟩
  · rw [← Finset.mem_val, ← hl, Multiset.mem_coe]; exact List.get_mem l a
  · rw [← List.map_ofFn, List.ofFn_get]

end Lists

section Jensen
variable {W V : Type*} [MeasurableSpace W] [MeasurableSpace V] {μ : Measure W} {ρ : Measure V} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ρ]

/-- The partial mean has the smaller second moment. -/
lemma partial_mean_sq {Φ : W × V → ℝ} (m : Measurable Φ) (h : MemLp Φ 2 (μ.prod ρ)) :
    ∫ w, (∫ v, Φ (w, v) ∂ρ) ^ 2 ∂μ ≤ ∫ q, Φ q ^ 2 ∂μ.prod ρ := by
  have h2 := h.integrable_sq
  rw [integral_prod _ h2]
  refine integral_mono_ae (Ladder.memLp_integral_right m h).integrable_sq h2.integral_prod_left ?_
  filter_upwards [h2.prod_right_ae] with a ha
  have hs : Measurable fun y => Φ (a, y) := m.comp measurable_prodMk_left
  exact Ladder.sq_integral_le ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).2 ha)

/-- For almost every `w` and `z`, centring over `z` and averaging over `v` commute. -/
lemma center_avg {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {G : (W × Z) × V → ℝ}
    (h : Integrable G ((μ.prod P).prod ρ)) :
    ∀ᵐ q ∂μ.prod P, ∫ v, (G (q, v) - ∫ ζ, G ((q.1, ζ), v) ∂P) ∂ρ = ∫ v, G (q, v) ∂ρ - ∫ ζ, ∫ v, G ((q.1, ζ), v) ∂ρ ∂P := by
  have h1 := h.prod_right_ae
  have a := measurePreserving_prodAssoc μ P ρ
  have h2 : Integrable (fun q : W × (Z × V) => G ((q.1, q.2.1), q.2.2)) (μ.prod (P.prod ρ)) :=
    (a.symm MeasurableEquiv.prodAssoc).integrable_comp_of_integrable h
  have h3 : ∀ᵐ q : W × Z ∂μ.prod P, Integrable (fun y : Z × V => G ((q.1, y.1), y.2)) (P.prod ρ) :=
    (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae h2.prod_right_ae
  filter_upwards [h1, h3] with q hq1 hq3
  rw [integral_sub hq1 hq3.integral_prod_right, integral_integral_swap (f := fun v ζ => G ((q.1, ζ), v)) hq3.swap]

end Jensen

section One
variable {Z 𝒮 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒮] {T : 𝒮 → List Z → Z → ℝ} {P : Measure Z} {σ : Measure 𝒮}
  [IsProbabilityMeasure P] [IsProbabilityMeasure σ] {n : ℕ}

omit [MeasurableSpace 𝒮] in
lemma glL_mean (s : 𝒮) (l : List Z) : ∫ z, glL T P s l z ∂P = 0 := PriceOfTable.integral_center _

lemma SqAtL.gmeas (h : SqAtL T P σ n) : Measurable fun q : 𝒮 × (Fin n → Z) × Z => glL T P q.1 (List.ofFn q.2.1) q.2.2 := by
  have m : Measurable fun q : (𝒮 × (Fin n → Z)) × Z => T q.1.1 (List.ofFn q.1.2) q.2 :=
    h.meas.comp (Ladder.mp_assoc σ (Measure.pi fun _ : Fin n => P) P).measurable
  have m2 : Measurable fun q : 𝒮 × (Fin n → Z) => ∫ ζ, T q.1 (List.ofFn q.2) ζ ∂P :=
    (m.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  exact h.meas.sub (m2.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

lemma SqAtL.gsq (h : SqAtL T P σ n) : MemLp (fun q : 𝒮 × (Fin n → Z) × Z => glL T P q.1 (List.ofFn q.2.1) q.2.2) 2
    (σ.prod ((Measure.pi fun _ : Fin n => P).prod P)) := by
  have a := Ladder.mp_assoc σ (Measure.pi fun _ : Fin n => P) P
  have a' := Ladder.mp_assoc' σ (Measure.pi fun _ : Fin n => P) P
  have m2 := Ladder.memLp_integral_right (h.meas.comp a.measurable) (h.sq.comp_measurePreserving a)
  exact h.sq.sub ((m2.comp_measurePreserving measurePreserving_fst).comp_measurePreserving a')

omit [IsProbabilityMeasure σ] in
/-- A learner that reads its seed off a larger seed. -/
theorem SqAtL.reseed {𝒮' : Type*} [MeasurableSpace 𝒮'] {σ' : Measure 𝒮'} [IsProbabilityMeasure σ'] {φ : 𝒮' → 𝒮}
    (hφ : MeasurePreserving φ σ' σ) (h : SqAtL T P σ n) : SqAtL (fun s => T (φ s)) P σ' n where
  meas := h.meas.comp (hφ.prod (MeasurePreserving.id ((Measure.pi fun _ : Fin n => P).prod P))).measurable
  sq := h.sq.comp_measurePreserving (hφ.prod (MeasurePreserving.id ((Measure.pi fun _ : Fin n => P).prod P)))

lemma ownD_reseed {𝒮' : Type*} [MeasurableSpace 𝒮'] {σ' : Measure 𝒮'} [IsProbabilityMeasure σ'] {φ : 𝒮' → 𝒮}
    (hφ : MeasurePreserving φ σ' σ) (h : SqAtL T P σ n) : ownD (fun s => T (φ s)) P σ' n = ownD T P σ n :=
  Ladder.mp_integral (hφ.prod (MeasurePreserving.id ((Measure.pi fun _ : Fin n => P).prod P))) h.gsq.integrable_sq.aestronglyMeasurable

variable {ι : Type*} [Fintype ι] {l : List ι} {A : Finset ι}

lemma SqAtL.train (h : SqAtL T P σ n) (hl : (l : Multiset ι) = A.val) (hA : A.card = n) :
    Measurable (freshL T P l) ∧ MemLp (freshL T P l) 2 ((Measure.pi fun _ : ι => P).prod (σ.prod P)) ∧
    ∫ w, freshL T P l w ^ 2 ∂(Measure.pi fun _ : ι => P).prod (σ.prod P) = ownD T P σ n := by
  obtain ⟨t, t1, -, t3⟩ := enumL (Z := Z) hl hA
  have mp : MeasurePreserving (fun q : (ι → Z) × (𝒮 × Z) => (q.2.1, (q.1 ∘ t, q.2.2)))
      ((Measure.pi fun _ : ι => P).prod (σ.prod P)) (σ.prod ((Measure.pi fun _ : Fin n => P).prod P)) :=
    (mp_left_comm (Measure.pi fun _ : Fin n => P) σ P).comp
      ((PriceOfTable.mp_comp_inj P t1).prod (MeasurePreserving.id (σ.prod P)))
  have e : freshL T P l = (fun q : 𝒮 × (Fin n → Z) × Z => glL T P q.1 (List.ofFn q.2.1) q.2.2) ∘ (fun q => (q.2.1, (q.1 ∘ t, q.2.2))) := by
    funext q
    show glL T P q.2.1 (l.map q.1) q.2.2 = _
    rw [t3]; rfl
  refine ⟨by rw [e]; exact h.gmeas.comp mp.measurable, by rw [e]; exact h.gsq.comp_measurePreserving mp, ?_⟩
  unfold ownD
  rw [← Ladder.mp_integral mp h.gsq.integrable_sq.aestronglyMeasurable, e]
  rfl

end One

end Reciprocity
