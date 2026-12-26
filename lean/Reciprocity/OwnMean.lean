import Reciprocity.OwnSeed
import Reciprocity.Bridge
/-! # Averaging over the fresh seed

If the loss averaged over the fresh seed is a function `Q` of the multiset of rows, then `Q` is a learner in the sense of the first part,
and the centred losses of the fits average to the centred loss of `Q`. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Facts
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {n c r : ℕ}

/-- The seed, the rows and the new row, with the fresh seed moved to the end. -/
lemma mp_seed_last {R : Type*} [MeasurableSpace R] {π : Measure R} [IsProbabilityMeasure π] :
    MeasurePreserving (fun q : ((𝒰 × R) × Z) × 𝒲 => ((q.1.1.1, q.2), (q.1.1.2, q.1.2))) (((ν.prod π).prod P).prod κ)
      ((ν.prod κ).prod (π.prod P)) := by
  have a1 := (measurePreserving_prodAssoc ν π P).prod (MeasurePreserving.id κ)
  have a2 := measurePreserving_prodAssoc ν (π.prod P) κ
  have a3 := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := π.prod P) (ν := κ))
  have a4 := (measurePreserving_prodAssoc ν κ (π.prod P)).symm MeasurableEquiv.prodAssoc
  exact a4.comp (a3.comp (a2.comp a1))

/-- The averaged loss is square integrable. -/
theorem SqAtL.mean (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) : SqAt Q P ν n := by
  have mp := mp_seed_last (P := P) (ν := ν) (κ := κ) (π := Measure.pi fun _ : Fin n => P)
  have a' := Ladder.mp_assoc' ν (Measure.pi fun _ : Fin n => P) P
  have m : Measurable fun q : ((𝒰 × (Fin n → Z)) × Z) × 𝒲 => T (q.1.1.1, q.2) (List.ofFn q.1.1.2) q.1.2 := h.meas.comp mp.measurable
  have s : MemLp (fun q : ((𝒰 × (Fin n → Z)) × Z) × 𝒲 => T (q.1.1.1, q.2) (List.ofFn q.1.1.2) q.1.2) 2
      (((ν.prod (Measure.pi fun _ : Fin n => P)).prod P).prod κ) := h.sq.comp_measurePreserving mp
  have m2 : Measurable fun q : (𝒰 × (Fin n → Z)) × Z => ∫ w, T (q.1.1, w) (List.ofFn q.1.2) q.2 ∂κ :=
    (m.stronglyMeasurable.integral_prod_right' (ν := κ)).measurable
  have e : (fun q : 𝒰 × (Fin n → Z) × Z => Q q.1 (rows q.2.1) q.2.2)
      = (fun q : (𝒰 × (Fin n → Z)) × Z => ∫ w, T (q.1.1, w) (List.ofFn q.1.2) q.2 ∂κ) ∘ fun q => ((q.1, q.2.1), q.2.2) := by
    funext q
    show Q q.1 (rows q.2.1) q.2.2 = ∫ w, T (q.1, w) (List.ofFn q.2.1) q.2.2 ∂κ
    rw [rows_ofFn, hQ]
  exact ⟨by rw [e]; exact m2.comp a'.measurable, by rw [e]; exact (Ladder.memLp_integral_right m s).comp_measurePreserving a'⟩

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [IsProbabilityMeasure κ] in
lemma gl_of_mean (hQ : IsMean T κ Q) (u : 𝒰) (l : List Z) (z : Z) :
    gl Q P u (l : Multiset Z) z = ∫ w, T (u, w) l z ∂κ - ∫ ζ, ∫ w, T (u, w) l ζ ∂κ ∂P := by
  unfold gl
  rw [hQ u l z, integral_congr_ae (Filter.Eventually.of_forall fun ζ => hQ u l ζ)]

omit [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] [IsProbabilityMeasure P] in
lemma glL_eq (s : 𝒰 × 𝒲) (l : List Z) (z : Z) : glL T P s l z = T s l z - ∫ ζ, T s l ζ ∂P := rfl

attribute [local irreducible] gl glL

/-- The centred losses average to the centred loss of `Q`, for any way to lay out the seed, the rows and the new row. -/
theorem glL_avg {X : Type*} [MeasurableSpace X] {ξ : Measure X} [IsProbabilityMeasure ξ] (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q)
    {m : X → (𝒰 × (Fin n → Z)) × Z} (hm : MeasurePreserving m ξ ((ν.prod (Measure.pi fun _ : Fin n => P)).prod P))
    {U : X → 𝒰} {L : X → List Z} {z : X → Z} (hS : ∀ x, (m x).1.1 = U x ∧ List.ofFn (m x).1.2 = L x ∧ (m x).2 = z x) :
    MemLp (fun q : X × 𝒲 => glL T P (U q.1, q.2) (L q.1) (z q.1)) 2 (ξ.prod κ) ∧
    ∀ᵐ x ∂ξ, Integrable (fun w => glL T P (U x, w) (L x) (z x)) κ ∧
      ∫ w, glL T P (U x, w) (L x) (z x) ∂κ = gl Q P (U x) (L x : Multiset Z) (z x) := by
  have mp := mp_seed_last (P := P) (ν := ν) (κ := κ) (π := Measure.pi fun _ : Fin n => P)
  have s : Integrable (fun q : ((𝒰 × (Fin n → Z)) × Z) × 𝒲 => T (q.1.1.1, q.2) (List.ofFn q.1.1.2) q.1.2)
      (((ν.prod (Measure.pi fun _ : Fin n => P)).prod P).prod κ) := mp.integrable_comp_of_integrable (h.sq.integrable one_le_two)
  have g : MemLp (fun q : ((𝒰 × (Fin n → Z)) × Z) × 𝒲 => glL T P (q.1.1.1, q.2) (List.ofFn q.1.1.2) q.1.2) 2
      (((ν.prod (Measure.pi fun _ : Fin n => P)).prod P).prod κ) := h.gsq.comp_measurePreserving mp
  have c : ∀ᵐ q : (𝒰 × (Fin n → Z)) × Z ∂(ν.prod (Measure.pi fun _ : Fin n => P)).prod P,
      ∫ w, glL T P (q.1.1, w) (List.ofFn q.1.2) q.2 ∂κ = gl Q P q.1.1 (List.ofFn q.1.2 : Multiset Z) q.2 := by
    filter_upwards [center_avg s] with q hq
    rw [gl_of_mean hQ]
    simp only [glL_eq]
    exact hq
  constructor
  · have t := g.comp_measurePreserving (hm.prod (MeasurePreserving.id κ))
    have e : (fun q : ((𝒰 × (Fin n → Z)) × Z) × 𝒲 => glL T P (q.1.1.1, q.2) (List.ofFn q.1.1.2) q.1.2) ∘ Prod.map m id
        = fun q : X × 𝒲 => glL T P (U q.1, q.2) (L q.1) (z q.1) := by
      funext q
      show glL T P ((m q.1).1.1, q.2) (List.ofFn (m q.1).1.2) (m q.1).2 = _
      obtain ⟨h1, h2, h3⟩ := hS q.1
      rw [h1, h2, h3]
    rw [e] at t
    exact t
  · filter_upwards [hm.quasiMeasurePreserving.ae (g.integrable one_le_two).prod_right_ae, hm.quasiMeasurePreserving.ae c] with x h1 h2
    obtain ⟨k1, k2, k3⟩ := hS x
    rw [k1, k2, k3] at h2
    have h1' : Integrable (fun w => glL T P ((m x).1.1, w) (List.ofFn (m x).1.2) (m x).2) κ := h1
    rw [k1, k2, k3] at h1'
    exact ⟨h1', h2⟩

variable {ι : Type*} [Fintype ι] {l : List ι} {A : Finset ι} {i : ι}

omit [MeasurableSpace Z] [Fintype ι] in
lemma coe_map (hl : (l : Multiset ι) = A.val) (x : ι → Z) : ((l.map x : List Z) : Multiset Z) = A.val.map x := by rw [← hl]; rfl

theorem fresh_avg (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) (hl : (l : Multiset ι) = A.val) (hA : A.card = n) :
    ∀ᵐ q : (ι → Z) × (𝒰 × Z) ∂(Measure.pi fun _ : ι => P).prod (ν.prod P),
      Integrable (fun w => freshL T P l (q.1, ((q.2.1, w), q.2.2))) κ ∧
      ∫ w, freshL T P l (q.1, ((q.2.1, w), q.2.2)) ∂κ = fresh Q P A q := by
  obtain ⟨t, t1, -, t3⟩ := enumL (Z := Z) hl hA
  have mp : MeasurePreserving (fun q : (ι → Z) × (𝒰 × Z) => ((q.2.1, q.1 ∘ t), q.2.2))
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) ((ν.prod (Measure.pi fun _ : Fin n => P)).prod P) :=
    (Ladder.mp_assoc' ν (Measure.pi fun _ : Fin n => P) P).comp ((mp_left_comm (Measure.pi fun _ : Fin n => P) ν P).comp
      ((PriceOfTable.mp_comp_inj P t1).prod (MeasurePreserving.id (ν.prod P))))
  filter_upwards [(glL_avg h hQ mp (U := fun q => q.2.1) (L := fun q => l.map q.1) (z := fun q => q.2.2)
    fun q => ⟨rfl, (t3 q.1).symm, rfl⟩).2] with q hq
  rw [coe_map hl] at hq
  exact hq

theorem held_avg (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) (hl : (l : Multiset ι) = A.val) (hA : A.card = n) (hi : i ∉ A) :
    MemLp (fun q : ((ι → Z) × 𝒰) × 𝒲 => glL T P (q.1.2, q.2) (l.map q.1.1) (q.1.1 i)) 2 (((Measure.pi fun _ : ι => P).prod ν).prod κ) ∧
    ∀ᵐ q : (ι → Z) × 𝒰 ∂(Measure.pi fun _ : ι => P).prod ν,
      ∫ w, glL T P (q.2, w) (l.map q.1) (q.1 i) ∂κ = held Q P A i q := by
  obtain ⟨t, t1, t2, t3⟩ := enumL (Z := Z) hl hA
  have k := ((MeasurePreserving.id (Measure.pi fun _ : Fin n => P)).prod (mp_point P)).comp
    (mp_two P t1 (e₂ := fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _) fun a _ e => hi (e ▸ t2 a))
  have mp : MeasurePreserving (fun q : (ι → Z) × 𝒰 => ((q.2, q.1 ∘ t), q.1 i))
      ((Measure.pi fun _ : ι => P).prod ν) ((ν.prod (Measure.pi fun _ : Fin n => P)).prod P) :=
    (Ladder.mp_assoc' ν (Measure.pi fun _ : Fin n => P) P).comp
      (Measure.measurePreserving_swap.comp (k.prod (MeasurePreserving.id ν)))
  have g := glL_avg h hQ mp (U := fun q => q.2) (L := fun q => l.map q.1) (z := fun q => q.1 i) fun q => ⟨rfl, (t3 q.1).symm, rfl⟩
  refine ⟨g.1, ?_⟩
  filter_upwards [g.2] with q hq
  rw [coe_map hl] at hq
  exact hq.2

end Facts

end Reciprocity
