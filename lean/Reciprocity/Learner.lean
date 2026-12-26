import Reciprocity.Blocks
/-! # A learner with a seed, and the covariance of two models that share training rows

`T u S z` is the loss at the row `z` of the model trained with the seed `u` on the multiset `S` of rows. `gl` is this loss
minus the risk of the model. `ov n c` is the mean product of the centred losses, at one new row, of two models that are trained
with the same seed on `n` rows each and share `c` of them. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Defs
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]

/-- The loss minus the risk of the same model. -/
noncomputable def gl (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (u : 𝒰) (S : Multiset Z) (z : Z) : ℝ :=
  T u S z - ∫ ζ, T u S ζ ∂P

/-- The loss of a model trained on `n` rows is measurable and square integrable at a new row. -/
structure SqAt (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) (n : ℕ) : Prop where
  meas : Measurable fun q : 𝒰 × (Fin n → Z) × Z => T q.1 (rows q.2.1) q.2.2
  sq : MemLp (fun q : 𝒰 × (Fin n → Z) × Z => T q.1 (rows q.2.1) q.2.2) 2 (ν.prod ((Measure.pi fun _ : Fin n => P).prod P))

/-- The law of a seed, a new row, `c` shared rows and two further blocks of `n - c` rows. -/
noncomputable abbrev ovLaw (P : Measure Z) (ν : Measure 𝒰) (n c : ℕ) :
    Measure (𝒰 × Z × (Fin c → Z) × (Fin (n - c) → Z) × (Fin (n - c) → Z)) :=
  ν.prod (P.prod ((Measure.pi fun _ : Fin c => P).prod
    ((Measure.pi fun _ : Fin (n - c) => P).prod (Measure.pi fun _ : Fin (n - c) => P))))

/-- Mean product of the centred losses, at one new row, of two models trained on `n` rows each that share `c` rows. -/
noncomputable def ov (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) (n c : ℕ) : ℝ :=
  ∫ q, gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.1) q.2.1 * gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.2) q.2.1 ∂ovLaw P ν n c

end Defs

section Shuffle
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄]

lemma mp_assoc3 : MeasurePreserving (fun q : (α × (β × γ)) × δ => (q.1.1, (q.1.2.1, (q.1.2.2, q.2))))
    ((μ₁.prod (μ₂.prod μ₃)).prod μ₄) (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) :=
  ((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc μ₂ μ₃ μ₄)).comp
    (measurePreserving_prodAssoc μ₁ (μ₂.prod μ₃) μ₄)

/-- `(a, (b, c)) ↦ (b, (a, c))`. -/
lemma mp_left_comm : MeasurePreserving (fun q : α × (β × γ) => (q.2.1, (q.1, q.2.2)))
    (μ₁.prod (μ₂.prod μ₃)) (μ₂.prod (μ₁.prod μ₃)) :=
  ((measurePreserving_prodAssoc μ₂ μ₁ μ₃).comp
    ((Measure.measurePreserving_swap (μ := μ₁) (ν := μ₂)).prod (MeasurePreserving.id μ₃))).comp
    ((measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm MeasurableEquiv.prodAssoc)

end Shuffle

section Facts
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ}

omit [IsProbabilityMeasure ν] [MeasurableSpace 𝒰] in
lemma gl_mean (u : 𝒰) (S : Multiset Z) : ∫ z, gl T P u S z ∂P = 0 := PriceOfTable.integral_center _

lemma SqAt.gmeas (h : SqAt T P ν n) : Measurable fun q : 𝒰 × (Fin n → Z) × Z => gl T P q.1 (rows q.2.1) q.2.2 := by
  have m : Measurable fun q : (𝒰 × (Fin n → Z)) × Z => T q.1.1 (rows q.1.2) q.2 :=
    h.meas.comp (Ladder.mp_assoc ν (Measure.pi fun _ : Fin n => P) P).measurable
  have m2 : Measurable fun q : 𝒰 × (Fin n → Z) => ∫ ζ, T q.1 (rows q.2) ζ ∂P :=
    (m.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  exact h.meas.sub (m2.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

lemma SqAt.gsq (h : SqAt T P ν n) : MemLp (fun q : 𝒰 × (Fin n → Z) × Z => gl T P q.1 (rows q.2.1) q.2.2) 2
    (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) := by
  have a := Ladder.mp_assoc ν (Measure.pi fun _ : Fin n => P) P
  have a' := Ladder.mp_assoc' ν (Measure.pi fun _ : Fin n => P) P
  have m2 := Ladder.memLp_integral_right (h.meas.comp a.measurable) (h.sq.comp_measurePreserving a)
  exact h.sq.sub ((m2.comp_measurePreserving measurePreserving_fst).comp_measurePreserving a')

/-- The centred loss as a function of the seed, the new row, one block of training rows and a second block. -/
lemma SqAt.block (h : SqAt T P ν n) {c r : ℕ} (hr : c + r = n) :
    Measurable (fun q : (𝒰 × Z × (Fin c → Z)) × (Fin r → Z) => gl T P q.1.1 (rows q.1.2.2 + rows q.2) q.1.2.1) ∧
    MemLp (fun q : (𝒰 × Z × (Fin c → Z)) × (Fin r → Z) => gl T P q.1.1 (rows q.1.2.2 + rows q.2) q.1.2.1) 2
      ((ν.prod (P.prod (Measure.pi fun _ : Fin c => P))).prod (Measure.pi fun _ : Fin r => P)) := by
  obtain ⟨Ψ, h1, h2⟩ := glue P (κ₁ := Fin c) (κ₂ := Fin r) (n := n) (by simpa using hr)
  have mp : MeasurePreserving (fun q : (𝒰 × Z × (Fin c → Z)) × (Fin r → Z) => (q.1.1, (Ψ (q.1.2.2, q.2), q.1.2.1)))
      ((ν.prod (P.prod (Measure.pi fun _ : Fin c => P))).prod (Measure.pi fun _ : Fin r => P))
      (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) :=
    ((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap.comp ((MeasurePreserving.id P).prod h1))).comp
      (mp_assoc3 ν P (Measure.pi fun _ : Fin c => P) (Measure.pi fun _ : Fin r => P))
  have e : (fun q : (𝒰 × Z × (Fin c → Z)) × (Fin r → Z) => gl T P q.1.1 (rows q.1.2.2 + rows q.2) q.1.2.1)
      = (fun q : 𝒰 × (Fin n → Z) × Z => gl T P q.1 (rows q.2.1) q.2.2) ∘ (fun q => (q.1.1, (Ψ (q.1.2.2, q.2), q.1.2.1))) := by
    funext q
    show _ = gl T P q.1.1 (rows (Ψ (q.1.2.2, q.2))) q.1.2.1
    rw [h2]
  rw [e]
  exact ⟨h.gmeas.comp mp.measurable, h.gsq.comp_measurePreserving mp⟩

/-- The mean product is the second moment of the conditional mean given the shared rows. -/
theorem ov_eq_sq (h : SqAt T P ν n) {c : ℕ} (hc : c ≤ n) :
    Integrable (fun q => gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.1) q.2.1 * gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.2) q.2.1)
      (ovLaw P ν n c) ∧
    ov T P ν n c = ∫ w : 𝒰 × Z × (Fin c → Z), (∫ t : Fin (n - c) → Z, gl T P w.1 (rows w.2.2 + rows t) w.2.1
      ∂Measure.pi fun _ => P) ^ 2 ∂(ν.prod (P.prod (Measure.pi fun _ : Fin c => P))) := by
  obtain ⟨-, b2⟩ := h.block (Nat.add_sub_cancel' hc)
  obtain ⟨i, e⟩ := two_copies b2 b2
  have mp := mp_assoc3 ν P (Measure.pi fun _ : Fin c => P)
    ((Measure.pi fun _ : Fin (n - c) => P).prod (Measure.pi fun _ : Fin (n - c) => P))
  have mp' := ((MeasurePreserving.id ν).prod ((measurePreserving_prodAssoc P (Measure.pi fun _ : Fin c => P)
    ((Measure.pi fun _ : Fin (n - c) => P).prod (Measure.pi fun _ : Fin (n - c) => P))).symm MeasurableEquiv.prodAssoc))
  have mp'' := ((measurePreserving_prodAssoc ν (P.prod (Measure.pi fun _ : Fin c => P))
    ((Measure.pi fun _ : Fin (n - c) => P).prod (Measure.pi fun _ : Fin (n - c) => P))).symm MeasurableEquiv.prodAssoc).comp mp'
  have i' : Integrable (fun q => gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.1) q.2.1 * gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.2) q.2.1)
      (ovLaw P ν n c) := mp''.integrable_comp_of_integrable i
  refine ⟨i', ?_⟩
  unfold ov
  rw [← Ladder.mp_integral mp i'.aestronglyMeasurable]
  refine e.trans ?_
  simp only [sq]

/-- A model trained on the rows `A` of a sample, scored at a fresh row. -/
lemma SqAt.train (h : SqAt T P ν n) {ι : Type*} [Fintype ι] (A : Finset ι) (hA : A.card = n) :
    Measurable (fun q : (ι → Z) × (𝒰 × Z) => gl T P q.2.1 (A.val.map q.1) q.2.2) ∧
    MemLp (fun q : (ι → Z) × (𝒰 × Z) => gl T P q.2.1 (A.val.map q.1) q.2.2) 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := by
  have mp : MeasurePreserving (fun q : (ι → Z) × (𝒰 × Z) => (q.2.1, (q.1 ∘ enum A hA, q.2.2)))
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) :=
    (mp_left_comm (Measure.pi fun _ : Fin n => P) ν P).comp
      ((PriceOfTable.mp_comp_inj P (enum_injective A hA)).prod (MeasurePreserving.id (ν.prod P)))
  have e : (fun q : (ι → Z) × (𝒰 × Z) => gl T P q.2.1 (A.val.map q.1) q.2.2)
      = (fun q : 𝒰 × (Fin n → Z) × Z => gl T P q.1 (rows q.2.1) q.2.2) ∘ (fun q => (q.2.1, (q.1 ∘ enum A hA, q.2.2))) := by
    funext q
    show _ = gl T P q.2.1 (rows (q.1 ∘ enum A hA)) q.2.2
    rw [rows_enum]
  rw [e]
  exact ⟨h.gmeas.comp mp.measurable, h.gsq.comp_measurePreserving mp⟩

/-- Two models trained on subsets of one sample: only the number of shared rows matters. -/
theorem ov_sets (h : SqAt T P ν n) {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Finset ι} (hA : A.card = n) (hA' : A'.card = n)
    {c : ℕ} (hc : (A ∩ A').card = c) :
    ∫ q : (ι → Z) × (𝒰 × Z), gl T P q.2.1 (A.val.map q.1) q.2.2 * gl T P q.2.1 (A'.val.map q.1) q.2.2
      ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) = ov T P ν n c := by
  have hcn : c ≤ n := by rw [← hc, ← hA]; exact Finset.card_le_card Finset.inter_subset_left
  have c1 : (A \ (A ∩ A')).card = n - c := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hA, hc]
  have c2 : (A' \ (A ∩ A')).card = n - c := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hA', hc]
  have cut := mp_three P (enum_injective _ hc) (enum_injective _ c1) (enum_injective _ c2)
    (fun i j e => (Finset.mem_sdiff.1 (enum_mem _ c1 j)).2 (e ▸ enum_mem _ hc i))
    (fun i j e => (Finset.mem_sdiff.1 (enum_mem _ c2 j)).2 (e ▸ enum_mem _ hc i))
    (fun i j e => (Finset.mem_sdiff.1 (enum_mem _ c1 i)).2
      (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 (enum_mem _ c1 i)).1, e ▸ (Finset.mem_sdiff.1 (enum_mem _ c2 j)).1⟩))
  have mp : MeasurePreserving (fun q : (ι → Z) × (𝒰 × Z) =>
      (q.2.1, (q.2.2, (q.1 ∘ enum _ hc, (q.1 ∘ enum _ c1, q.1 ∘ enum _ c2)))))
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) (ovLaw P ν n c) :=
    ((measurePreserving_prodAssoc ν P _).comp Measure.measurePreserving_swap).comp (cut.prod (MeasurePreserving.id (ν.prod P)))
  unfold ov
  rw [← Ladder.mp_integral mp (ov_eq_sq h hcn).1.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show _ = gl T P q.2.1 (rows (q.1 ∘ enum _ hc) + rows (q.1 ∘ enum _ c1)) q.2.2
    * gl T P q.2.1 (rows (q.1 ∘ enum _ hc) + rows (q.1 ∘ enum _ c2)) q.2.2
  rw [rows_enum, rows_enum, rows_enum, ← map_split Finset.inter_subset_left, ← map_split Finset.inter_subset_right]

end Facts

end Reciprocity
