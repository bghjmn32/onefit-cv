import Reciprocity.SurplusTerms
/-! # The mean centred loss given some of the training rows

`avg r u S z` is the mean centred loss at `z` when the training rows `S` are given and `r` further rows are averaged out. The mean product
of two such means at the same scored row is the overlap curve at the number of common rows. If each of the two scored rows is a training row
of the other model, it is `recip`; if one of them is not, it is zero. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity.Surplus

section Sets
variable {Z κ₁ κ₂ : Type*}

lemma map_sets (A : Finset κ₁) (B : Finset κ₂) (x : κ₁ ⊕ κ₂ → Z) :
    (A.disjSum B).val.map x = A.val.map (fun k => x (.inl k)) + B.val.map (fun k => x (.inr k)) := by
  rw [Finset.val_disjSum]
  show Multiset.map x (A.val.map Sum.inl + B.val.map Sum.inr) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl

lemma inter_sets [DecidableEq κ₁] [DecidableEq κ₂] (A A' : Finset κ₁) (B B' : Finset κ₂) :
    A.disjSum B ∩ A'.disjSum B' = (A ∩ A').disjSum (B ∩ B') := by
  ext x
  rcases x with x | x <;> simp [Finset.mem_inter, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]

end Sets

section Avg
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]

/-- The mean centred loss at `z` when the training rows `S` are given and `r` further rows are averaged out. -/
noncomputable def avg (Q : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (r : ℕ) (u : 𝒰) (S : Multiset Z) (z : Z) : ℝ :=
  ∫ y : Fin r → Z, gl Q P u (S + rows y) z ∂Measure.pi fun _ => P

variable {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {n r r' : ℕ} {ι : Type*} [Fintype ι]

lemma avg_facts (h : SqAt Q P ν n) (A : Finset ι) (hA : A.card + r = n) :
    (Measurable fun q : (𝒰 × (ι → Z) × Z) × (Fin r → Z) => gl Q P q.1.1 (A.val.map q.1.2.1 + rows q.2) q.1.2.2) ∧
    MemLp (fun q : (𝒰 × (ι → Z) × Z) × (Fin r → Z) => gl Q P q.1.1 (A.val.map q.1.2.1 + rows q.2) q.1.2.2) 2
      ((ν.prod ((Measure.pi fun _ : ι => P).prod P)).prod (Measure.pi fun _ : Fin r => P)) := by
  obtain ⟨b1, b2⟩ := h.block hA
  have mp : MeasurePreserving (fun q : (𝒰 × (ι → Z) × Z) × (Fin r → Z) => ((q.1.1, (q.1.2.2, q.1.2.1 ∘ enum A rfl)), q.2))
      ((ν.prod ((Measure.pi fun _ : ι => P).prod P)).prod (Measure.pi fun _ : Fin r => P))
      ((ν.prod (P.prod (Measure.pi fun _ : Fin A.card => P))).prod (Measure.pi fun _ : Fin r => P)) :=
    ((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap.comp
      ((PriceOfTable.mp_comp_inj P (enum_injective A rfl)).prod (MeasurePreserving.id P)))).prod (MeasurePreserving.id _)
  have e : (fun q : (𝒰 × (ι → Z) × Z) × (Fin r → Z) => gl Q P q.1.1 (A.val.map q.1.2.1 + rows q.2) q.1.2.2)
      = (fun q : (𝒰 × Z × (Fin A.card → Z)) × (Fin r → Z) => gl Q P q.1.1 (rows q.1.2.2 + rows q.2) q.1.2.1)
        ∘ (fun q => ((q.1.1, (q.1.2.2, q.1.2.1 ∘ enum A rfl)), q.2)) := by
    funext q
    show _ = gl Q P q.1.1 (rows (q.1.2.1 ∘ enum A rfl) + rows q.2) q.1.2.2
    rw [rows_enum]
  rw [e]
  exact ⟨b1.comp mp.measurable, b2.comp_measurePreserving mp⟩

lemma avg_sq (h : SqAt Q P ν n) (A : Finset ι) (hA : A.card + r = n) :
    MemLp (fun q : 𝒰 × (ι → Z) × Z => avg Q P r q.1 (A.val.map q.2.1) q.2.2) 2 (ν.prod ((Measure.pi fun _ : ι => P).prod P)) :=
  Ladder.memLp_integral_right (avg_facts h A hA).1 (avg_facts h A hA).2

/-- The same scored row: only the number of common training rows matters. -/
theorem avg_mul [DecidableEq ι] (h : SqAt Q P ν n) (A A' : Finset ι) (hA : A.card + r = n) (hA' : A'.card + r' = n) :
    ∫ q : 𝒰 × (ι → Z) × Z, avg Q P r q.1 (A.val.map q.2.1) q.2.2 * avg Q P r' q.1 (A'.val.map q.2.1) q.2.2
      ∂ν.prod ((Measure.pi fun _ : ι => P).prod P) = ov Q P ν n (A ∩ A').card := by
  obtain ⟨i, e⟩ := two_copies (avg_facts h A hA).2 (avg_facts h A' hA').2
  refine e.symm.trans ?_
  have c := mp_three P (e₁ := (Sum.inl : ι → ι ⊕ (Fin r ⊕ Fin r'))) (e₂ := fun k : Fin r => Sum.inr (Sum.inl k))
    (e₃ := fun k : Fin r' => Sum.inr (Sum.inr k)) Sum.inl_injective (Sum.inr_injective.comp Sum.inl_injective)
    (Sum.inr_injective.comp Sum.inr_injective) (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
  have mp : MeasurePreserving (fun q : (ι ⊕ (Fin r ⊕ Fin r') → Z) × (𝒰 × Z) =>
      ((q.2.1, (q.1 ∘ Sum.inl, q.2.2)), (q.1 ∘ fun k => Sum.inr (Sum.inl k), q.1 ∘ fun k => Sum.inr (Sum.inr k))))
      ((Measure.pi fun _ => P).prod (ν.prod P)) ((ν.prod ((Measure.pi fun _ : ι => P).prod P)).prod
        ((Measure.pi fun _ : Fin r => P).prod (Measure.pi fun _ : Fin r' => P))) :=
    ((mp_left_comm (Measure.pi fun _ : ι => P) ν P).prod (MeasurePreserving.id _)).comp
      ((Ladder.mp_right_comm _ _ _).comp (c.prod (MeasurePreserving.id (ν.prod P))))
  rw [← Ladder.mp_integral mp i.aestronglyMeasurable, ← ov_sets h (A := A.disjSum ((univ : Finset (Fin r)).disjSum (∅ : Finset (Fin r'))))
    (A' := A'.disjSum ((∅ : Finset (Fin r)).disjSum (univ : Finset (Fin r')))) (c := (A ∩ A').card) (by simp [Finset.card_disjSum, hA])
    (by simp [Finset.card_disjSum, hA']) (by
      rw [inter_sets, inter_sets, Finset.inter_empty, Finset.empty_inter, Finset.card_disjSum, Finset.card_disjSum]; simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show gl Q P q.2.1 (A.val.map (q.1 ∘ Sum.inl) + rows (q.1 ∘ fun k => Sum.inr (Sum.inl k))) q.2.2
      * gl Q P q.2.1 (A'.val.map (q.1 ∘ Sum.inl) + rows (q.1 ∘ fun k => Sum.inr (Sum.inr k))) q.2.2 = _
  simp only [map_sets, Finset.empty_val, Multiset.map_zero, add_zero, zero_add]
  rfl

end Avg

end Reciprocity.Surplus
