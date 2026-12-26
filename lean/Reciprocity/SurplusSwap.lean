import Reciprocity.SurplusParts
/-! # Two models that may train on each other's scored row

Model one is scored at `b` and may have the training row `a`; model two is scored at `a` and may have the training row `b`. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity.Surplus

section Swap
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n r r' : ℕ} {ι : Type*} [Fintype ι]

/-- The rows `s` and one more row as one family. -/
lemma mp_more (P : Measure Z) [IsProbabilityMeasure P] :
    MeasurePreserving (fun q : (ι → Z) × Z => (Sum.elim q.1 fun _ => q.2 : ι ⊕ Unit → Z)) ((Measure.pi fun _ => P).prod P)
      (Measure.pi fun _ => P) := by
  have h := (measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ Unit => P)).comp
    ((MeasurePreserving.id (Measure.pi fun _ : ι => P)).prod ((measurePreserving_funUnique P Unit).symm (MeasurableEquiv.funUnique Unit Z)))
  have e : (fun q : (ι → Z) × Z => (Sum.elim q.1 fun _ => q.2 : ι ⊕ Unit → Z))
      = (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ Unit => Z).symm ∘ Prod.map id (MeasurableEquiv.funUnique Unit Z).symm := by
    funext q k
    rcases k with k | k <;> rfl
  rw [e]; exact h

lemma swap_facts (h : SqAt Q P ν n) (A : Finset ι) (t : Finset Unit) (hA : A.card + t.card + r = n) :
    (Measurable fun q : (𝒰 × (ι → Z) × (Z × Z)) × (Fin r → Z) =>
      gl Q P q.1.1 (A.val.map q.1.2.1 + (t.val.map fun _ => q.1.2.2.1) + rows q.2) q.1.2.2.2) ∧
    MemLp (fun q : (𝒰 × (ι → Z) × (Z × Z)) × (Fin r → Z) =>
      gl Q P q.1.1 (A.val.map q.1.2.1 + (t.val.map fun _ => q.1.2.2.1) + rows q.2) q.1.2.2.2) 2
      ((ν.prod ((Measure.pi fun _ : ι => P).prod (P.prod P))).prod (Measure.pi fun _ : Fin r => P)) := by
  obtain ⟨b1, b2⟩ := avg_facts h (A.disjSum t) (by rwa [Finset.card_disjSum])
  have mp : MeasurePreserving (fun q : (𝒰 × (ι → Z) × (Z × Z)) × (Fin r → Z) =>
      ((q.1.1, ((Sum.elim q.1.2.1 fun _ => q.1.2.2.1 : ι ⊕ Unit → Z), q.1.2.2.2)), q.2))
      ((ν.prod ((Measure.pi fun _ : ι => P).prod (P.prod P))).prod (Measure.pi fun _ : Fin r => P))
      ((ν.prod ((Measure.pi fun _ : ι ⊕ Unit => P).prod P)).prod (Measure.pi fun _ : Fin r => P)) :=
    ((MeasurePreserving.id ν).prod (((mp_more P).prod (MeasurePreserving.id P)).comp
      (Ladder.mp_assoc' (Measure.pi fun _ : ι => P) P P))).prod (MeasurePreserving.id _)
  have e : (fun q : (𝒰 × (ι → Z) × (Z × Z)) × (Fin r → Z) =>
      gl Q P q.1.1 (A.val.map q.1.2.1 + (t.val.map fun _ => q.1.2.2.1) + rows q.2) q.1.2.2.2)
      = (fun q : (𝒰 × (ι ⊕ Unit → Z) × Z) × (Fin r → Z) => gl Q P q.1.1 ((A.disjSum t).val.map q.1.2.1 + rows q.2) q.1.2.2)
        ∘ (fun q => ((q.1.1, ((Sum.elim q.1.2.1 fun _ => q.1.2.2.1 : ι ⊕ Unit → Z), q.1.2.2.2)), q.2)) := by
    funext q
    show _ = gl Q P q.1.1 ((A.disjSum t).val.map (Sum.elim q.1.2.1 fun _ => q.1.2.2.1 : ι ⊕ Unit → Z) + rows q.2) q.1.2.2.2
    rw [map_sets]; rfl
  rw [e]
  exact ⟨b1.comp mp.measurable, b2.comp_measurePreserving mp⟩

/-- The two single rows change places. -/
lemma mp_flip_rows (P : Measure Z) (ν : Measure 𝒰) [IsProbabilityMeasure P] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : 𝒰 × (ι → Z) × (Z × Z) => (q.1, (q.2.1, (q.2.2.2, q.2.2.1))))
      (ν.prod ((Measure.pi fun _ : ι => P).prod (P.prod P))) (ν.prod ((Measure.pi fun _ : ι => P).prod (P.prod P))) :=
  (MeasurePreserving.id ν).prod ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)

lemma swap_sq (h : SqAt Q P ν n) (A : Finset ι) (t : Finset Unit) (hA : A.card + t.card + r = n) :
    MemLp (fun q : 𝒰 × (ι → Z) × (Z × Z) => avg Q P r q.1 (A.val.map q.2.1 + t.val.map fun _ => q.2.2.1) q.2.2.2) 2
      (ν.prod ((Measure.pi fun _ : ι => P).prod (P.prod P))) :=
  Ladder.memLp_integral_right (swap_facts h A t hA).1 (swap_facts h A t hA).2

/-- The mean product is `recip` at the number of common rows if each scored row is a training row of the other model, and zero if not. -/
theorem swap_mul [DecidableEq ι] (h : SqAt Q P ν n) (A A' : Finset ι) (t t' : Finset Unit) (hA : A.card + t.card + r = n)
    (hA' : A'.card + t'.card + r' = n) :
    ∫ q : 𝒰 × (ι → Z) × (Z × Z), avg Q P r q.1 (A.val.map q.2.1 + t.val.map fun _ => q.2.2.1) q.2.2.2
        * avg Q P r' q.1 (A'.val.map q.2.1 + t'.val.map fun _ => q.2.2.2) q.2.2.1 ∂ν.prod ((Measure.pi fun _ : ι => P).prod (P.prod P))
      = if t = univ ∧ t' = univ then recip Q P ν n (A ∩ A').card else 0 := by
  obtain ⟨i, e⟩ := two_copies (swap_facts h A t hA).2
    ((swap_facts h A' t' hA').2.comp_measurePreserving ((mp_flip_rows P ν).prod (MeasurePreserving.id _)))
  refine e.symm.trans ?_
  have c := mp_three P (e₁ := (Sum.inl : ι → ι ⊕ ((Unit ⊕ Unit) ⊕ (Fin r ⊕ Fin r')))) (e₂ := fun k : Unit ⊕ Unit => Sum.inr (Sum.inl k))
    (e₃ := fun k : Fin r ⊕ Fin r' => Sum.inr (Sum.inr k)) Sum.inl_injective (Sum.inr_injective.comp Sum.inl_injective)
    (Sum.inr_injective.comp Sum.inr_injective) (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
  have f2 := ((mp_point P).prod (mp_point P)).comp (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Unit => P))
  have f3 := measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r' => P)
  have g1 := ((MeasurePreserving.id (Measure.pi fun _ : ι => P)).prod (f2.prod f3)).comp c
  let ρ : Measure ((Fin r → Z) × (Fin r' → Z)) := (Measure.pi fun _ => P).prod (Measure.pi fun _ => P)
  have a1 := (Ladder.mp_assoc' ν ((Measure.pi fun _ : ι => P).prod (P.prod P)) ρ).comp
    (((MeasurePreserving.id ν).prod (Ladder.mp_assoc' (Measure.pi fun _ : ι => P) (P.prod P) ρ)).comp Measure.measurePreserving_swap)
  have mp : MeasurePreserving (fun q : (ι ⊕ ((Unit ⊕ Unit) ⊕ (Fin r ⊕ Fin r')) → Z) × 𝒰 =>
      ((q.2, (q.1 ∘ Sum.inl, (q.1 (.inr (.inl (.inl ()))), q.1 (.inr (.inl (.inr ())))))),
        ((fun k => q.1 (.inr (.inr (.inl k)))), fun k => q.1 (.inr (.inr (.inr k))))))
      ((Measure.pi fun _ => P).prod ν) ((ν.prod ((Measure.pi fun _ : ι => P).prod (P.prod P))).prod ρ) :=
    a1.comp (g1.prod (MeasurePreserving.id ν))
  rw [← Ladder.mp_integral mp i.aestronglyMeasurable]
  let S : Finset (ι ⊕ ((Unit ⊕ Unit) ⊕ (Fin r ⊕ Fin r'))) := A.disjSum ((t.disjSum ∅).disjSum (univ.disjSum ∅))
  let S' : Finset (ι ⊕ ((Unit ⊕ Unit) ⊕ (Fin r ⊕ Fin r'))) := A'.disjSum (((∅ : Finset Unit).disjSum t').disjSum ((∅ : Finset (Fin r)).disjSum univ))
  have cS : S.card = n := by simp only [S, Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin]; omega
  have cS' : S'.card = n := by simp only [S', Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_fin]; omega
  have E : ∀ q : (ι ⊕ ((Unit ⊕ Unit) ⊕ (Fin r ⊕ Fin r')) → Z) × 𝒰,
      gl Q P q.2 (A.val.map (q.1 ∘ Sum.inl) + (t.val.map fun _ => q.1 (.inr (.inl (.inl ())))) + rows fun k => q.1 (.inr (.inr (.inl k))))
          (q.1 (.inr (.inl (.inr ()))))
        * gl Q P q.2 (A'.val.map (q.1 ∘ Sum.inl) + (t'.val.map fun _ => q.1 (.inr (.inl (.inr ())))) + rows fun k => q.1 (.inr (.inr (.inr k))))
          (q.1 (.inr (.inl (.inl ()))))
      = held Q P S (.inr (.inl (.inr ()))) q * held Q P S' (.inr (.inl (.inl ()))) q := fun q => by
    unfold held
    simp only [S, S', map_sets, Finset.empty_val, Multiset.map_zero, add_zero, zero_add, ← add_assoc]
    rfl
  refine (integral_congr_ae (Filter.Eventually.of_forall E)).trans ?_
  have i1 : (Sum.inr (Sum.inl (Sum.inr ())) : ι ⊕ ((Unit ⊕ Unit) ⊕ (Fin r ⊕ Fin r'))) ∉ S := by simp [S]
  have i2 : (Sum.inr (Sum.inl (Sum.inl ())) : ι ⊕ ((Unit ⊕ Unit) ⊕ (Fin r ⊕ Fin r'))) ∉ S' := by simp [S']
  have u : ∀ t : Finset Unit, t = univ ∨ t = ∅ := fun t => by
    rcases t.eq_empty_or_nonempty with h | ⟨x, hx⟩
    exacts [.inr h, .inl (Finset.eq_univ_of_forall fun y => hx)]
  rcases u t with rfl | rfl
  · rcases u t' with rfl | rfl
    · rw [ite_eq_left ⟨rfl, rfl⟩]
      refine pair_eq h cS cS' i1 i2 (by simp [S]) (by simp [S']) ?_
      simp only [S, S']
      rw [inter_sets, inter_sets, inter_sets, inter_sets]
      simp only [Finset.inter_empty, Finset.empty_inter, Finset.card_disjSum, Finset.card_empty, add_zero]
    · rw [ite_eq_right (by simp)]
      exact zero_row h h cS cS' i1 (by simp [S']) i2 (by simp)
  · rw [ite_eq_right (by simp)]
    simp only [mul_comm (held Q P S _ _)]
    exact zero_row h h cS' cS i2 (by simp [S]) i1 (by simp)

end Swap

end Reciprocity.Surplus
