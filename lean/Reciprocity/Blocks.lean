import Ladder.AnyResample
import PriceLean.Upper
/-! # Data rows in blocks

A sample is a family `x : ι → Z` of independent rows. This file cuts it into blocks, glues blocks together, and
integrates two blocks that are drawn independently given the rest. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Rows
variable {Z : Type*} {ι : Type*}

/-- The multiset of the entries of a finite list of rows. -/
abbrev rows {n : ℕ} (s : Fin n → Z) : Multiset Z := (univ : Finset (Fin n)).val.map s

/-- An enumeration of a finite set. -/
noncomputable def enum (B : Finset ι) {n : ℕ} (h : B.card = n) (i : Fin n) : ι := ((B.equivFinOfCardEq h).symm i : ι)

lemma enum_mem (B : Finset ι) {n : ℕ} (h : B.card = n) (i : Fin n) : enum B h i ∈ B := ((B.equivFinOfCardEq h).symm i).2

lemma enum_injective (B : Finset ι) {n : ℕ} (h : B.card = n) : Function.Injective (enum B h) :=
  Subtype.val_injective.comp (B.equivFinOfCardEq h).symm.injective

lemma rows_enum (B : Finset ι) {n : ℕ} (h : B.card = n) (x : ι → Z) : rows (x ∘ enum B h) = B.val.map x := by
  have e : (univ : Finset (Fin n)).map ⟨enum B h, enum_injective B h⟩ = B := by
    ext i
    simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, rfl⟩; exact enum_mem B h j
    · intro hi; exact ⟨B.equivFinOfCardEq h ⟨i, hi⟩, by simp [enum]⟩
  conv_rhs => rw [← e, Finset.map_val, Multiset.map_map]
  rfl

lemma map_split [DecidableEq ι] {A B : Finset ι} (h : B ⊆ A) (x : ι → Z) :
    A.val.map x = B.val.map x + (A \ B).val.map x := by
  rw [← Multiset.map_add, Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.2 h)]

end Rows

section Glue
variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

/-- Two independent blocks form one block. -/
lemma glue {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {n : ℕ} (h : Fintype.card κ₁ + Fintype.card κ₂ = n) :
    ∃ Ψ : (κ₁ → Z) × (κ₂ → Z) → (Fin n → Z),
      MeasurePreserving Ψ ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)) (Measure.pi fun _ => P) ∧
      ∀ q, rows (Ψ q) = (univ : Finset κ₁).val.map q.1 + (univ : Finset κ₂).val.map q.2 := by
  let σ : Fin n ≃ κ₁ ⊕ κ₂ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, h])).symm
  have h1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : κ₁ ⊕ κ₂ => P)
  have h2 := (PriceOfTable.mp_comp_inj P σ.injective).comp h1
  refine ⟨_, h2, fun q => ?_⟩
  have e : (univ : Finset (Fin n)).map σ.toEmbedding = univ := Finset.univ_map_equiv_to_embedding σ
  have e2 : (univ : Finset (κ₁ ⊕ κ₂)).val = (univ : Finset κ₁).val.map Sum.inl + (univ : Finset κ₂).val.map Sum.inr := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum]; rfl
  show (univ : Finset (Fin n)).val.map (((MeasurableEquiv.sumPiEquivProdPi fun _ : κ₁ ⊕ κ₂ => Z).symm q) ∘ σ) = _
  rw [← Multiset.map_map]
  have e3 : (univ : Finset (Fin n)).val.map σ = (univ : Finset (κ₁ ⊕ κ₂)).val := by
    rw [← e, Finset.map_val]; rfl
  rw [e3, e2, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

/-- A block and one more row. -/
lemma glue_row {c n : ℕ} (h : c + 1 = n) :
    ∃ Ψ : (Fin c → Z) × Z → (Fin n → Z),
      MeasurePreserving Ψ ((Measure.pi fun _ => P).prod P) (Measure.pi fun _ => P) ∧
      ∀ q, rows (Ψ q) = rows q.1 + {q.2} := by
  obtain ⟨Ψ, h1, h2⟩ := glue P (κ₁ := Fin c) (κ₂ := Unit) (n := n) (by simpa using h)
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin c => P)).prod
    ((measurePreserving_funUnique P Unit).symm (MeasurableEquiv.funUnique Unit Z))
  refine ⟨_, h1.comp h3, fun q => ?_⟩
  rw [Function.comp_apply, h2]
  rfl

/-- One row and a block. -/
lemma row_glue {r n : ℕ} (h : r + 1 = n) :
    ∃ Ψ : Z × (Fin r → Z) → (Fin n → Z),
      MeasurePreserving Ψ (P.prod (Measure.pi fun _ => P)) (Measure.pi fun _ => P) ∧
      ∀ q, rows (Ψ q) = {q.1} + rows q.2 := by
  obtain ⟨Ψ, h1, h2⟩ := glue_row P h
  refine ⟨_, h1.comp Measure.measurePreserving_swap, fun q => ?_⟩
  rw [Function.comp_apply, h2, add_comm]
  rfl

/-- Cutting two disjoint blocks out of a sample. -/
lemma mp_two {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂] {e₁ : κ₁ → ι} {e₂ : κ₂ → ι}
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) (hd : ∀ i j, e₁ i ≠ e₂ j) :
    MeasurePreserving (fun x : ι → Z => (x ∘ e₁, x ∘ e₂)) (Measure.pi fun _ => P)
      ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : κ₁ ⊕ κ₂ => P)).comp
    (PriceOfTable.mp_comp_inj P (e := Sum.elim e₁ e₂) (h₁.sumElim h₂ hd))

/-- Cutting three disjoint blocks out of a sample. -/
lemma mp_three {ι κ₁ κ₂ κ₃ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    {e₁ : κ₁ → ι} {e₂ : κ₂ → ι} {e₃ : κ₃ → ι}
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) (h₃ : Function.Injective e₃)
    (h12 : ∀ i j, e₁ i ≠ e₂ j) (h13 : ∀ i j, e₁ i ≠ e₃ j) (h23 : ∀ i j, e₂ i ≠ e₃ j) :
    MeasurePreserving (fun x : ι → Z => (x ∘ e₁, (x ∘ e₂, x ∘ e₃))) (Measure.pi fun _ => P)
      ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))) :=
  ((MeasurePreserving.id (Measure.pi fun _ : κ₁ => P)).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : κ₂ ⊕ κ₃ => P))).comp
    (mp_two P h₁ (e₂ := Sum.elim e₂ e₃) (h₂.sumElim h₃ h23) fun i j => by
      rcases j with j | j
      · exact h12 i j
      · exact h13 i j)

omit [IsProbabilityMeasure P] in
lemma mp_point : MeasurePreserving (fun y : Unit → Z => y ()) (Measure.pi fun _ => P) P :=
  measurePreserving_funUnique P Unit

end Glue

section TwoCopies
variable {W V V' : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace V'] {μ : Measure W} {ρ : Measure V}
  {ρ' : Measure V'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']

lemma mp_drop_right : MeasurePreserving (fun q : W × (V × V') => (q.1, q.2.1)) (μ.prod (ρ.prod ρ')) (μ.prod ρ) :=
  (MeasurePreserving.id μ).prod measurePreserving_fst

lemma mp_drop_mid : MeasurePreserving (fun q : W × (V × V') => (q.1, q.2.2)) (μ.prod (ρ.prod ρ')) (μ.prod ρ') :=
  (MeasurePreserving.id μ).prod measurePreserving_snd

/-- Two blocks that are independent given `w`: the mean product is the mean of the product of the partial means. -/
theorem two_copies {Φ : W × V → ℝ} {Ψ : W × V' → ℝ} (hΦ : MemLp Φ 2 (μ.prod ρ)) (hΨ : MemLp Ψ 2 (μ.prod ρ')) :
    Integrable (fun q : W × (V × V') => Φ (q.1, q.2.1) * Ψ (q.1, q.2.2)) (μ.prod (ρ.prod ρ')) ∧
    ∫ q : W × (V × V'), Φ (q.1, q.2.1) * Ψ (q.1, q.2.2) ∂(μ.prod (ρ.prod ρ'))
      = ∫ w, (∫ v, Φ (w, v) ∂ρ) * ∫ v, Ψ (w, v) ∂ρ' ∂μ := by
  have hi : Integrable (fun q : W × (V × V') => Φ (q.1, q.2.1) * Ψ (q.1, q.2.2)) (μ.prod (ρ.prod ρ')) :=
    (hΦ.comp_measurePreserving mp_drop_right).integrable_mul (hΨ.comp_measurePreserving mp_drop_mid)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  exact integral_prod_mul (fun v => Φ (w, v)) fun v => Ψ (w, v)

end TwoCopies

end Reciprocity
