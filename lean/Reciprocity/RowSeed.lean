import Reciprocity.Average
import Reciprocity.Readings
/-! # Randomness attached to rows

A model reads the rows `S` of the sample together with randomness `u` that is shared by all fits and may refer to the rows by name:
bootstrap lists, orders of presentation. Given `u` the model is not symmetric in its rows. `Exch` says that a renaming of the rows can be
undone by a change of `u` that preserves its law. Then the second moment of the mean loss given some of the training rows depends on
their number only, and this curve is convex. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)

namespace Reciprocity

section Def
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b : ℕ}

/-- The loss of a model that reads the rows `S` of the sample is local, measurable and square integrable at a new row. -/
structure RowFit (loss : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) (n : ℕ) : Prop where
  loc : ∀ u S x y z, (∀ p ∈ S, x p = y p) → loss u S x z = loss u S y z
  meas : ∀ S, S.card = n → Measurable fun q : (Pt K b → Z) × (𝒰 × Z) => loss q.2.1 S q.1 q.2.2
  sq : ∀ S, S.card = n → MemLp (fun q : (Pt K b → Z) × (𝒰 × Z) => loss q.2.1 S q.1 q.2.2) 2 ((dataLaw K b P).prod (ν.prod P))

/-- At training size `n`, a renaming of the rows can be undone by a change of the randomness that preserves its law. -/
def Exch (loss : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ) (ν : Measure 𝒰) (n : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Pt K b)) (S : Finset (Pt K b)), S.card = n → ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
    ∀ u x z, loss (φ u) (S.map σ.toEmbedding) x z = loss u S (x ∘ σ) z

/-- The centred loss at a fresh row of the model that reads the rows `S`. -/
noncomputable def cl (loss : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ) (P : Measure Z) (S : Finset (Pt K b))
    (q : (Pt K b → Z) × (𝒰 × Z)) : ℝ := loss q.2.1 S q.1 q.2.2 - ∫ ζ, loss q.2.1 S q.1 ζ ∂P

end Def

section Perm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A permutation that carries one pair of nested sets to another pair with the same sizes. -/
lemma exists_perm {S S' B B' : Finset ι} (hS : S.card = S'.card) (hB : B.card = B'.card) (hBS : B ⊆ S) (hBS' : B' ⊆ S') :
    ∃ σ : Equiv.Perm ι, S.map σ.toEmbedding = S' ∧ B.map σ.toEmbedding = B' := by
  have key : ∀ c : Bool × Bool, Fintype.card {a // (decide (a ∈ S), decide (a ∈ B)) = c}
      = Fintype.card {a // (decide (a ∈ S'), decide (a ∈ B')) = c} := by
    have h : ∀ (S B : Finset ι) (hBS : B ⊆ S) (c : Bool × Bool), Fintype.card {a // (decide (a ∈ S), decide (a ∈ B)) = c}
        = match c with
          | (true, true) => B.card
          | (true, false) => S.card - B.card
          | (false, true) => 0
          | (false, false) => Fintype.card ι - S.card := by
      intro S B hBS c
      rw [Fintype.card_subtype]
      rcases c with ⟨c1, c2⟩
      cases c1 <;> cases c2 <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
      · rw [← Finset.card_compl]; congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        exact ⟨fun h => h.1, fun h => ⟨h, fun h' => h (hBS h')⟩⟩
      · rw [Finset.card_eq_zero]; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => h.1 (hBS h.2)
      · rw [← Finset.card_sdiff_of_subset hBS]; congr 1; ext a; simp
      · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hBS h, h⟩⟩
    intro c
    rw [h S B hBS c, h S' B' hBS' c, hS, hB]
  have fib : ∀ (f g : ι → Bool × Bool), (∀ c, Fintype.card {a // f a = c} = Fintype.card {a // g a = c}) → ∃ σ : ι ≃ ι, ∀ a, g (σ a) = f a :=
    fun f g h => ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (h c), fun a => Equiv.ofFiberEquiv_map _ a⟩
  obtain ⟨σ, hσ⟩ := fib _ _ key
  have h1 : ∀ a, σ a ∈ S' ↔ a ∈ S := fun a => decide_eq_decide.1 (Prod.ext_iff.1 (hσ a)).1
  have h2 : ∀ a, σ a ∈ B' ↔ a ∈ B := fun a => decide_eq_decide.1 (Prod.ext_iff.1 (hσ a)).2
  refine ⟨σ, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_map_equiv]
    rw [← h1, Equiv.apply_symm_apply]
  · ext a
    simp only [Finset.mem_map_equiv]
    rw [← h2, Equiv.apply_symm_apply]

end Perm

section Facts
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b n : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {loss : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ} {S B : Finset (Pt K b)}

omit [MeasurableSpace 𝒰] in
lemma cl_mean (S : Finset (Pt K b)) (x : Pt K b → Z) (u : 𝒰) : ∫ z, cl loss P S (x, (u, z)) ∂P = 0 := PriceOfTable.integral_center _

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] in
lemma cl_ignores (loc : ∀ u S x y z, (∀ p ∈ S, x p = y p) → loss u S x z = loss u S y z) (S : Finset (Pt K b)) :
    Ignores (univ \ S) (cl loss P S) := fun x y r => by
  have e : ∀ z, loss r.1 S (put (univ \ S) x y) z = loss r.1 S x z := fun z =>
    loc r.1 S _ _ z fun p hp => Ladder.put_not_mem (by simp [hp]) x y
  show loss r.1 S (put (univ \ S) x y) r.2 - ∫ ζ, loss r.1 S (put (univ \ S) x y) ζ ∂P = loss r.1 S x r.2 - ∫ ζ, loss r.1 S x ζ ∂P
  simp only [e]

lemma RowFit.l2 (h : RowFit loss P ν n) (hS : S.card = n) : L2 P (ν.prod P) (cl loss P S) := by
  have a := Ladder.mp_assoc (dataLaw K b P) ν P
  have a' := Ladder.mp_assoc' (dataLaw K b P) ν P
  have m : Measurable fun q : ((Pt K b → Z) × 𝒰) × Z => loss q.1.2 S q.1.1 q.2 := (h.meas S hS).comp a.measurable
  have m2 : Measurable fun q : (Pt K b → Z) × 𝒰 => ∫ ζ, loss q.2 S q.1 ζ ∂P := (m.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have s2 := Ladder.memLp_integral_right m ((h.sq S hS).comp_measurePreserving a)
  exact ⟨(h.meas S hS).sub ((m2.comp measurable_fst).comp a'.measurable),
    (h.sq S hS).sub ((s2.comp_measurePreserving measurePreserving_fst).comp_measurePreserving a')⟩

/-- The second moment of the partial mean is the same after a renaming of the rows. -/
lemma avg2_perm (h : RowFit loss P ν n) (hE : Exch loss ν n) (hS : S.card = n) (σ : Equiv.Perm (Pt K b)) (B : Finset (Pt K b)) :
    avg2 P (ν.prod P) (univ \ B.map σ.toEmbedding) (cl loss P (S.map σ.toEmbedding)) = avg2 P (ν.prod P) (univ \ B) (cl loss P S) := by
  obtain ⟨φ, hφ, e⟩ := hE σ S hS
  have hS' : (S.map σ.toEmbedding).card = n := by rw [Finset.card_map, hS]
  have c : ∀ x u z, cl loss P (S.map σ.toEmbedding) (x, (φ u, z)) = cl loss P S (x ∘ σ, (u, z)) := fun x u z => by
    show loss (φ u) (S.map σ.toEmbedding) x z - ∫ ζ, loss (φ u) (S.map σ.toEmbedding) x ζ ∂P = loss u S (x ∘ σ) z - ∫ ζ, loss u S (x ∘ σ) ζ ∂P
    simp only [e]
  have p : MeasurePreserving (fun x : Pt K b → Z => x ∘ σ) (dataLaw K b P) (dataLaw K b P) := PriceOfTable.mp_comp_inj P σ.injective
  have t : ∀ x y : Pt K b → Z, put (univ \ B.map σ.toEmbedding) x y ∘ σ = put (univ \ B) (x ∘ σ) (y ∘ σ) := fun x y => by
    funext q
    by_cases hq : q ∈ B <;> simp [put, hq]
  have A : ∀ x u z, avgOver P (univ \ B.map σ.toEmbedding) (cl loss P (S.map σ.toEmbedding)) (x, (φ u, z))
      = avgOver P (univ \ B) (cl loss P S) (x ∘ σ, (u, z)) := fun x u z => by
    unfold avgOver
    simp only [c, t]
    exact Ladder.mp_integral p (f := fun y => cl loss P S (put (univ \ B) (x ∘ σ) y, (u, z)))
      ((h.l2 hS).meas.comp ((((Ladder.measurable_put _).comp (measurable_const.prodMk measurable_id))).prodMk measurable_const)).aestronglyMeasurable
  have m1 : MeasurePreserving (fun q : (Pt K b → Z) × (𝒰 × Z) => (q.1, (φ q.2.1, q.2.2))) ((dataLaw K b P).prod (ν.prod P))
      ((dataLaw K b P).prod (ν.prod P)) := (MeasurePreserving.id _).prod (hφ.prod (MeasurePreserving.id P))
  have m2 : MeasurePreserving (fun q : (Pt K b → Z) × (𝒰 × Z) => (q.1 ∘ σ, q.2)) ((dataLaw K b P).prod (ν.prod P))
      ((dataLaw K b P).prod (ν.prod P)) := p.prod (MeasurePreserving.id _)
  unfold avg2
  rw [← Ladder.mp_integral m1 ((h.l2 hS').avg _).sq.integrable_sq.aestronglyMeasurable,
    ← Ladder.mp_integral m2 ((h.l2 hS).avg _).sq.integrable_sq.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
    show avgOver P _ (cl loss P (S.map σ.toEmbedding)) (q.1, (φ q.2.1, q.2.2)) ^ 2 = _
    rw [A])

/-- Only the number of rows that are kept matters. -/
theorem exists_curve (h : RowFit loss P ν n) (hE : Exch loss ν n) :
    ∃ R : ℕ → ℝ, ∀ S B : Finset (Pt K b), S.card = n → B ⊆ S → avg2 P (ν.prod P) (univ \ B) (cl loss P S) = R B.card := by
  classical
  refine ⟨fun c => if t : ∃ q : Finset (Pt K b) × Finset (Pt K b), q.1.card = n ∧ q.2 ⊆ q.1 ∧ q.2.card = c
    then avg2 P (ν.prod P) (univ \ t.choose.2) (cl loss P t.choose.1) else 0, fun S B hS hB => ?_⟩
  have t : ∃ q : Finset (Pt K b) × Finset (Pt K b), q.1.card = n ∧ q.2 ⊆ q.1 ∧ q.2.card = B.card := ⟨(S, B), hS, hB, rfl⟩
  show _ = if t : ∃ q : Finset (Pt K b) × Finset (Pt K b), q.1.card = n ∧ q.2 ⊆ q.1 ∧ q.2.card = B.card
    then avg2 P (ν.prod P) (univ \ t.choose.2) (cl loss P t.choose.1) else 0
  rw [dite_eq_left t]
  obtain ⟨c1, c2, c3⟩ := t.choose_spec
  obtain ⟨σ, s1, s2⟩ := exists_perm (c1.trans hS.symm) c3 c2 hB
  have e := avg2_perm h hE c1 σ t.choose.2
  rw [s1, s2] at e
  exact e

end Facts

end Reciprocity
