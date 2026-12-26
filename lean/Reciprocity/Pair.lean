import Reciprocity.Pull
import Reciprocity.Rows
/-! # Two scored rows that lie in each other's training sets

Model one is trained on `A` and scored at `i`, model two is trained on `A'` and scored at `j`, with `j ∈ A` and `i ∈ A'`. The mean
product of the two centred losses is the reciprocal product `recip` at the number of shared rows. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Pair
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {n : ℕ} {A A' : Finset ι} {i j : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma enum_ne {B : Finset ι} {r : ℕ} (h : B.card = r) (hi : i ∉ B) (k : Fin r) : enum B h k ≠ i :=
  fun e => hi (e ▸ enum_mem B h k)

omit [Fintype ι] [DecidableEq ι] in
lemma enum_ne_enum {B B' : Finset ι} {r r' : ℕ} (h : B.card = r) (h' : B'.card = r') (hd : ∀ a ∈ B, a ∉ B') (k : Fin r) (l : Fin r') :
    enum B h k ≠ enum B' h' l := fun e => hd _ (enum_mem B h k) (e ▸ enum_mem B' h' l)

omit [Fintype ι] [MeasurableSpace Z] in
/-- The training rows: the shared ones, the row `j`, and the rest. -/
lemma map_three {A M : Finset ι} (hM : M ⊆ A) (hj : j ∈ A) (hj' : j ∉ M) (x : ι → Z) :
    A.val.map x = M.val.map x + {x j} + ((A \ M) \ {j}).val.map x := by
  rw [map_split hM x, map_split (Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨hj, hj'⟩)) x, ← add_assoc]
  rfl

theorem pair_eq (h : SqAt T P ν n) (hA : A.card = n) (hA' : A'.card = n) (hi : i ∉ A) (hj : j ∉ A') (hij : j ∈ A) (hji : i ∈ A')
    {c : ℕ} (hc : (A ∩ A').card = c) :
    ∫ q, held T P A i q * held T P A' j q ∂(Measure.pi fun _ : ι => P).prod ν = recip T P ν n c := by
  have hiM : i ∉ A ∩ A' := fun h => hi (Finset.mem_inter.1 h).1
  have hjM : j ∉ A ∩ A' := fun h => hj (Finset.mem_inter.1 h).2
  have c1 : (A \ (A ∩ A')).card = n - c := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hA, hc]
  have c2 : (A' \ (A ∩ A')).card = n - c := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hA', hc]
  have j1 : j ∈ A \ (A ∩ A') := Finset.mem_sdiff.2 ⟨hij, hjM⟩
  have i2 : i ∈ A' \ (A ∩ A') := Finset.mem_sdiff.2 ⟨hji, hiM⟩
  have hcn : c + 1 ≤ n := by have := Finset.card_pos.2 ⟨j, j1⟩; omega
  let B := (A \ (A ∩ A')) \ {j}
  let B' := (A' \ (A ∩ A')) \ {i}
  have hB : B.card = n - (c + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 j1), c1, Finset.card_singleton]; omega
  have hB' : B'.card = n - (c + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 i2), c2, Finset.card_singleton]; omega
  have bA : ∀ a ∈ B, a ∈ A ∧ a ∉ A ∩ A' ∧ a ≠ j := fun a ha => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
    exact ⟨(Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h1).2, fun e => h2 (Finset.mem_singleton.2 e)⟩
  have bA' : ∀ a ∈ B', a ∈ A' ∧ a ∉ A ∩ A' ∧ a ≠ i := fun a ha => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
    exact ⟨(Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h1).2, fun e => h2 (Finset.mem_singleton.2 e)⟩
  -- the five blocks of rows are independent
  have cut := mp_three P (e₁ := enum (A ∩ A') hc) (e₂ := Sum.elim (fun _ : Unit => i) fun _ : Unit => j)
    (e₃ := Sum.elim (enum B hB) (enum B' hB')) (enum_injective _ hc)
    (Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
      fun _ _ (e : i = j) => hi (e ▸ hij))
    ((enum_injective _ hB).sumElim (enum_injective _ hB') (enum_ne_enum hB hB' fun a ha ha' =>
      (bA a ha).2.1 (Finset.mem_inter.2 ⟨(bA a ha).1, (bA' a ha').1⟩)))
    (fun k l => by rcases l with l | l; exacts [enum_ne hc hiM k, enum_ne hc hjM k])
    (fun k l => by
      rcases l with l | l
      exacts [enum_ne_enum hc hB (fun a ha ha' => (bA a ha').2.1 ha) k l, enum_ne_enum hc hB' (fun a ha ha' => (bA' a ha').2.1 ha) k l])
    (fun k l => by
      rcases k with k | k <;> rcases l with l | l
      exacts [(enum_ne hB (fun h => hi (bA _ h).1) l).symm, (enum_ne hB' (fun h => (bA' _ h).2.2 rfl) l).symm,
        (enum_ne hB (fun h => (bA _ h).2.2 rfl) l).symm, (enum_ne hB' (fun h => hj (bA' _ h).1) l).symm])
  let ρ : Measure (Fin (n - (c + 1)) → Z) := Measure.pi fun _ => P
  have f2 := ((mp_point P).prod (mp_point P)).comp (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Unit => P))
  have f3 := measurePreserving_sumPiEquivProdPi (fun _ : Fin (n - (c + 1)) ⊕ Fin (n - (c + 1)) => P)
  have g1 := (((MeasurePreserving.id (Measure.pi fun _ : Fin c => P)).prod (f2.prod f3)).comp cut).prod (MeasurePreserving.id ν)
  have a1 := (measurePreserving_prodAssoc ν (Measure.pi fun _ : Fin c => P) ((P.prod P).prod (ρ.prod ρ))).symm MeasurableEquiv.prodAssoc
  have a2 := (measurePreserving_prodAssoc (ν.prod (Measure.pi fun _ : Fin c => P)) (P.prod P) (ρ.prod ρ)).symm MeasurableEquiv.prodAssoc
  have mp : MeasurePreserving (fun q : (ι → Z) × 𝒰 =>
      (((q.2, q.1 ∘ enum (A ∩ A') hc), (q.1 i, q.1 j)), (q.1 ∘ enum B hB, q.1 ∘ enum B' hB')))
      ((Measure.pi fun _ : ι => P).prod ν) ((pairLaw P ν c).prod (ρ.prod ρ)) :=
    (a2.comp (a1.comp Measure.measurePreserving_swap)).comp g1
  obtain ⟨-, u2⟩ := h.integrand hcn
  have v2 := u2.comp_measurePreserving
    ((mp_flip (μ := ν.prod (Measure.pi fun _ : Fin c => P)) (P := P)).prod (MeasurePreserving.id ρ))
  obtain ⟨t1, t2⟩ := two_copies u2 v2
  rw [(pull_facts h hcn).2.1]
  refine Eq.trans ?_ t2
  rw [← Ladder.mp_integral mp t1.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show gl T P q.2 (A.val.map q.1) (q.1 i) * gl T P q.2 (A'.val.map q.1) (q.1 j)
    = gl T P q.2 (rows (q.1 ∘ enum (A ∩ A') hc) + {q.1 j} + rows (q.1 ∘ enum B hB)) (q.1 i)
      * gl T P q.2 (rows (q.1 ∘ enum (A ∩ A') hc) + {q.1 i} + rows (q.1 ∘ enum B' hB')) (q.1 j)
  rw [rows_enum, rows_enum, rows_enum, ← map_three Finset.inter_subset_left hij hjM, ← map_three Finset.inter_subset_right hji hiM]

end Pair

end Reciprocity
