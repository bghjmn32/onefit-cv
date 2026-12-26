import Reciprocity.RowSeed
import Reciprocity.OwnSeed
/-! # Shared randomness that refers to places in the training list

A learner reads its training rows as a list and draws places in this list, with the same randomness `u` in every fit, as with one fixed
random state. If a permutation of the list can be undone by a change of `u` that preserves its law, the learner fits the frame of
randomness attached to rows, for any fixed way to list a set of rows. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (Pt dataLaw)

namespace Reciprocity

section List
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b n : ℕ} {T : 𝒰 → List Z → Z → ℝ} {P : Measure Z}
  [IsProbabilityMeasure P] {ν : Measure 𝒰} [IsProbabilityMeasure ν] {ord : Finset (Pt K b) → List (Pt K b)}

/-- The learner on sets of rows that lists the rows by `ord`. -/
def listed (T : 𝒰 → List Z → Z → ℝ) (ord : Finset (Pt K b) → List (Pt K b)) (u : 𝒰) (S : Finset (Pt K b)) (x : Pt K b → Z) (z : Z) : ℝ :=
  T u ((ord S).map x) z

theorem listed_fit (hord : ∀ S, (ord S : Multiset (Pt K b)) = S.val)
    (hmeas : Measurable fun q : 𝒰 × (Fin n → Z) × Z => T q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin n → Z) × Z => T q.1 (List.ofFn q.2.1) q.2.2) 2 (ν.prod ((Measure.pi fun _ : Fin n => P).prod P))) :
    RowFit (listed T ord) P ν n := by
  have key : ∀ S : Finset (Pt K b), S.card = n → ∃ m : (Pt K b → Z) × (𝒰 × Z) → 𝒰 × (Fin n → Z) × Z,
      MeasurePreserving m ((dataLaw K b P).prod (ν.prod P)) (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) ∧
      (fun q : (Pt K b → Z) × (𝒰 × Z) => listed T ord q.2.1 S q.1 q.2.2)
        = (fun q : 𝒰 × (Fin n → Z) × Z => T q.1 (List.ofFn q.2.1) q.2.2) ∘ m := fun S hS => by
    obtain ⟨t, t1, -, t3⟩ := enumL (Z := Z) (hord S) hS
    refine ⟨fun q => (q.2.1, (q.1 ∘ t, q.2.2)), (mp_left_comm (Measure.pi fun _ : Fin n => P) ν P).comp
      ((PriceOfTable.mp_comp_inj P t1).prod (MeasurePreserving.id (ν.prod P))), funext fun q => ?_⟩
    show T q.2.1 ((ord S).map q.1) q.2.2 = T q.2.1 (List.ofFn (q.1 ∘ t)) q.2.2
    rw [t3]
  refine ⟨fun u S x y z h => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · unfold listed
    rw [List.map_congr_left fun p hp => h p (by rw [← Finset.mem_val, ← hord S, Multiset.mem_coe]; exact hp)]
  · obtain ⟨m, m1, m2⟩ := key S hS
    rw [m2]; exact hmeas.comp m1.measurable
  · obtain ⟨m, m1, m2⟩ := key S hS
    rw [m2]; exact hsq.comp_measurePreserving m1

omit [MeasurableSpace Z] [IsProbabilityMeasure ν] in
theorem listed_exch (hord : ∀ S, (ord S : Multiset (Pt K b)) = S.val)
    (hsym : ∀ σ : Equiv.Perm (Fin n), ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
      ∀ u (x : Fin n → Z) z, T (φ u) (List.ofFn (x ∘ σ)) z = T u (List.ofFn x) z) :
    Exch (listed T ord) ν n := fun σ S hS => by
  obtain ⟨t, t1, t2, t3⟩ := enumL (Z := Z) (hord S) hS
  obtain ⟨t', t1', t2', t3'⟩ := enumL (Z := Z) (hord (S.map σ.toEmbedding)) (by rw [Finset.card_map, hS])
  -- the places of the renamed rows
  have ex : ∀ a : Fin n, ∃ c : Fin n, σ (t c) = t' a := fun a => by
    obtain ⟨p, hp, e⟩ := Finset.mem_map.1 (t2' a)
    have im : (univ.image t : Finset (Pt K b)) = S := Finset.eq_of_subset_of_card_le (fun q hq => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq; exact t2 c) (by rw [Finset.card_image_of_injective _ t1, Finset.card_univ, Fintype.card_fin, hS])
    rw [← im] at hp
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨c, e⟩
  choose τ hτ using ex
  have inj : Function.Injective τ := fun a a' h => t1' (by rw [← hτ a, ← hτ a', h])
  obtain ⟨φ, hφ, e⟩ := hsym (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 inj))
  refine ⟨φ, hφ, fun u x z => ?_⟩
  show T (φ u) ((ord (S.map σ.toEmbedding)).map x) z = T u ((ord S).map (x ∘ σ)) z
  rw [t3', t3, ← e u ((x ∘ σ) ∘ t) z]
  congr 2
  funext a
  show x (t' a) = x (σ (t (τ a)))
  rw [hτ]

end List

end Reciprocity
