import CVNet.SeedTransformer
import Mathlib.Probability.UniformOn
/-! # Batches drawn uniformly at random

`BatchDraw K b T m`: one choice, for every fold and every step, of `m` training points of the fold. `uniformDraw`: the uniform law on these choices, which is sampling without replacement within a batch, independently over steps
and folds. `seedBatches_draw`: these batches satisfy the hypothesis `SeedBatches` of the theorems with random batches, for every batch size `m ≥ 1` with `(K-1) b ≤ ρ m`; `batchDraw_nonempty`: they exist for `m ≤ (K-1) b`. -/

open MeasureTheory Finset Function

namespace CVNet

/-- For every fold `k` and every step `t < T`, a set of `m` training points of fold `k`. -/
abbrev BatchDraw (K b T m : ℕ) : Type := (k : Fin K) → Fin T → {s : Finset (Pt K b) // s ⊆ GDSpec.trainPts k ∅ ∧ s.card = m}

instance (K b T m : ℕ) : MeasurableSpace (BatchDraw K b T m) := ⊤

instance (K b T m : ℕ) : DiscreteMeasurableSpace (BatchDraw K b T m) := ⟨fun _ => trivial⟩

/-- The batch of fold `k` at step `t`; after the last step it does not matter. -/
def BatchDraw.batch {K b T m : ℕ} (w : BatchDraw K b T m) (k : Fin K) (t : ℕ) : Finset (Pt K b) := if h : t < T then (w k ⟨t, h⟩).1 else ∅

/-- Batches of `m` training points exist for every `m` up to the size `(K-1) b` of the training set. -/
theorem batchDraw_nonempty {K b T m : ℕ} (hm : (m : ℝ) ≤ ((K : ℝ) - 1) * b) : Nonempty (BatchDraw K b T m) := by
  refine ⟨fun k _ => ?_⟩
  have h1 : m ≤ (GDSpec.trainPts k (∅ : Finset (Pt K b))).card := by
    have h2 := card_trainPts_empty (b := b) k
    rw [← h2] at hm
    exact_mod_cast hm
  exact ⟨(exists_subset_card_eq h1).choose, (exists_subset_card_eq h1).choose_spec⟩

/-- **Random batches of fixed size are random batches in the sense of the theorems**, under every law of the draw. -/
theorem seedBatches_draw {K b T m : ℕ} {ρ : ℝ} (hm : 1 ≤ m) (hρ : ((K : ℝ) - 1) * b ≤ ρ * m) : SeedBatches K b T ρ (BatchDraw.batch : BatchDraw K b T m → Fin K → ℕ → Finset (Pt K b)) where
  meas _ _ _ := MeasurableSet.of_discrete
  batches w :=
    { nonempty := fun k t ht => by
        show (if h : t < T then (w k ⟨t, h⟩).1 else ∅).Nonempty
        rw [dite_eq_left ht, ← card_pos, (w k ⟨t, ht⟩).2.2]
        exact hm
      subset := fun k t ht => by
        show (if h : t < T then (w k ⟨t, h⟩).1 else ∅) ⊆ _
        rw [dite_eq_left ht]
        exact (w k ⟨t, ht⟩).2.1
      size := fun k t ht => by
        show _ ≤ ρ * ((if h : t < T then (w k ⟨t, h⟩).1 else ∅ : Finset (Pt K b)).card : ℝ)
        rw [dite_eq_left ht, (w k ⟨t, ht⟩).2.2]
        exact hρ }

/-- **Sampling without replacement within a batch, independently over steps and folds**: the uniform law on all choices. -/
noncomputable def uniformDraw (K b T m : ℕ) : Measure (BatchDraw K b T m) := ProbabilityTheory.uniformOn Set.univ

instance (K b T m : ℕ) [Nonempty (BatchDraw K b T m)] : IsProbabilityMeasure (uniformDraw K b T m) := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

end CVNet
