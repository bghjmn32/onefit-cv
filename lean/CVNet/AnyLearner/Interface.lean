import CVNet.StatV
/-! # The interface: two tables of deletion differences with bounded operator norm

`DeletionTables A P A₀ c₀ Cω ℓ` is everything the theorem on arbitrary learners asks for. The
learner enters through its `K`-fold procedure `A` only. Nothing is assumed about the
concentration of a Stein factor, about the stability of the variance estimate, or about readouts
with coefficients independent of the readout point: these are derived. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Second-order deletion difference of the held-out loss at `p`: remove `q`, remove `r`, remove
both. -/
def del2 (x : Pt K b → Z) (p q r : Pt K b) : ℝ :=
  A.loss x p ∅ - A.loss x p {q} - A.loss x p {r} + A.loss x p {r, q}

/-- The interface `𝓘(ℓ)`, with `n = K b`. -/
structure DeletionTables (A₀ c₀ Cω ℓ : ℝ) where
  /-- the good event; it may depend on all the data -/
  good : Set (Pt K b → Z)
  measurable_good : MeasurableSet good
  /-- losses are bounded -/
  bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀
  /-- the good event fails with probability at most `Cω / n⁸` -/
  prob : (sampleLaw K b P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8
  /-- deleting one training point, possibly after another one has been deleted, moves each held-out
  loss by at most `ℓ / √n` -/
  entry : ∀ x ∈ good, ∀ (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 →
    |A.loss x p B - A.loss x p (insert j B)| ≤ ℓ / √((K : ℝ) * b)
  /-- for each fold, the table of first-order deletion differences has operator norm at most `ℓ` -/
  first : ∀ x ∈ good, ∀ (k : Fin K) (c : Pt K b → ℝ),
    ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
        c r * (A.loss x (k, i) ∅ - A.loss x (k, i) {r})) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2
  /-- for each fold, the table of second-order deletion differences, unfolded to a matrix with rows
  `(i, q)` and columns `r`, has operator norm at most `ℓ` -/
  second : ∀ x ∈ good, ∀ (k : Fin K) (c : Pt K b → ℝ),
    ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
        (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q), c r * A.del2 x (k, i) q r) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2
  /-- `ℓ` may grow with `n`, and is at least `√log(e n)` -/
  one_le : 1 ≤ ℓ
  log_le : Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2
  /-- the true variance is bounded away from zero -/
  nondeg : c₀ ≤ A.s2 P

end CVArray

/-- `n = K b ≥ 4`. -/
theorem four_le_size {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) : (4 : ℝ) ≤ (K : ℝ) * b := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  {A₀ c₀ Cω ℓ : ℝ}

/-- Larger constants give a weaker interface. -/
def weaken (T : A.DeletionTables P A₀ c₀ Cω ℓ) {A₁ C₁ : ℝ} (h1 : A₀ ≤ A₁) (h2 : Cω ≤ C₁) :
    A.DeletionTables P A₁ c₀ C₁ ℓ where
  good := T.good
  measurable_good := T.measurable_good
  bdd := fun x k B ζ => (T.bdd x k B ζ).trans h1
  prob := T.prob.trans (div_le_div_of_nonneg_right h2 (by positivity))
  entry := T.entry
  first := T.first
  second := T.second
  one_le := T.one_le
  log_le := T.log_le
  nondeg := T.nondeg

theorem abs_loss_le (T : A.DeletionTables P A₀ c₀ Cω ℓ) (x : Pt K b → Z) (p : Pt K b)
    (B : Finset (Pt K b)) : |A.loss x p B| ≤ A₀ := T.bdd x p.1 B (x p)

theorem abs_loss_sub_le (T : A.DeletionTables P A₀ c₀ Cω ℓ) (x : Pt K b → Z) (p : Pt K b)
    (B B' : Finset (Pt K b)) : |A.loss x p B - A.loss x p B'| ≤ 2 * A₀ :=
  (abs_sub _ _).trans (by linarith [T.abs_loss_le x p B, T.abs_loss_le x p B'])

end CVArray.DeletionTables

end CVNet
