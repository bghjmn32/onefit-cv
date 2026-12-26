import EchoFit.Final
/-! # One more fit reads the missing term: definitions

A `K`-fold run has been completed and the held-out losses of fold `k` have been looked at. One more model is trained: the model
of fold `q` without a random group `D` of points of fold `k`. A point enters `D` with a probability that grows linearly with its
held-out loss. The average loss of the new model on fold `q` is compared with its weighted average loss on the points of `D`,
which it has not seen either. This number reads the cross-fold part of the variance.

The random numbers are `b` independent uniform numbers, one for each point of fold `k`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb)

namespace OneFit

universe u

/-! ### The algorithm -/

/-- Deletion probability of a point with held-out loss zero. -/
noncomputable def base (s : ℝ) (b h : ℕ) : ℝ := (h : ℝ) / ((1 + s) * b)

/-- Slope of the deletion probability as a function of the held-out loss. `M` is a known bound on the absolute losses. -/
noncomputable def slope (s M : ℝ) (b h : ℕ) : ℝ := s * base s b h / M

/-- Deletion probability of a point with held-out loss `e`. For `|e| ≤ M` and `0 < s < 1` it lies between
`(1 - s) h / ((1 + s) b)` and `h / b`. -/
noncomputable def incl (s M : ℝ) (b h : ℕ) (e : ℝ) : ℝ := base s b h + slope s M b h * e

/-- The reading. `old` are the held-out losses of fold `k` in the `K`-fold run, `new` the losses of the additional model on
the points of fold `q`, `back` its losses on the points of fold `k`, of which only those in the deleted group `D` are used. -/
noncomputable def reading (s M : ℝ) (K h : ℕ) {b : ℕ} (old new back : Fin b → ℝ) (D : Finset (Fin b)) : ℝ :=
  -(((K : ℝ) - 1) / slope s M b h) *
    ((∑ j, new j) / b - (∑ i, old i) / b - (∑ i ∈ D, (back i - old i) / incl s M b h (old i)) / b)

/-! ### Set functions of the deleted group -/

/-- Average first-order table: average change of the value at `i` when `r` is removed as well, over a random group with
selection probabilities `p` that does not contain `r`. -/
noncomputable def meanTab {b : ℕ} (Φ : Finset (Fin b) → Fin b → ℝ) (p : Fin b → ℝ) (r i : Fin b) : ℝ :=
  Ex p fun H => d1 Φ (H.erase r) r i

/-- The range of sizes: `b` points per fold, about `h` of them removed, `ℓ` the size of the tables. -/
structure Wide (b h : ℕ) (ℓ : ℝ) : Prop where
  pos : 0 < b
  one_le : 1 ≤ ℓ
  log_le : Real.log (Real.exp 1 * b) ≤ ℓ ^ 2
  big : 30 * Real.log (Real.exp 1 * b) ≤ h
  few : 40 * (h : ℝ) ≤ b

/-! ### The learner -/

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

/-- Deletion probabilities of the points of fold `k`, computed from their held-out losses. -/
noncomputable def incls (s M : ℝ) (h : ℕ) (k : Fin K) (x : CVNet.Pt K b → Z) (i : Fin b) : ℝ :=
  incl s M b h (A.loss x (k, i) ∅)

/-- The same probabilities computed from models that have not seen the point `j` of fold `q`. -/
noncomputable def inclsOff (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (j i : Fin b) : ℝ :=
  incl s M b h (cross A x k q {j} i)

/-- Losses at the points of fold `k` of the model of fold `q` that has been trained without the points `D` of fold `k`. -/
def back (x : CVNet.Pt K b → Z) (q k : Fin K) (D : Finset (Fin b)) (i : Fin b) : ℝ := A.φ x q (D.map (emb k)) (x (k, i))

/-- The estimate `Ĉ₁` of the missing term from one more fit, for the pair of folds `(k, q)`: a function of the data `x` and of
the uniform numbers `t`. -/
noncomputable def Cone (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (t : Fin b → ℝ) : ℝ :=
  let D := pick (incls A s M h k x) t
  reading s M K h (fun i => A.loss x (k, i) ∅) (cross A x q k D) (back A x q k D) D

/-- Centred losses of fold `q` after the points `D` of fold `k` have been removed. -/
noncomputable def crossJ (P : Measure Z) (x : CVNet.Pt K b → Z) (q k : Fin K) (D : Finset (Fin b)) (j : Fin b) : ℝ :=
  A.J P x (q, j) (D.map (emb k))

/-- Error of the control group: the weighted average loss of the additional model on the deleted points, corrected with the old
losses, against the true risk of this model. -/
noncomputable def control (P : Measure Z) (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (D : Finset (Fin b)) : ℝ :=
  (∑ i, A.loss x (k, i) ∅) / b + (∑ i ∈ D, (back A x q k D i - A.loss x (k, i) ∅) / incls A s M h k x i) / b
    - A.risk P x q (D.map (emb k))

/-- Law of the uniform numbers. -/
noncomputable def dice (b : ℕ) : Measure (Fin b → ℝ) := Measure.pi fun _ : Fin b => unif

instance (b : ℕ) : IsProbabilityMeasure (dice b) := by unfold dice; infer_instance

end Learner

/-- The error of one reading: `n h^{-3/2} + ℓ³ h / n` with `n = K b`. -/
noncomputable def rate (K b h : ℕ) (ℓ : ℝ) : ℝ := (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b)

end OneFit
