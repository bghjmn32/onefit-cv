import CVNet.AnyLearner.ApproximateReading
/-! # Two more fits read the missing term: definitions

A random subset is described by its selection probabilities; its expectation `Ex` is a finite sum. The held-out
losses of one fold after removing a set of points of another fold form a set function. `Tame` collects the bounds
on such a set function. `reading` is the number computed from the two extra fits. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

universe u

/-- The two tuning constants of the algorithm. The smoothing scale is proportional to `lam > 0`; the largest selection
probability of the second sampling step is `theta`, with `0 < theta < 1`. The defaults are `1/10` and `9/10`. -/
class Tuning where
  lam : ℝ
  theta : ℝ
  lam_pos : 0 < lam
  theta_pos : 0 < theta
  theta_lt_one : theta < 1

export Tuning (lam theta lam_pos theta_pos theta_lt_one)

/-! ### Random subsets -/

section Cube
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability that the random subset is `G` when every `j` is selected independently with probability `p j`. -/
noncomputable def wt (p : ι → ℝ) (G : Finset ι) : ℝ := ∏ j, if j ∈ G then p j else 1 - p j

/-- Expectation of `F G` over the random subset `G`. -/
noncomputable def Ex (p : ι → ℝ) (F : Finset ι → ℝ) : ℝ := ∑ G : Finset ι, wt p G * F G

/-- Centred indicator `1{j ∈ G} - t`. -/
def dev (t : ℝ) (G : Finset ι) (j : ι) : ℝ := (if j ∈ G then 1 else 0) - t

end Cube

/-! ### Set functions and their deletion differences -/

section SetFun
variable {ι κ : Type*} [DecidableEq ι]

/-- Change of the value at `i` when `j` is removed, after `B` has been removed. It is zero for `j ∈ B`. -/
def d1 (Φ : Finset ι → κ → ℝ) (B : Finset ι) (j : ι) (i : κ) : ℝ := Φ B i - Φ (insert j B) i

/-- Second-order difference: change of `d1 Φ B j i` when `r` is removed as well. -/
def d2 (Φ : Finset ι → κ → ℝ) (B : Finset ι) (j r : ι) (i : κ) : ℝ := d1 Φ B j i - d1 Φ (insert r B) j i

end SetFun

/-- Bounds on a set function, uniform over the removed sets with at most `m` points: values at most `A₀`; one more
deletion moves a value by at most `ℓ / √b`; the first-order table has operator norm at most `ℓ`; so has the
second-order table unfolded to a matrix with rows `(i, j)` and columns `r ≠ j`. -/
structure Tame {b : ℕ} (Φ : Finset (Fin b) → Fin b → ℝ) (A₀ ℓ : ℝ) (m : ℕ) : Prop where
  bdd : ∀ B i, |Φ B i| ≤ A₀
  entry : ∀ B : Finset (Fin b), B.card ≤ m → ∀ j i, |d1 Φ B j i| ≤ ℓ / √(b : ℝ)
  first : ∀ B : Finset (Fin b), B.card ≤ m → ∀ c : Fin b → ℝ,
    ∑ i, (∑ j, c j * d1 Φ B j i) ^ 2 ≤ ℓ ^ 2 * ∑ j, c j ^ 2
  second : ∀ B : Finset (Fin b), B.card ≤ m → ∀ c : Fin b → ℝ,
    ∑ i, ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 Φ B j r i) ^ 2 ≤ ℓ ^ 2 * ∑ j, c j ^ 2

/-- The range of sizes: `b` points per fold, about `h` of them removed, `ℓ` the size of the tables, and a constant `A₁`
with `h² ≤ A₁ theta² b`. -/
structure Scale [Tuning] (A₁ : ℕ) (b h : ℕ) (ℓ : ℝ) : Prop where
  pos : 0 < b
  one_le : 1 ≤ ℓ
  log_le : Real.log (Real.exp 1 * b) ≤ ℓ ^ 2
  big : 30 * Real.log (Real.exp 1 * b) ≤ h
  range : 1 ≤ A₁
  small_theta : (h : ℝ) ^ 2 ≤ A₁ * (theta ^ 2 * b)
  few_theta : 30 * (h : ℝ) ≤ theta * b

/-! ### The algorithm -/

section Algo
variable {b : ℕ}

/-- Changes of the held-out losses of the first fold after the points `G` of the second fold have been removed,
minus their average. -/
noncomputable def resp (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) (r : Fin b) : ℝ :=
  (φ ∅ r - φ G r) - (∑ s, (φ ∅ s - φ G s)) / b

/-- Smoothed absolute value `√(u² + τ²)`. -/
noncomputable def psi (τ u : ℝ) : ℝ := √(u ^ 2 + τ ^ 2)

/-- Selection weights `(√(u² + τ²) + ω u) / 2` of the second sampling step. -/
noncomputable def wgt (τ ω : ℝ) (u : Fin b → ℝ) (r : Fin b) : ℝ := (psi τ (u r) + ω * u r) / 2

/-- Scale factor `min (h / Σ w) (theta / max w)` turning weights into probabilities. -/
noncomputable def cap [Tuning] (h : ℕ) (w : Fin b → ℝ) : ℝ := min ((h : ℝ) / ∑ r, w r) (theta / ⨆ r, w r)

/-- Selection probabilities of the second sampling step. -/
noncomputable def prob [Tuning] (h : ℕ) (w : Fin b → ℝ) (r : Fin b) : ℝ := cap h w * w r

/-- The reading: the sign times the scaled difference between the average change of the losses of the second fold over
`G` and over the other points of that fold, after the points `H` of the first fold have been removed. -/
noncomputable def reading [Tuning] (K h : ℕ) (φ χ : Finset (Fin b) → Fin b → ℝ) (τ ω : ℝ) (G H : Finset (Fin b)) : ℝ :=
  if G = ∅ ∨ G = univ then 0 else
    ω * (2 * ((K : ℝ) - 1) / cap h (wgt τ ω (resp φ G))) * ((b : ℝ) / ((b : ℝ) - 1))
      * ((∑ j ∈ G, (χ ∅ j - χ H j)) / (G.card : ℝ) - (∑ j ∈ Gᶜ, (χ ∅ j - χ H j)) / (Gᶜ.card : ℝ))

/-- The target of one pair of folds: `(K-1)/b` times the sum of the products of the two first-order tables, one of them
centred over the points of its fold. -/
noncomputable def pairForm (K : ℕ) (φ χ : Finset (Fin b) → Fin b → ℝ) : ℝ :=
  ((K : ℝ) - 1) / b * ∑ r, ∑ j, d1 χ ∅ r j * (d1 φ ∅ j r - (∑ s, d1 φ ∅ j s) / b)

/-- Expectation over everything the algorithm draws: the group `G`, the fair sign, the group `H`. -/
noncomputable def ExAlg [Tuning] (h : ℕ) (φ : Finset (Fin b) → Fin b → ℝ) (τ : ℝ)
    (F : ℝ → Finset (Fin b) → Finset (Fin b) → ℝ) : ℝ :=
  Ex (fun _ : Fin b => (h : ℝ) / b) fun G =>
    (Ex (prob h (wgt τ 1 (resp φ G))) (F 1 G) + Ex (prob h (wgt τ (-1) (resp φ G))) (F (-1) G)) / 2

/-- Linear part of the centred response, at the point `r`. -/
noncomputable def lin (h : ℕ) (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) (r : Fin b) : ℝ :=
  ∑ j, (d1 φ ∅ j r - (∑ s, d1 φ ∅ j s) / b) * dev ((h : ℝ) / b) G j

/-- Error of the first-order prediction of the average response to the second fit, given the first group `G`. -/
noncomputable def meanErr [Tuning] (h : ℕ) (φ χ : Finset (Fin b) → Fin b → ℝ) (τ ω : ℝ) (G : Finset (Fin b)) : ℝ :=
  Ex (prob h (wgt τ ω (resp φ G))) (fun H => ∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j)) / cap h (wgt τ ω (resp φ G))
    - ∑ r, wgt τ ω (resp φ G) r * ∑ j, dev ((h : ℝ) / b) G j * d1 χ ∅ r j

end Algo

/-! ### The random numbers of the algorithm and the learner -/

/-- Uniform law on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- All random numbers of the algorithm: uniform numbers for the points of the second fold, one sign, uniform numbers
for the points of the first fold. -/
abbrev Dice (b : ℕ) := (Fin b → ℝ) × Bool × (Fin b → ℝ)

/-- They are independent. -/
noncomputable def diceLaw (b : ℕ) : Measure (Dice b) :=
  (Measure.pi fun _ : Fin b => unif).prod (coin.prod (Measure.pi fun _ : Fin b => unif))

instance (b : ℕ) : IsProbabilityMeasure (diceLaw b) := by unfold diceLaw; infer_instance

/-- The sign of the coin. -/
def sgn (e : Bool) : ℝ := if e then 1 else -1

/-- The points whose uniform number is at most their probability. -/
noncomputable def pick {b : ℕ} (p u : Fin b → ℝ) : Finset (Fin b) := univ.filter fun j => u j ≤ p j

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

/-- Held-out losses of fold `k` after the points `B` of fold `q` have been removed. -/
def cross (x : CVNet.Pt K b → Z) (k q : Fin K) (B : Finset (Fin b)) (r : Fin b) : ℝ :=
  A.loss x (k, r) (B.map ⟨fun j => (q, j), fun _ _ h => (Prod.mk.inj h).2⟩)

/-- The smoothing scale `lam √(h D̂ / b)`. -/
noncomputable def tau [Tuning] (h : ℕ) (x : CVNet.Pt K b → Z) : ℝ := lam * √((h : ℝ) / b * A.Dhat x)

/-- The estimate `Ĉ` of the missing term from two extra fits, for the pair of folds `(k, q)`. -/
noncomputable def Chat [Tuning] (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (s : Dice b) : ℝ :=
  let G := pick (fun _ => (h : ℝ) / b) s.1
  let H := pick (prob h (wgt (tau A h x) (sgn s.2.1) (resp (cross A x k q) G))) s.2.2
  reading K h (cross A x k q) (cross A x q k) (tau A h x) (sgn s.2.1) G H

/-- The deletion tables are bounded after up to `m` points have been removed. -/
structure DeletionTablesUpTo (P : Measure Z) (A₀ c₀ Cω ℓ : ℝ) (m : ℕ) where
  good : Set (CVNet.Pt K b → Z)
  measurable_good : MeasurableSet good
  bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀
  prob : (CVNet.sampleLaw K b P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8
  entry : ∀ x ∈ good, ∀ (p j : CVNet.Pt K b) (B : Finset (CVNet.Pt K b)), p.1 ≠ j.1 → B.card ≤ m →
    |A.loss x p B - A.loss x p (insert j B)| ≤ ℓ / √((K : ℝ) * b)
  first : ∀ x ∈ good, ∀ (k : Fin K) (B : Finset (CVNet.Pt K b)), B.card ≤ m → ∀ c : CVNet.Pt K b → ℝ,
    ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k),
        c r * (A.loss x (k, i) B - A.loss x (k, i) (insert r B))) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), c r ^ 2
  second : ∀ x ∈ good, ∀ (k : Fin K) (B : Finset (CVNet.Pt K b)), B.card ≤ m → ∀ c : CVNet.Pt K b → ℝ,
    ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : CVNet.Pt K b => q.1 ≠ k),
        (∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k ∧ r ≠ q), c r *
          (A.loss x (k, i) B - A.loss x (k, i) (insert q B) - A.loss x (k, i) (insert r B)
            + A.loss x (k, i) (insert r (insert q B)))) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), c r ^ 2
  one_le : 1 ≤ ℓ
  log_le : Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2
  nondeg : c₀ ≤ A.s2 P

/-- Every pair of folds contributes the same amount to the variance: the covariance of the centred loss sums of two
different folds does not depend on the pair. -/
def EqualPairs (P : Measure Z) : Prop :=
  ∀ k q k' q' : Fin K, k ≠ q → k' ≠ q' →
    ∫ x, (∑ i, A.J P x (k, i) ∅) * (∑ j, A.J P x (q, j) ∅) ∂CVNet.sampleLaw K b P
      = ∫ x, (∑ i, A.J P x (k', i) ∅) * (∑ j, A.J P x (q', j) ∅) ∂CVNet.sampleLaw K b P

end Learner

end EchoFit
