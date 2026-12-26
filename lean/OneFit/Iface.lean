import OneFit.Defs
/-! # The statements that are proved separately

Each statement is a proposition with its constant quantified first. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb DeletionTablesUpTo EqualPairs MeanClose Reads pairForm pairTarget)

namespace OneFit

/-! ### The deleted points are a fair control group -/

/-- For every bounded learner the error of the control group is of the order `h^{-1/2}`. Nothing else is assumed. -/
def BlockControl.{u} (s : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (K b h : ℕ) (A : CVNet.CVArray Z K b) (M : ℝ),
    0 < M → (∀ x k B ζ, |A.φ x k B ζ| ≤ M) → 0 < h → h ≤ b → ∀ k q : Fin K, k ≠ q →
      CVNet.BM (fun x => Ex (incls A s M h k x) (fun D => control A P s M h k q x D ^ 2)) ∧
      ∫ x, Ex (incls A s M h k x) (fun D => control A P s M h k q x D ^ 2) ∂CVNet.sampleLaw K b P ≤ C * M ^ 2 / h

/-! ### The tables of the centred losses -/

/-- On an event of probability at least `1 - C n⁻⁴` the centred losses form a tame set function as well. -/
def BlockTables.{u} (K : ℕ) (A₀ Cω : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (c₀ ℓ : ℝ),
    2 ≤ b → 1 ≤ h → ∀ T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h), ∀ k q : Fin K, k ≠ q →
      ∃ Ω₁ : Set (CVNet.Pt K b → Z), MeasurableSet Ω₁ ∧ Ω₁ ⊆ T.good ∧
        (CVNet.sampleLaw K b P).real Ω₁ᶜ ≤ C / ((K : ℝ) * b) ^ 4 ∧
        ∀ x ∈ Ω₁, Tame (crossJ A P x q k) (2 * A₀) (3 * ℓ) (2 * h)

/-! ### Averages of a tame set function over a random group -/

/-- The average over the random group is a smooth function of the selection probabilities. -/
def BlockCurve (A₀ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ →
  ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ A₀ ℓ (2 * h) →
  ∀ p : Fin b → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ (h : ℝ) / b) →
    (∀ c : Fin b → ℝ, ∑ i, (∑ r, c r * meanTab Φ p r i) ^ 2 ≤ C * ℓ ^ 2 * ∑ r, c r ^ 2) ∧
    ∀ p' : Fin b → ℝ, (∀ i, 0 ≤ p' i) → (∀ i, p' i ≤ (h : ℝ) / b) →
      (∀ i, |Ex p (fun D => Φ D i) - Ex p' (fun D => Φ D i) + ∑ r, (p r - p' r) * meanTab Φ p r i|
        ≤ C * ℓ * ∑ r, (p r - p' r) ^ 2) ∧
      ∑ i, ∑ r, (meanTab Φ p r i - meanTab Φ p' r i) ^ 2 ≤ C * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2

/-- The average over the fold varies little with the random group. -/
def BlockNoise (A₀ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ →
  ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ A₀ ℓ (2 * h) →
  ∀ p : Fin b → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ (h : ℝ) / b) →
    Ex p (fun D => ((∑ j, Φ D j) / b - Ex p (fun D' => (∑ j, Φ D' j) / b)) ^ 2) ≤ C * ℓ ^ 2 * h / (b : ℝ) ^ 2

/-- **The signal.** The selection probabilities are linear in the losses `φ ∅`. Replacing these losses by the losses `φ {j}` of
models that have not seen the point `j`, separately for each `j`, changes the averages by the product of the two tables. -/
def BlockSignal (A₁ A₂ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ →
  ∀ φ Ψ : Finset (Fin b) → Fin b → ℝ, Tame φ A₁ ℓ (2 * h) → Tame Ψ A₂ ℓ (2 * h) →
  ∀ a g : ℝ, 0 < g → (∀ i, 0 ≤ a + g * φ ∅ i ∧ a + g * φ ∅ i ≤ (h : ℝ) / b) →
    (∀ j i, 0 ≤ a + g * φ {j} i ∧ a + g * φ {j} i ≤ (h : ℝ) / b) →
    |(∑ j, (Ex (fun i => a + g * φ ∅ i) (fun D => Ψ D j) - Ex (fun i => a + g * φ {j} i) (fun D => Ψ D j))) / g
        + ∑ j, ∑ i, d1 φ ∅ j i * d1 Ψ ∅ i j| ≤ C * (ℓ ^ 2 * h + b * g * ℓ ^ 3)

/-! ### The centred part -/

/-- The averages with probabilities that do not depend on the held-out point itself are centred and almost orthogonal. `S` is an
event on which both tables are bounded. -/
def BlockCentred.{u} (K : ℕ) (s A₀ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (ℓ : ℝ),
    Wide b h ℓ → (∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) → ∀ k q : Fin K, k ≠ q →
    ∀ S : Set (CVNet.Pt K b → Z), MeasurableSet S →
      (∀ x ∈ S, Tame (cross A x k q) A₀ ℓ (2 * h) ∧ Tame (crossJ A P x q k) (2 * A₀) ℓ (2 * h)) →
      CVNet.BM (fun x => (∑ j, Ex (inclsOff A s A₀ h k q x j) (fun D => crossJ A P x q k D j)) / b) ∧
      ∫ x, ((∑ j, Ex (inclsOff A s A₀ h k q x j) (fun D => crossJ A P x q k D j)) / b) ^ 2 ∂CVNet.sampleLaw K b P
        ≤ C * (1 / b + slope s A₀ b h ^ 2 * ℓ ^ 4 / b + slope s A₀ b h ^ 4 * ℓ ^ 6 + (CVNet.sampleLaw K b P).real Sᶜ)

/-! ### The mean error of one reading -/

/-- **One pair of folds, one more fit.** The number `Ĉ₁` is within `C (n h^{-3/2} + ℓ³ h / n)` in mean of the contribution of the
pair. The number `c₀` occurs only in the field `nondeg` of the interface and does not enter the constant. -/
def PairMean.{u} (K : ℕ) (s A₀ Cω : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (c₀ ℓ : ℝ),
    2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ∀ k q : Fin K, k ≠ q →
      MeanClose (CVNet.sampleLaw K b P) (dice b) (fun y => Cone A s A₀ h k q y.1 y.2) (pairTarget A P k q)
        (C * rate K b h ℓ)

end OneFit
