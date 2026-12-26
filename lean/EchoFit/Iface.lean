import EchoFit.Defs
/-! # The statements that are proved separately

Each statement is a proposition with its constant quantified first. All bounds hold for every size in `Scale A₁ b h ℓ`; the
rare events are absorbed in the constants. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}
/-! ### Set functions of a random subset -/

/-- The average of a tame set function is its first-order expansion up to `ℓ Σ p²`. -/
def BlockMean (A₁ : ℕ) (A₀ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ A₀ ℓ (2 * h) →
  ∀ p : Fin b → ℝ, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ theta) → ∑ j, p j ≤ h →
    ∑ i, (Ex p (fun G => Φ G i) - Φ ∅ i + ∑ j, p j * d1 Φ ∅ j i) ^ 2 ≤ C * ℓ ^ 2 * (∑ j, p j ^ 2) ^ 2

/-- Removing a set of `|G|` points moves the losses by at most `2 ℓ √|G|` in Euclidean norm. -/
def BlockMove : Prop := ∀ (b m : ℕ) (A₀ ℓ : ℝ), 0 ≤ ℓ → ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ A₀ ℓ m →
  ∀ G : Finset (Fin b), G.card ≤ m → ∑ i, (Φ ∅ i - Φ G i) ^ 2 ≤ 4 * ℓ ^ 2 * G.card

/-- The response to a random group is linear up to `ℓ h / √b` in mean square. -/
def BlockLinear (A₁ : ℕ) (A₀ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ A₀ ℓ (2 * h) →
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => ∑ i, (Φ ∅ i - Φ G i - ∑ j ∈ G, d1 Φ ∅ j i) ^ 2)
      ≤ C * ℓ ^ 2 * (h : ℝ) ^ 2 / b

/-- Tails of the group size and of the linear statistic. -/
def BlockTail (A₁ : ℕ) : Prop := ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  (∀ p : Fin b → ℝ, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ 1) → ∑ j, p j ≤ h →
    Ex p (fun G => if 2 * h < G.card then 1 else 0) ≤ 1 / (b : ℝ) ^ 9) ∧
  Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => if 4 * G.card < h then 1 else 0) ≤ 1 / (b : ℝ) ^ 9 ∧
  ∀ ξ : Fin b → ℝ, (∀ j, |ξ j| ≤ 2 * ℓ / √(b : ℝ)) →
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G =>
      if 16 * ℓ ^ 2 * √((h : ℝ) / b) < |∑ j, ξ j * dev ((h : ℝ) / b) G j| then 1 else 0) ≤ 1 / (b : ℝ) ^ 9

/-! ### The first of the two fits -/

/-- Two matrices with bounded entries and operator norms, and a vector that is linear in the centred indicators up to a
small error `ζ`: the product form reads the trace form, and the term carrying the smoothed absolute value is
negligible. `X r j` is the centred first-order table, `Y j r` the first-order table in the other direction. -/
def BlockFirst (A₁ : ℕ) (lo hi Z : ℝ) : Prop := 0 < lo → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ X Y : Fin b → Fin b → ℝ, (∀ r j, |X r j| ≤ 2 * ℓ / √(b : ℝ)) → (∀ j r, |Y j r| ≤ ℓ / √(b : ℝ)) →
  (∀ c : Fin b → ℝ, ∑ r, (∑ j, c j * X r j) ^ 2 ≤ ℓ ^ 2 * ∑ j, c j ^ 2) →
  (∀ c : Fin b → ℝ, ∑ j, (∑ r, c r * Y j r) ^ 2 ≤ ℓ ^ 2 * ∑ r, c r ^ 2) →
  ∀ τ : ℝ, lo * √((h : ℝ) / b) ≤ τ → τ ≤ hi * √((h : ℝ) / b) →
  ∀ ζ : Finset (Fin b) → Fin b → ℝ,
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => ∑ r, ζ G r ^ 2) ≤ Z * ℓ ^ 2 * (h : ℝ) ^ 2 / b →
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G =>
        |(∑ r, (∑ j, X r j * dev ((h : ℝ) / b) G j + ζ G r) * ∑ j, dev ((h : ℝ) / b) G j * Y j r)
            / ((h : ℝ) * (1 - (h : ℝ) / b)) - (∑ r, ∑ j, Y j r * X r j) / b|) ≤ C * ℓ ^ 5 / √(h : ℝ) ∧
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G =>
        |(∑ r, psi τ (∑ j, X r j * dev ((h : ℝ) / b) G j + ζ G r) * ∑ j, dev ((h : ℝ) / b) G j * Y j r)
            / ((h : ℝ) * (1 - (h : ℝ) / b))|) ≤ C * ℓ ^ 5 / √(h : ℝ)

/-! ### The second of the two fits, for a fixed first group -/

/-- `a` is the vector of centred indicators of the first group, `u = S + ζ` the centred response. The average of the
second fit is its first-order prediction up to `ℓ⁴ h² / √b`, and its variance is `ℓ⁸ (h + h |ζ|)`. -/
def BlockSecond (A₁ : ℕ) (A₀ lo hi : ℝ) : Prop := 0 < lo → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ χ : Finset (Fin b) → Fin b → ℝ, Tame χ A₀ ℓ (2 * h) →
  ∀ a : Fin b → ℝ, ∑ j, a j ^ 2 ≤ 3 * h → ∑ j, |a j| ≤ 3 * h →
  ∀ u S ζ : Fin b → ℝ, (∀ r, u r = S r + ζ r) → ∑ r, u r = 0 → ∑ r, u r ^ 2 ≤ 8 * ℓ ^ 2 * h →
    (∀ r, |S r| ≤ 16 * ℓ ^ 2 * √((h : ℝ) / b)) →
  ∀ τ : ℝ, lo * √((h : ℝ) / b) ≤ τ → τ ≤ hi * √((h : ℝ) / b) → ∀ ω : ℝ, (ω = 1 ∨ ω = -1) →
    (Ex (prob h (wgt τ ω u)) (fun H => ∑ j, a j * (χ ∅ j - χ H j)) / cap h (wgt τ ω u)
        - ∑ r, wgt τ ω u r * ∑ j, a j * d1 χ ∅ r j) ^ 2 ≤ C * ℓ ^ 8 * (h : ℝ) ^ 4 / b ∧
    Ex (prob h (wgt τ ω u)) (fun H => ((∑ j, a j * (χ ∅ j - χ H j)) / cap h (wgt τ ω u)
        - Ex (prob h (wgt τ ω u)) (fun H' => ∑ j, a j * (χ ∅ j - χ H' j)) / cap h (wgt τ ω u)) ^ 2)
      ≤ C * ℓ ^ 8 * (h + h * √(∑ r, ζ r ^ 2))

/-! ### The error of the first-order prediction averages out over the first group -/

/-- The first-order prediction of the second fit has error `ℓ⁵ h √(h/b)` in mean over the first group. -/
def BlockSharp (A₁ : ℕ) (A₀ lo hi : ℝ) : Prop := 0 < lo → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ φ χ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) → Tame χ A₀ ℓ (2 * h) →
  ∀ τ : ℝ, lo * √((h : ℝ) / b) ≤ τ → τ ≤ hi * √((h : ℝ) / b) → ∀ ω : ℝ, (ω = 1 ∨ ω = -1) →
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => if G.card ≤ 2 * h then |meanErr h φ χ τ ω G| else 0)
      ≤ C * ℓ ^ 5 * (h * √((h : ℝ) / b))

end EchoFit
