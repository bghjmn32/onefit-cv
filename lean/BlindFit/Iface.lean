import BlindFit.Defs
import EchoFit.Final
/-! # Refits that are fixed in advance: the statements that are proved separately, and the theorem -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit

/-- **What the models reveal.** Any `r` combinations of the columns of the table, given as whole vectors, have nearly the
same law whether the correlation is `ρ` or zero, when `2 ρ r ≤ 1`. -/
def BlockSeen : Prop := ∀ (N r : ℕ) (ρ : ℝ), 0 ≤ ρ → 2 * ρ * r ≤ 1 → ∀ V : Fin r → Fin N → ℝ,
  TVLe ((tabLaw N ρ).map fun G s a => ∑ c, V s c * G a c) ((tabLaw N 0).map fun G s a => ∑ c, V s c * G a c) (1 / 5)

/-- **The two parts of the variance.** For most tables they are close to `cBar` and `dBar`. -/
def BlockMean : Prop := ∀ K : ℕ, 2 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b N : ℕ) (ρ : ℝ), 1 ≤ b → 1 ≤ N → 0 ≤ ρ → ρ ≤ 1 / 2 →
  ∫ G, ((look K b G).Dn (unifPt N) - dBar K) ^ 2 ∂tabLaw N ρ ≤ C * ((K : ℝ) * b) ^ 6 / N ∧
  ∫ G, ((look K b G).Cn (unifPt N) - cBar K b ρ) ^ 2 ∂tabLaw N ρ ≤ C * ((K : ℝ) * b) ^ 6 / N

/-- **The deletion differences.** For most tables and most samples they are bounded with `ℓ = C √(log (e n))`. -/
def BlockTidy : Prop := ∀ K : ℕ, 2 ≤ K → ∃ (C : ℝ) (b₀ : ℕ), 1 ≤ C ∧ ∀ (b N : ℕ) (ρ : ℝ), b₀ ≤ b → (K * b) ^ 20 ≤ N →
  0 ≤ ρ → ρ ≤ 1 / 2 →
  ((tabLaw N ρ).prod (CVNet.sampleLaw K b (unifPt N))).real
      {q | ¬ Tidy q.1 (C * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) q.2} ≤ 1 / ((K : ℝ) * b) ^ 9

/-- **One look is worth more than any number of refits fixed in advance.** For every number `M` there is a class of learners,
all of which satisfy the conditions of `EchoFit.two_more_fits`, such that
* for every learner of the class, two further fits, the second chosen after the first, give the ratio of the two parts of the
  variance with an error of the order `n^(-1/4)` up to logarithms;
* for every rule that chooses `M` further training sets from the data and coins, and for every function of the data, the
  coins and all `K + M` trained models, there is a learner in the class for which the error is at least `1 / (5 (K + M))`
  with probability at least `39 / 100`. -/
def Headline : Prop := ∀ K : ℕ, 2 ≤ K → ∃ (C : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M : ℕ,
  ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
    (∀ G ∈ 𝓛, Nonempty (EchoFit.DeletionTablesUpTo (look K b G) (unifPt N) 1 (1 / 4) 1
        (C * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) ∧ EchoFit.EqualPairs (look K b G) (unifPt N)) ∧
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
      ((CVNet.sampleLaw K b (unifPt N)).prod (EchoFit.diceLaw b)).real
          {s | t < |EchoFit.Chat (look K b G) (Nat.sqrt b) k q s.1 s.2 / (look K b G).Dhat s.1
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
        ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
        {q | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan q)
          - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}

end BlindFit
