import Ladder.AnyWorst
import PriceLean.Final
import PriceLean.MuShape
/-! # Leave-one-out: held-out losses alone never give an interval that shrinks

With one observation per fold (`b = 1`, `K = n`) the two halves of the first rung meet: every learner has `s² ≤ n D`, and there is a learning
rule, symmetric in its training sample, for which no confidence set that reads only the losses can do better than the factor `√n`.
Since the textbook width is `2 z √(D/n)`, the width such a set needs is `2 z √D`: it does not shrink with `n`. -/

open MeasureTheory ProbabilityTheory
namespace Ladder

/-- **Leave-one-out.** (1) Every learner: `s² ≤ n D`. (2) For every `n ≥ 2` there is a symmetric learning rule and, for every `D > 0`, two
populations with within-fold part `D`, the first with cross-fold part `0`, such that every measurable confidence set that reads only the
`n` held-out losses (and an external seed) and covers with probability `1 - α` on the second population has, on the first one,
mean width at least `(1 - η) · 2 z_{α/2} √D`, for every `n`. On the first population the textbook interval of width
`2 z_{α/2} √(D/n)` covers with probability at least `1 - α - η`. -/
theorem leave_one_out {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    (∀ (Z Ω : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace Ω) (A : KFold Z Ω n 1) (P : Measure Z) (ν : Measure Ω),
      IsProbabilityMeasure P → IsProbabilityMeasure ν → A.SqInt P ν → A.s2 P ν ≤ n * A.D P ν) ∧
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : PriceOfTable.Rule Z), Measurable (PriceOfTable.lossTable (K := n) (b := 1) ℓ) ∧
      ∀ D : ℝ, 0 < D → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        PriceOfTable.Regular n 1 ℓ P₀ ∧ PriceOfTable.Regular n 1 ℓ P₁ ∧
        PriceOfTable.Dn n 1 ℓ P₀ = D ∧ PriceOfTable.Dn n 1 ℓ P₁ = D ∧ PriceOfTable.Cn n 1 ℓ P₀ = 0 ∧
        1 - α - η ≤ (PriceOfTable.sampleLaw n 1 P₀).real
          {x | |PriceOfTable.Rhat (PriceOfTable.lossTable ℓ x) - PriceOfTable.Rbar ℓ P₀ x| ≤ PriceOfTable.zq (α / 2) * √(D / n)} ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ S : Set (((PriceOfTable.Pt n 1 → ℝ) × 𝒰) × ℝ), MeasurableSet S → 1 - α ≤ PriceOfTable.coverage n 1 ℓ P₁ ν S →
            ENNReal.ofReal ((1 - η) * (2 * PriceOfTable.zq (α / 2) * √D)) ≤ PriceOfTable.meanWidth n 1 ℓ P₀ ν S := by
  refine ⟨fun Z Ω _ _ A P ν _ _ hA => A.s2_le_card_mul hA hn le_rfl, ?_⟩
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := PriceOfTable.price_constant (K := n) (b := 1) hn le_rfl hα hα1 hη
  refine ⟨Z, mZ, ℓ, hℓ, fun D hD => ?_⟩
  obtain ⟨P₀, P₁, h0, h1, r0, r1, d0, d1, c0, -, hc, hw⟩ := H D hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ √n := by rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨P₀, P₁, h0, h1, r0, r1, d0, d1, c0, ?_, fun 𝒰 _ ν hν S hS hcov => ?_⟩
  · refine hc.trans (le_of_eq ?_)
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, PriceOfTable.plainWidth, Nat.cast_one, mul_one]
    constructor <;> intro h <;> linarith
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hw 𝒰 _ ν hν S hS hcov)
    have hz : 0 ≤ PriceOfTable.zq (α / 2) := (PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩).le
    rw [PriceOfTable.mu_one hn]
    simp only [PriceOfTable.plainWidth, Nat.cast_one, mul_one]
    have e1 : (1 : ℝ) + ((n : ℝ) - 1) = n := by ring
    rw [e1, Real.sqrt_div hD.le]
    have e2 : (√(n : ℝ) - η) * (2 * PriceOfTable.zq (α / 2) * (√D / √(n : ℝ)))
        = (1 - η / √(n : ℝ)) * (2 * PriceOfTable.zq (α / 2) * √D) := by
      field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : η / √(n : ℝ) ≤ η := div_le_self hη.le hn1
    linarith
end Ladder
