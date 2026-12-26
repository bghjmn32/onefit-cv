import CVNet.StableTraining.ConvexTraining
import CVNet.StableTraining.TangentInterval
/-! # A convex head with a ridge penalty: intervals without retraining

For convex losses, weight decay `lam > 0` and step sizes that resolve the curvature, the amplification is at most
`max 1 (1 / lam)` for every number of steps, so the intervals read off the stored runs are covered by the general
theorems with no assumption on the training path. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

/-- **Coverage without retraining for a convex head trained by gradient descent with weight decay, any number of steps.**
The variance estimate `S.tangentVhat T` is computed from the data and the `K` stored runs. -/
theorem ridge_head_interval_without_retraining (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (lam : ℝ), 2 ≤ b →
        S.PlainGD A → S.ConvexDecay T A ϱ lam → finrank ℝ E ≤ m → SubGaussianReading S.read P Cx →
        (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |(sampleLaw K b P).real
              {x | |√((K : ℝ) * b) * ((S.toCV T).Rhat x - (S.toCV T).Rbar P x)| ≤ z * √(S.tangentVhat T x)} - (1 - α)|
            ≤ C * max 1 (1 / lam) ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C, hC, H⟩ := stable_training_interval_without_retraining.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C, hC, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T lam hb hS hcd hm hr hst hs2 z α hz
  exact H Z Θ E P b S T _ hb (hcd.stableTraining hS hK hm hr hst) hs2 z α hz

/-- **The same with sampled sources**: `h` sources per fold in each of `R` independent rounds; the price of sampling is
`1 / (R h)`. -/
theorem ridge_head_sampled_interval_without_retraining (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (lam : ℝ), 2 ≤ b →
        S.PlainGD A → S.ConvexDecay T A ϱ lam → finrank ℝ E ≤ m → SubGaussianReading S.read P Cx →
        (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √(S.sampledTangentVhat T h q.1 q.2)} - (1 - α)|
            ≤ C * (max 1 (1 / lam) ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + max 1 (1 / lam) ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)) := by
  obtain ⟨C, hC, H⟩ := stable_training_sampled_interval_without_retraining.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C, hC, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T lam hb hS hcd hm hr hst hs2 h R hh hhb hR z α hz
  exact H Z Θ E P b S T _ hb (hcd.stableTraining hS hK hm hr hst) hs2 h R hh hhb hR z α hz

end CVNet
