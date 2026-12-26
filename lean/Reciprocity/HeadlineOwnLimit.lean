import Reciprocity.HeadlineOwnEnvelope
import Reciprocity.LimitEnvelope
/-! # Headline: the bound for large folds when every fit draws its own randomness

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

universe u v w

/-- **The omitted covariance for large folds, for every randomised learner.** The setting is that of
`omitted_covariance_le_envelope_own_seeds`: the model may depend on the order of its training rows, every fit draws its own `w`, and only
the loss averaged over `w` is assumed not to depend on the order. Fix `K ≥ 3` folds and put `q = (K - 2) / (K - 1)`. For every `ε > 0`
there is a fold size `b₀` that works for all data laws and all learners at once: as soon as `b ≥ b₀`, the omitted part `C` of the variance
of `K`-fold cross-validation satisfies `|C| ≤ (x log x / (q log q) + ε) D`, where `D` is the within part and `x = R / D` is the
correlation, at one new row, of the centred losses of two models that share `u` and `m = (K - 2) b` of their `L = (K - 1) b` training
rows and draw their own `w`. In the library: `omitted_covariance_le_envelope_own_seeds`, `points_le_limit`. -/
theorem omitted_covariance_large_folds_own_seeds (K : ℕ) (hK : 3 ≤ K) (q : ℝ) (hq : q = ((K : ℝ) - 2) / ((K : ℝ) - 1)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Z : Type u) (𝒰 : Type v) (𝒲 : Type w) [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
      (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
      (L m : ℕ), L = (K - 1) * b → m = (K - 2) * b → ∀ loss : 𝒰 × 𝒲 → List Z → Z → ℝ,
      (∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ) →
      (Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) →
      MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
        ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)) →
      ∀ g : 𝒰 × 𝒲 → List Z → Z → ℝ, (∀ s l z, g s l z = loss s l z - ∫ ζ, loss s l ζ ∂P) →
      ∀ ord : Finset (Fin K × Fin b) → List (Fin K × Fin b), (∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val) →
      ∀ μ : Measure ((Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲)), μ = (Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ => κ)) →
      ∀ J : (Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲) → Fin K × Fin b → ℝ,
      (∀ x u w p, J (x, u, w) p = g (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p)) →
      ∀ D C R : ℝ, D = (∑ p, ∫ ω, J ω p ^ 2 ∂μ) / (K * b) →
      C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂μ) / (K * b) →
      R = cov[fun ω : 𝒰 × Z × (Fin m → Z) × ((Fin (L - m) → Z) × 𝒲) × ((Fin (L - m) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))] →
      |C| ≤ (R / D * Real.log (R / D) / (q * Real.log q) + ε) * D := by
  obtain ⟨b₀, hb₀⟩ := points_le_limit hK hε
  refine ⟨max b₀ 1, fun b hb Z 𝒰 𝒲 _ _ _ P _ ν _ κ _ L m hL hm loss hsym hmeas hsq g hg ord hord μ hμ J hJ D C R hD hC hR => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hmL : m < L := by rw [hL, hm]; exact Nat.mul_lt_mul_of_pos_right (by omega) hb1
  have key := omitted_covariance_le_envelope_own_seeds P ν κ K b L m (by omega) hb1 hL hm loss hsym hmeas hsq g hg ord hord μ hμ J hJ D C
    hD hC (fun c => cov[fun ω : 𝒰 × Z × (Fin c → Z) × ((Fin (L - c) → Z) × 𝒲) × ((Fin (L - c) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))])
    (fun _ => rfl) (fun r => r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)) (fun _ => rfl) m hmL
    (fun x => limitCurve K x + ε) (limitCurve_add_concave hK ε) fun r hr => by
      have := hb₀ b (le_trans (le_max_left _ _) hb) r (hL ▸ hr)
      unfold aPt gPt at this
      rw [← hL, ← hm] at this
      exact this
  rw [limitCurve_eq hK hq, hR]
  exact key.1.trans key.2

end Reciprocity
