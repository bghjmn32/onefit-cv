import Reciprocity.HeadlineEnvelope
import Reciprocity.LimitEnvelope
/-! # Headline: the bound on the omitted covariance for large folds

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

universe u v

/-- **The envelope for large folds.** Fix `K ≥ 3` folds and put `q = (K - 2) / (K - 1)`, `L = (K - 1) b`, `m = (K - 2) b` and
`a r = r (m)_{r-1} / (L-1)_{r-1}`. If `A` is below every function that is concave on `[0,1]` and lies above the points
`((m.choose r) / (L.choose r), a r)`, as the least concave majorant is, then for large `b` and uniformly in `u` on `[0,1]`,
`A u ≤ u log u / (q log q) + ε`. In the library: `points_le_limit`, `limitCurve_concave`. -/
theorem envelope_large_folds (K : ℕ) (hK : 3 ≤ K) (q : ℝ) (hq : q = ((K : ℝ) - 2) / ((K : ℝ) - 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ L m : ℕ, L = (K - 1) * b → m = (K - 2) * b → ∀ a : ℕ → ℝ,
      (∀ r, a r = r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)) → ∀ A : ℝ → ℝ,
      (∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ r ≤ L, a r ≤ A' ((m.choose r : ℝ) / L.choose r)) →
        ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ u * Real.log u / (q * Real.log q) + ε := by
  obtain ⟨b₀, hb₀⟩ := points_le_limit hK hε
  refine ⟨b₀, fun b hb L m hL hm a ha A hA u hu => ?_⟩
  rw [limitCurve_eq hK hq]
  refine hA (fun x => limitCurve K x + ε) (limitCurve_add_concave hK ε) (fun r hr => ?_) u hu
  have := hb₀ b hb r (hL ▸ hr)
  unfold aPt gPt at this
  rw [← hL, ← hm, ← ha] at this
  exact this

/-- **The omitted covariance for large folds.** Fix `K ≥ 3` folds and put `q = (K - 2) / (K - 1)`. For every `ε > 0` there is a fold size
`b₀` that works for all data laws and all learners at once: as soon as `b ≥ b₀`, the omitted part `C` of the variance of `K`-fold
cross-validation satisfies `|C| ≤ (x log x / (q log q) + ε) D`, where `D` is the within part and `x = R / D` is the correlation, at one new
row, of the centred losses of two models that share `m = (K - 2) b` of their `L = (K - 1) b` training rows, which is what two fold
models share. The learner is symmetric in its rows and square integrable; no stability is assumed.
In the library: `omitted_covariance_le_envelope`, `points_le_limit`. -/
theorem omitted_covariance_large_folds (K : ℕ) (hK : 3 ≤ K) (q : ℝ) (hq : q = ((K : ℝ) - 2) / ((K : ℝ) - 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Z : Type u) (𝒰 : Type v) [MeasurableSpace Z] [MeasurableSpace 𝒰]
      (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (L m : ℕ), L = (K - 1) * b → m = (K - 2) * b → ∀ loss : 𝒰 → Multiset Z → Z → ℝ,
      (Measurable fun w : 𝒰 × (Fin L → Z) × Z => loss w.1 (univ.val.map w.2.1) w.2.2) →
      MemLp (fun w : 𝒰 × (Fin L → Z) × Z => loss w.1 (univ.val.map w.2.1) w.2.2) 2
        (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)) →
      ∀ g : 𝒰 → Multiset Z → Z → ℝ, (∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P) →
      ∀ J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ,
      (∀ ω p, J ω p = g ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)) →
      ∀ D C R : ℝ, D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b) →
      C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b) →
      R = cov[fun ω : 𝒰 × Z × (Fin m → Z) × (Fin (L - m) → Z) × (Fin (L - m) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))] →
      |C| ≤ (R / D * Real.log (R / D) / (q * Real.log q) + ε) * D := by
  obtain ⟨b₀, hb₀⟩ := points_le_limit hK hε
  refine ⟨max b₀ 1, fun b hb Z 𝒰 _ _ P _ ν _ L m hL hm loss hmeas hsq g hg J hJ D C R hD hC hR => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hmL : m ≤ L := by rw [hL, hm]; exact Nat.mul_le_mul_right b (by omega)
  have key := (omitted_covariance_le_envelope P ν K b L m (by omega) hb1 hL hm loss hmeas hsq g hg J hJ D C hD hC
    (fun c => cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (fun _ => rfl) (fun r => r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)) fun _ => rfl).2 m hmL
    (fun x => limitCurve K x + ε) (limitCurve_add_concave hK ε) fun r hr => by
      have := hb₀ b (le_trans (le_max_left _ _) hb) r (hL ▸ hr)
      unfold aPt gPt at this
      rw [← hL, ← hm] at this
      exact this
  rw [limitCurve_eq hK hq, hR]
  exact key.1.trans key.2

end Reciprocity
