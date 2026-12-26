import Reciprocity.Envelope
import Reciprocity.Folds
import Reciprocity.Bridge
/-! # Headline: one correlation bounds the omitted covariance

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl

/-- **One correlation bounds the omitted covariance.** The setting is that of `slope_times_reciprocity`: `D` is the within part and `C`
the omitted part of the variance of `K`-fold cross-validation, `L = (K - 1) b`, `m = (K - 2) b`, and `R c` is the covariance at one new
row of the centred losses of two models that share `c` of their `L` training rows, so `R c / D` is their correlation. There are shares
`p r ≥ 0` with sum one, the part of `D` carried jointly by exactly `r` training rows, such that the correlation is the average of
`(c.choose r) / (L.choose r)` and the slope `L (R (m+1) - R m) / D` is the average of `a r = r (m)_{r-1} / (L-1)_{r-1}`. Consequently, for
every `c ≤ L` and every function `A` that is concave on `[0,1]` and lies above the points `((c.choose r) / (L.choose r), a r)`,
`|C| ≤ L (R (m+1) - R m) ≤ A (R c / D) D`. In the library: `order_shares`, `envelope_le`. -/
theorem omitted_covariance_le_envelope {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K b L m : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
    (hJ : ∀ ω p, J ω p = g ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (D C : ℝ)
    (hD : D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (hC : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (a : ℕ → ℝ) (ha : ∀ r, a r = r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)) :
    (∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧ ∑ r ∈ range (L + 1), p r = 1 ∧
      (∀ c ≤ L, R c = D * ∑ r ∈ range (L + 1), p r * ((c.choose r : ℝ) / L.choose r)) ∧
      L * (R (m + 1) - R m) = D * ∑ r ∈ range (L + 1), p r * a r) ∧
    ∀ c ≤ L, ∀ A : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A → (∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r)) →
      |C| ≤ L * (R (m + 1) - R m) ∧ L * (R (m + 1) - R m) ≤ A (R c / D) * D := by
  subst hL hm
  have hs : SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  obtain rfl : g = gl loss P := by funext u S z; rw [hg]; unfold gl; rfl
  have eR : ∀ c, R c = ov loss P ν ((K - 1) * b) c := fun c => by rw [hR c]; exact cov_eq_ov loss P ν _ c
  have hmL : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have hc1 : (K - 2) * b + 1 ≤ (K - 1) * b := by omega
  have hn : ((K : ℝ) * b) ≠ 0 := by
    have : K * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at hJ
  have eJ' : ∀ p ω, J ω p = held loss P (outFold K b p.1) p ω := fun p ω => by rw [hJ]; rfl
  have eD : D = ov loss P ν ((K - 1) * b) ((K - 1) * b) := by
    rw [hD]; simp only [eJ']; rw [within_sum hs]; field_simp
  have eC : C = ((K - 1) * b : ℕ) * recip loss P ν ((K - 1) * b) ((K - 2) * b) := by
    rw [hC]; simp only [eJ']; rw [cross_sum hs]; field_simp
  have ea : ∀ r, a r = ordWt ((K - 1) * b) ((K - 2) * b) r := ha
  refine ⟨?_, fun c hc A hA hA1 => ?_⟩
  · obtain ⟨p, p0, p1, p2, p3⟩ := order_shares hs hc1
    exact ⟨p, p0, p1, fun c hc => by rw [eR, eD]; exact p2 c hc, by simp only [eR, eD, ea]; exact p3⟩
  · rw [eC, eR, eR, eR, eD, abs_mul, Nat.abs_cast]
    exact ⟨mul_le_mul_of_nonneg_left (abs_recip_le hs hc1) (Nat.cast_nonneg _),
      envelope_le hs hc hc1 hA fun r hr => (ea r).symm.trans_le (hA1 r hr)⟩

end Reciprocity
