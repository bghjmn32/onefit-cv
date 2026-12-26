import Reciprocity.Folds
import Reciprocity.Bridge
/-! # Headline: the omitted covariance is slope times reciprocity

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl

/-- **Slope times reciprocity.** A learner is trained on multisets of rows with a seed `u` that is shared by all folds; `loss u S z` is
the loss at the row `z` of the model trained on `S`, and at training size `L = (K - 1) b` it is square integrable. `g` is the loss minus
the risk of the same model, `J ω p` is the centred loss at the held-out row `p`, `Rhat` is the cross-validation average and `Rbar` the
mean risk of the `K` fold models. `D` is the mean second moment of `J`, and `C` collects the covariances of pairs in different folds:
the usual error bar estimates `D` and omits `C`. `R c` is the covariance, at one new row, of the centred losses of two models that are
trained with the same seed on `L` rows each and share exactly `c` of them. With `m = (K - 2) b` shared rows `s`, `h u s z w` is the mean
centred loss at `z` of a model trained on `s`, on `w` and on `b - 1` further random rows, and `h'` is `h` minus its mean over `w`: the
pull of the training row `w` on the loss at `z`. Then the variance of cross-validation is `D + C`; `D = R L`; `C` is `L` times the mean
product of the two mutual pulls; `L` times the mean squared pull is the slope `L (R (m+1) - R m)`; and `|C|` is at most this slope.
No stability is assumed. In the library: `cv_var`, `cross_sum`, `pull_facts`, `abs_recip_le`. -/
theorem slope_times_reciprocity {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K b L m : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
    (hJ : ∀ ω p, J ω p = g ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (Rhat Rbar : (Fin K × Fin b → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, loss ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (D C : ℝ)
    (hD : D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (hC : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (h h' : 𝒰 → (Fin m → Z) → Z → Z → ℝ)
    (hh : ∀ u s z w, h u s z w
      = ∫ r : Fin (b - 1) → Z, g u (univ.val.map s + {w} + univ.val.map r) z ∂Measure.pi fun _ => P)
    (hh' : ∀ u s z w, h' u s z w = h u s z w - ∫ w', h u s z w' ∂P) :
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν] = D + C ∧
    D = R L ∧
    C = L * ∫ q : (𝒰 × (Fin m → Z)) × (Z × Z), h' q.1.1 q.1.2 q.2.1 q.2.2 * h' q.1.1 q.1.2 q.2.2 q.2.1
          ∂(ν.prod (Measure.pi fun _ => P)).prod (P.prod P) ∧
    L * ∫ q : (𝒰 × (Fin m → Z)) × (Z × Z), h' q.1.1 q.1.2 q.2.1 q.2.2 ^ 2
          ∂(ν.prod (Measure.pi fun _ => P)).prod (P.prod P) = L * (R (m + 1) - R m) ∧
    |C| ≤ L * (R (m + 1) - R m) := by
  subst hL hm
  have hs : SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  obtain rfl : g = gl loss P := by funext u S z; rw [hg]; unfold gl; rfl
  have eR : ∀ c, R c = ov loss P ν ((K - 1) * b) c := fun c => by rw [hR c]; exact cov_eq_ov loss P ν _ c
  have hmL : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have hc1 : (K - 2) * b + 1 ≤ (K - 1) * b := by omega
  have hr : b - 1 = (K - 1) * b - ((K - 2) * b + 1) := by omega
  have eh : ∀ u s z w, h u s z w = pull₀ loss P ((K - 1) * b) ((K - 2) * b) u s z w := fun u s z w => by
    rw [hh]; exact pull₀_of_len hr u s z w
  have eh' : ∀ u s z w, h' u s z w = pull loss P ((K - 1) * b) ((K - 2) * b) u s z w := fun u s z w => by
    rw [hh']; simp only [eh]; unfold pull; rfl
  have hn : ((K : ℝ) * b) ≠ 0 := by
    have : K * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at hJ hRhat hRbar
  have eJ' : ∀ p ω, J ω p = held loss P (outFold K b p.1) p ω := fun p ω => by rw [hJ]; rfl
  have eD : D = ov loss P ν ((K - 1) * b) ((K - 1) * b) := by
    rw [hD]; simp only [eJ']; rw [within_sum hs]; field_simp
  have eC : C = ((K - 1) * b : ℕ) * recip loss P ν ((K - 1) * b) ((K - 2) * b) := by
    rw [hC]; simp only [eJ']; rw [cross_sum hs]; field_simp
  refine ⟨?_, by rw [eD, eR], ?_, ?_, ?_⟩
  · rw [eD, eC, ← cv_var hs (by omega) hb]
    simp only [hRhat, hRbar]
  · rw [eC]; simp only [eh']; unfold recip; rfl
  · simp only [eh', eR]
    rw [(pull_facts hs hc1).2.2]
  · rw [eC, eR, eR, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_recip_le hs hc1) (Nat.cast_nonneg _)

end Reciprocity
