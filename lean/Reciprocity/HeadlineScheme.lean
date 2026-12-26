import Reciprocity.Resample
import Reciprocity.Bridge
/-! # Headline: the variance of any resampling scheme

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

attribute [local irreducible] gl

/-- **Any resampling scheme.** There are finitely many rows `ι` and finitely many models `τ`. Model `t` is trained on a preset set `W t` of
`L` rows and scored on a preset set `E t` of rows outside `W t`; all models use the same rule `loss u S z`, symmetric in the training
rows `S`, and the same seed `u`. `J t i` is the loss of model `t` at the row `i` minus the risk of model `t`, and `F` is a weighted sum of
these centred losses. `R c` is the covariance at one new row of the centred losses of two models that share `c` training rows. `h c z w`
is the mean centred loss at `z` of a model trained on `c` given rows, on `w` and on `L - (c + 1)` further random rows, `h' c` is `h c`
minus its mean over `w`, and `γ c` is the mean product of the two mutual pulls `h' c z w` and `h' c w z`. Then `F` has mean zero, and its
variance has three parts: `R L` times the sum of squared weights; for every pair of models the rows that both score, with `R` at the
number of shared training rows; and for every pair of models the pairs of rows that lie in each other's training sets, with `γ` at the
number of shared training rows. All other pairs contribute nothing. Moreover `|γ c| ≤ R (c+1) - R c`.
In the library: `pair_any`, `scheme_var`, `abs_recip_le`. -/
theorem any_resampling_scheme {Z 𝒰 ι τ : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι] [Fintype τ]
    [DecidableEq τ] (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (L : ℕ)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (W E : τ → Finset ι) (w : τ → ι → ℝ) (hW : ∀ t, (W t).card = L) (hE : ∀ t, Disjoint (E t) (W t))
    (F : (ι → Z) × 𝒰 → ℝ) (hF : ∀ ω, F ω = ∑ t, ∑ i ∈ E t, w t i * g ω.2 ((W t).val.map ω.1) (ω.1 i))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (h h' : (c : ℕ) → 𝒰 → (Fin c → Z) → Z → Z → ℝ)
    (hh : ∀ c u s z w, h c u s z w
      = ∫ r : Fin (L - (c + 1)) → Z, g u (univ.val.map s + {w} + univ.val.map r) z ∂Measure.pi fun _ => P)
    (hh' : ∀ c u s z w, h' c u s z w = h c u s z w - ∫ w', h c u s z w' ∂P)
    (γ : ℕ → ℝ)
    (hγ : ∀ c, γ c = ∫ q : (𝒰 × (Fin c → Z)) × (Z × Z), h' c q.1.1 q.1.2 q.2.1 q.2.2 * h' c q.1.1 q.1.2 q.2.2 q.2.1
          ∂(ν.prod (Measure.pi fun _ => P)).prod (P.prod P)) :
    ∫ ω, F ω ∂(Measure.pi fun _ => P).prod ν = 0 ∧
    Var[F; (Measure.pi fun _ => P).prod ν]
      = R L * ∑ t, ∑ i ∈ E t, w t i ^ 2
        + ∑ t, ∑ t' with t' ≠ t, ((∑ i ∈ E t ∩ E t', w t i * w t' i) * R (W t ∩ W t').card
          + (∑ i ∈ E t ∩ W t', ∑ j ∈ E t' ∩ W t, w t i * w t' j) * γ (W t ∩ W t').card) ∧
    ∀ c < L, |γ c| ≤ R (c + 1) - R c := by
  have hs : SqAt loss P ν L := ⟨hmeas, hsq⟩
  obtain rfl : g = gl loss P := by funext u S z; rw [hg]; unfold gl; rfl
  have eR : ∀ c, R c = ov loss P ν L c := fun c => by rw [hR c]; exact cov_eq_ov loss P ν _ c
  have eh : ∀ c u s z w, h c u s z w = pull₀ loss P L c u s z w := fun c u s z w => by rw [hh]; rfl
  have eh' : ∀ c u s z w, h' c u s z w = pull loss P L c u s z w := fun c u s z w => by
    rw [hh']; simp only [eh]; unfold pull; rfl
  have eγ : ∀ c, γ c = recip loss P ν L c := fun c => by rw [hγ]; simp only [eh']; unfold recip; rfl
  have eF : F = fun ω => ∑ t, ∑ i ∈ E t, w t i * held loss P (W t) i ω := by funext ω; rw [hF]; rfl
  have hE' : ∀ t, ∀ i ∈ E t, i ∉ W t := fun t i hi => Finset.disjoint_left.1 (hE t) hi
  refine ⟨by rw [eF]; exact scheme_mean hs hW hE', ?_, fun c hc => ?_⟩
  · rw [eF, scheme_var hs hW hE']; simp only [eR, eγ]
  · rw [eγ, eR, eR]; exact abs_recip_le hs hc

end Reciprocity
