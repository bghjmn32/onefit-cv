import Reciprocity.HeadlineSlope
import Reciprocity.HeadlineOwnSlope
import Reciprocity.HeadlineCurve
import Reciprocity.HeadlineEnvelope
import Reciprocity.HeadlineRowEnvelope
import Reciprocity.HeadlineAttained
import Reciprocity.HeadlineLimit
import Reciprocity.HeadlineScheme
import DoubleDifference.HeadlineTwoModels
import DoubleDifference.HeadlineManyModels
import DoubleDifference.HeadlineAnyFolds
import DoubleDifference.HeadlineTableOwnSeeds
import DoubleDifference.HeadlineTable
import DoubleDifference.HeadlineRepeatedFolds
import DoubleDifference.HeadlineWeights
import DoubleDifference.HeadlineUnbiasedForms
import DoubleDifference.HeadlineLeastNoise
import DoubleDifference.HeadlineLedger
import DoubleDifference.HeadlineTwoRounds
import DoubleDifference.HeadlineSameReading
import DoubleDifference.HeadlineTableForm
import DoubleDifference.HeadlineCorrectedT
import PriceLean.HeadlineAnyEstimate
import PriceLean.HeadlineSameTable
import PriceLean.HeadlineTable
import PriceLean.HeadlineNoSeed
import PriceLean.HeadlineLeaveOneOut
import PriceLean.HeadlineZeroOne
import PriceLean.Final
import PolyPrice.Widen
import PolyPrice.Headline
import PolyPrice.Usual
import PolyPrice.Price
import Ladder.RungsApart
import Secret.Spell
import PriceLean.TwoSteps.Restate
import PriceLean.TwoSteps.Proposition
import OpenPrice.Restate
import OpenInterp.RestateI
import PolyPrice.AsymOrder
import PolyPrice.AsymHeadline
import PolyPrice.DeployedHeadline
import CVNet.Estimable.KFold
import NoSignal.Final
import NoSignal.NcmSpell
import NoSignal.SelFinal
import NoSignal.Sharp
import CVNet.AnyLearner.Restate
import CVNet.StableTraining.TangentInterval
import CVNet.StableTraining.TwoPassRates
import Freeze.ConstantStep
import Freeze.ConstantStepCoverage
import Freeze.FrozenCoverage
import Freeze.StoppingRule
import Freeze.StoppingTime
import Reciprocity.HeadlineSwap
import Reciprocity.HeadlineOwnAnySplit
import Reciprocity.HeadlineSameDraws
import Reciprocity.HeadlineRefit
import Reciprocity.HeadlineDifference
import Reciprocity.HeadlineCoupled
import Reciprocity.HeadlineReadingCovers
import Reciprocity.HeadlineSurplus
import Reciprocity.HeadlineEnvelopeReading
import Reciprocity.HeadlineEnvelopeShort
import WorstCase.HeadlineWorstCase
import LengthBound.HeadlineReduction
import LengthBound.HeadlineCovariance
import LengthBound.HeadlineEven
import EchoFit.Spell
import EchoFit.DFineTune
import BlindFit.Statements
import OneFit.ESpell
import OneFit.ELastSpell
import OneFit.FLineSpell
import CVNet.Bagging.SquareIntegrable
import CVNet.Bagging.ForestExamples
import CVNet.Reading.Rademacher
import CVNet.Unbounded.Response
import CVNet.TwoFolds.Main
import PolyPrice.TwoFold
import CVNet.Transformer.VocabularyMinibatch
import CVNet.SeedAdamW
import PubRecord.MainAll
import PubRecord.Curve
import CVNet.FoldMeans.Statements

/-!
# The main theorems

This file proves nothing new. It restates 106 theorems of the library, each with a reference to its
name in the library, and prints the axioms on which they depend. Definitions that occur in the
statements are listed one by one in `TRUST.md`.

Notation used in the descriptions: `K` folds of `b` points, `n = K b`; `R̂` is the cross-validation
estimate and `R̄` the average risk of the `K` trained models; `s² = E n (R̂ - R̄)²` is the true
variance, `D` the average within-fold variance and `C = s² - D` the cross-fold covariance; `D̂` is
the average of the sample variances of the folds; `μ_K = (K-1)((K-2)/(K-1))^{K-2}`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

universe u v w

/-! ## What the textbook error bar omits: slope times reciprocity -/

section
namespace Reciprocity

/-- **Slope times reciprocity.** A learner is trained on multisets of rows with a seed `u` that
is shared by all folds; `loss u S z` is the loss at the row `z` of the model trained on `S`, and
at training size `L = (K - 1) b` it is square integrable. `g` is the loss minus the risk of the
same model, `J ω p` is the centred loss at the held-out row `p`, `Rhat` is the cross-validation
average and `Rbar` the mean risk of the `K` fold models. `D` is the mean second moment of `J`,
and `C` collects the covariances of pairs in different folds: the usual error bar estimates `D`
and omits `C`. `R c` is the covariance, at one new row, of the centred losses of two models that
are trained with the same seed on `L` rows each and share exactly `c` of them. With
`m = (K - 2) b` shared rows `s`, `h u s z w` is the mean centred loss at `z` of a model trained
on `s`, on `w` and on `b - 1` further random rows, and `h'` is `h` minus its mean over `w`: the
pull of the training row `w` on the loss at `z`. Then the variance of cross-validation is
`D + C`; `D = R L`; `C` is `L` times the mean product of the two mutual pulls; `L` times the mean
squared pull is the slope `L (R (m+1) - R m)`; and `|C|` is at most this slope. No stability is
assumed.

In the library: `Reciprocity.slope_times_reciprocity` in `Reciprocity.HeadlineSlope`. -/
theorem _root_.Headline.slope_times_reciprocity {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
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
    |C| ≤ L * (R (m + 1) - R m) :=
  Reciprocity.slope_times_reciprocity P ν K b L m hK hb hL hm loss hmeas hsq g hg J hJ Rhat Rbar hRhat hRbar D C hD hC R hR h h' hh hh'

end Reciprocity
end

section
namespace Reciprocity

/-- **Slope times reciprocity for every randomised learner.** As in
`Headline.slope_times_reciprocity`, but `loss (u, w) l z` is the loss at the row `z` of the model
trained on the list of rows `l`, and the model may depend on the order of the list, as with
minibatches or the bootstrap. The seed `u` is shared by all fits; `w` is the randomness that
every fit draws afresh, `w k` for the model of fold `k`. The one symmetry that is assumed is
`hsym`: the loss averaged over the fresh randomness does not depend on the order in which the
training rows are listed. (`w` with a single value gives one common seed and a symmetric
learner.) `ord` is any fixed way to list a set of rows. `R c` is now the covariance, at one new
row, of the centred losses of two models that share `u` and exactly `c` of their `L` training
rows and draw their own `w`. `h u s z w₁` is the mean centred loss at `z` of a model trained on
`s`, on the row `w₁` and on `b - 1` further random rows, averaged over the fresh randomness as
well, and `h'` is `h` minus its mean over `w₁`. The variance is again `D + C`; `C` is `L` times
the mean product of the two mutual pulls; `L` times the mean squared pull is the slope
`L (R (m+1) - R m)`; and `|C|` is at most this slope.

In the library: `Reciprocity.slope_times_reciprocity_own_seeds` in `Reciprocity.HeadlineOwnSlope`. -/
theorem _root_.Headline.slope_times_reciprocity_own_seeds {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
    (K b L m : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 × 𝒲 → List Z → Z → ℝ) (hg : ∀ s l z, g s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲))) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ => κ)))
    (J : (Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲) → Fin K × Fin b → ℝ)
    (hJ : ∀ x u w p, J (x, u, w) p = g (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (Rhat Rbar : (Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲) → ℝ)
    (hRhat : ∀ x u w, Rhat (x, u, w) = (∑ p, loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p)) / (K * b))
    (hRbar : ∀ x u w, Rbar (x, u, w)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (D C : ℝ) (hD : D = (∑ p, ∫ ω, J ω p ^ 2 ∂μ) / (K * b)) (hC : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂μ) / (K * b))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × ((Fin (L - c) → Z) × 𝒲) × ((Fin (L - c) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))])
    (h h' : 𝒰 → (Fin m → Z) → Z → Z → ℝ)
    (hh : ∀ u s z w₁, h u s z w₁
      = ∫ r : (Fin (b - 1) → Z) × 𝒲, g (u, r.2) (List.ofFn s ++ [w₁] ++ List.ofFn r.1) z ∂(Measure.pi fun _ => P).prod κ)
    (hh' : ∀ u s z w₁, h' u s z w₁ = h u s z w₁ - ∫ w₂, h u s z w₂ ∂P) :
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] = D + C ∧
    C = L * ∫ q : (𝒰 × (Fin m → Z)) × (Z × Z), h' q.1.1 q.1.2 q.2.1 q.2.2 * h' q.1.1 q.1.2 q.2.2 q.2.1
          ∂(ν.prod (Measure.pi fun _ => P)).prod (P.prod P) ∧
    L * ∫ q : (𝒰 × (Fin m → Z)) × (Z × Z), h' q.1.1 q.1.2 q.2.1 q.2.2 ^ 2
          ∂(ν.prod (Measure.pi fun _ => P)).prod (P.prod P) = L * (R (m + 1) - R m) ∧
    |C| ≤ L * (R (m + 1) - R m) :=
  Reciprocity.slope_times_reciprocity_own_seeds P ν κ K b L m hK hb hL hm loss hsym hmeas hsq g hg ord hord μ hμ J hJ Rhat Rbar hRhat hRbar D C hD hC R hR h h' hh hh'

end Reciprocity
end

section
namespace Reciprocity

/-- **The covariance of two models rises, at a growing rate, with the number of shared rows.**
The learner `loss u S z` is symmetric in its training rows `S` and square integrable at training
size `L`; `g` is the loss minus the risk of the same model. `R c` is the covariance, at one new
row, of the centred losses of two models that are trained with the same seed on `L` rows each and
share exactly `c` of them. For `c ≤ L` the curve `R` is nonnegative and nondecreasing, its
increments `R (c+1) - R c` do not decrease, and its last value is the second moment of the
centred loss.

In the library: `Reciprocity.shared_rows_curve` in `Reciprocity.HeadlineCurve`. -/
theorem _root_.Headline.shared_rows_curve {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] (P : Measure Z) [IsProbabilityMeasure P]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (L : ℕ) (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))]) :
    (∀ c ≤ L, 0 ≤ R c) ∧ (∀ c c', c ≤ c' → c' ≤ L → R c ≤ R c') ∧
    (∀ c c', c ≤ c' → c' + 1 ≤ L → R (c + 1) - R c ≤ R (c' + 1) - R c') ∧
    R L = ∫ q : 𝒰 × (Fin L → Z) × Z, g q.1 (univ.val.map q.2.1) q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ : Fin L => P).prod P) :=
  Reciprocity.shared_rows_curve P ν L loss hmeas hsq g hg R hR

end Reciprocity
end

section
namespace Reciprocity

/-- **One correlation bounds the omitted covariance.** The setting is that of
`Headline.slope_times_reciprocity`: `D` is the within part and `C` the omitted part of the
variance of `K`-fold cross-validation, `L = (K - 1) b`, `m = (K - 2) b`, and `R c` is the
covariance at one new row of the centred losses of two models that share `c` of their `L`
training rows, so `R c / D` is their correlation. There are shares `p r ≥ 0` with sum one, the
part of `D` carried jointly by exactly `r` training rows, such that the correlation is the
average of `(c.choose r) / (L.choose r)` and the slope `L (R (m+1) - R m) / D` is the average of
`a r = r (m)_{r-1} / (L-1)_{r-1}`. Consequently, for every `c ≤ L` and every function `A` that is
concave on `[0,1]` and lies above the points `((c.choose r) / (L.choose r), a r)`,
`|C| ≤ L (R (m+1) - R m) ≤ A (R c / D) D`.

In the library: `Reciprocity.omitted_covariance_le_envelope` in `Reciprocity.HeadlineEnvelope`. -/
theorem _root_.Headline.omitted_covariance_le_envelope {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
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
      |C| ≤ L * (R (m + 1) - R m) ∧ L * (R (m + 1) - R m) ≤ A (R c / D) * D :=
  Reciprocity.omitted_covariance_le_envelope P ν K b L m hK hb hL hm loss hmeas hsq g hg J hJ D C hD hC R hR a ha

end Reciprocity
end

section
namespace Reciprocity

/-- **The omitted covariance when the randomness is attached to rows.** `loss u S x z` is the
loss at the row `z` of the model that is trained on the rows `S` of the sample `x` with the
randomness `u`; it reads the sample only in `S` (`hloc`). The randomness `u` is shared by all
fits and may refer to the rows by name or by their place in the training list: bootstrap lists,
orders of presentation, a fixed random state. Given `u` the model need not be symmetric in its
rows. The one symmetry that is assumed is `hsym`: a renaming of the rows can be undone by a
change of `u` that preserves its law. `g`, `J`, `Rhat`, `Rbar`, `D` and `C` are as in
`Headline.slope_times_reciprocity`; the means run over `u` as well. There is a curve `R` such
that `R c` is the covariance, at one new row, of the centred losses of two copies of a model that
share the randomness and the data of `c` of their `L = (K - 1) b` training rows. Two models
trained on different sets of rows that share `c` of them have at most this covariance. The
increments of `R` do not decrease, `R L = D`, the variance of cross-validation is `D + C`, and
`|C|` is at most the slope `L (R (m+1) - R m)` at `m = (K - 2) b`. With
`a r = r (m)_{r-1} / (L-1)_{r-1}`, for every `c ≤ L` and every function `A` that is concave on
`[0,1]` and lies above the points `((c.choose r) / (L.choose r), a r)`, the slope is at most
`A (R c / D) D`. If `A` is largest at `s`, the slope is also at most `A (max x s) D` for every
`x ≤ R c / D`, so that a correlation measured with two models on different sets of rows may be
used. No stability is assumed.

In the library: `Reciprocity.omitted_covariance_le_envelope_row_randomness` in `Reciprocity.HeadlineRowEnvelope`. -/
theorem _root_.Headline.omitted_covariance_le_envelope_row_randomness {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K b L m : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (loss : 𝒰 → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ)
    (hloc : ∀ u S x y z, (∀ p ∈ S, x p = y p) → loss u S x z = loss u S y z)
    (hsym : ∀ (σ : Equiv.Perm (Fin K × Fin b)) (S : Finset (Fin K × Fin b)), S.card = L → ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
      ∀ u x z, loss (φ u) (S.map σ.toEmbedding) x z = loss u S (x ∘ σ) z)
    (hmeas : ∀ S, S.card = L → Measurable fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2)
    (hsq : ∀ S, S.card = L → MemLp (fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2) 2
      ((Measure.pi fun _ => P).prod (ν.prod P)))
    (g : 𝒰 → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ) (hg : ∀ u S x z, g u S x z = loss u S x z - ∫ ζ, loss u S x ζ ∂P)
    (J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ) (hJ : ∀ x u p, J (x, u) p = g u (univ.filter fun q => q.1 ≠ p.1) x (x p))
    (Rhat Rbar : (Fin K × Fin b → Z) × 𝒰 → ℝ)
    (hRhat : ∀ x u, Rhat (x, u) = (∑ p, loss u (univ.filter fun q => q.1 ≠ p.1) x (x p)) / (K * b))
    (hRbar : ∀ x u, Rbar (x, u) = (∑ k, ∫ ζ, loss u (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) x ζ ∂P) / K)
    (D C : ℝ) (hD : D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (hC : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b))
    (a : ℕ → ℝ) (ha : ∀ r, a r = r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)) :
    ∃ R : ℕ → ℝ,
      (∀ S B : Finset (Fin K × Fin b), S.card = L → B ⊆ S →
        cov[fun ω : (Fin K × Fin b → Z) × (Fin K × Fin b → Z) × 𝒰 × Z => g ω.2.2.1 S ω.1 ω.2.2.2,
          fun ω => g ω.2.2.1 S (fun p => if p ∈ B then ω.1 p else ω.2.1 p) ω.2.2.2;
          (Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (ν.prod P))] = R B.card) ∧
      (∀ S S' : Finset (Fin K × Fin b), S.card = L → S'.card = L →
        cov[fun ω : (Fin K × Fin b → Z) × 𝒰 × Z => g ω.2.1 S ω.1 ω.2.2, fun ω => g ω.2.1 S' ω.1 ω.2.2;
          (Measure.pi fun _ => P).prod (ν.prod P)] ≤ R (S ∩ S').card) ∧
      (∀ c c', c ≤ c' → c' + 1 ≤ L → R (c + 1) - R c ≤ R (c' + 1) - R c') ∧ R L = D ∧
      Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν] = D + C ∧
      |C| ≤ L * (R (m + 1) - R m) ∧
      ∀ c ≤ L, ∀ A : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A → (∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r)) →
        L * (R (m + 1) - R m) ≤ A (R c / D) * D ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, (∀ t ∈ Set.Icc (0 : ℝ) 1, A t ≤ A s) → ∀ x ≤ R c / D, L * (R (m + 1) - R m) ≤ A (max x s) * D :=
  Reciprocity.omitted_covariance_le_envelope_row_randomness P ν K b L m hK hb hL hm loss hloc hsym hmeas hsq g hg J hJ Rhat Rbar hRhat hRbar D C hD hC a ha

end Reciprocity
end

section
namespace Reciprocity

/-- **The bound by one correlation is attained everywhere.** Let the law `P` of a row have an
event of probability strictly between zero and one. Take `K ≥ 2` folds of `b ≥ 1` rows,
`L = (K - 1) b`, `m = (K - 2) b`, any number `c < L` of shared rows, and let `A` be the least
concave majorant on `[0,1]` of the points `((c.choose r) / (L.choose r), a r)` with
`a r = r (m)_{r-1} / (L-1)_{r-1}`. For every `u` in `[0,1]` there is a learner with losses in
`[0,1]`, symmetric in its training rows, for which the within part `D` is positive, two models
that share `c` rows have loss correlation exactly `u`, and the omitted part is exactly
`C = A u · D`. So in `Headline.omitted_covariance_le_envelope` no smaller function than `A` can
stand on the right.

In the library: `Reciprocity.envelope_attained` in `Reciprocity.HeadlineAttained`. -/
theorem _root_.Headline.envelope_attained {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (S₀ : Set Z) (hS₀ : MeasurableSet S₀) (hS0 : 0 < P.real S₀) (hS1 : P.real S₀ < 1)
    (K b L m c : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b) (hc : c < L)
    (a : ℕ → ℝ) (ha : ∀ r, a r = r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ r ≤ L, a r ≤ A' ((c.choose r : ℝ) / L.choose r)) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ loss : 𝒰 → Multiset Z → Z → ℝ, (∀ s S z, loss s S z ∈ Set.Icc (0 : ℝ) 1) ∧
      (Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) ∧
      ∀ (g : 𝒰 → Multiset Z → Z → ℝ) (_ : ∀ s S z, g s S z = loss s S z - ∫ ζ, loss s S ζ ∂P)
        (J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
        (_ : ∀ ω p, J ω p = g ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
        (D C : ℝ) (_ : D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b))
        (_ : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b))
        (Rc : ℝ) (_ : Rc = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
              g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
            fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
            ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))]),
        0 < D ∧ Rc = u * D ∧ C = A u * D :=
  Reciprocity.envelope_attained P ν S₀ hS₀ hS0 hS1 K b L m c hK hb hL hm hc a ha A hA hA1 hA2 u hu

end Reciprocity
end

section
namespace Reciprocity

/-- **The omitted covariance for large folds.** Fix `K ≥ 3` folds and put
`q = (K - 2) / (K - 1)`. For every `ε > 0` there is a fold size `b₀` that works for all data laws
and all learners at once: as soon as `b ≥ b₀`, the omitted part `C` of the variance of `K`-fold
cross-validation satisfies `|C| ≤ (x log x / (q log q) + ε) D`, where `D` is the within part and
`x = R / D` is the correlation, at one new row, of the centred losses of two models that share
`m = (K - 2) b` of their `L = (K - 1) b` training rows, which is what two fold models share. The
learner is symmetric in its rows and square integrable; no stability is assumed.

In the library: `Reciprocity.omitted_covariance_large_folds` in `Reciprocity.HeadlineLimit`. -/
theorem _root_.Headline.omitted_covariance_large_folds (K : ℕ) (hK : 3 ≤ K) (q : ℝ) (hq : q = ((K : ℝ) - 2) / ((K : ℝ) - 1)) (ε : ℝ) (hε : 0 < ε) :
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
      |C| ≤ (R / D * Real.log (R / D) / (q * Real.log q) + ε) * D :=
  Reciprocity.omitted_covariance_large_folds K hK q hq ε hε

end Reciprocity
end

section
namespace Reciprocity

/-- **Any resampling scheme.** There are finitely many rows `ι` and finitely many models `τ`.
Model `t` is trained on a preset set `W t` of `L` rows and scored on a preset set `E t` of rows
outside `W t`; all models use the same rule `loss u S z`, symmetric in the training rows `S`, and
the same seed `u`. `J t i` is the loss of model `t` at the row `i` minus the risk of model `t`,
and `F` is a weighted sum of these centred losses. `R c` is the covariance at one new row of the
centred losses of two models that share `c` training rows. `h c z w` is the mean centred loss at
`z` of a model trained on `c` given rows, on `w` and on `L - (c + 1)` further random rows, `h' c`
is `h c` minus its mean over `w`, and `γ c` is the mean product of the two mutual pulls
`h' c z w` and `h' c w z`. Then `F` has mean zero, and its variance has three parts: `R L` times
the sum of squared weights; for every pair of models the rows that both score, with `R` at the
number of shared training rows; and for every pair of models the pairs of rows that lie in each
other's training sets, with `γ` at the number of shared training rows. All other pairs contribute
nothing. Moreover `|γ c| ≤ R (c+1) - R c`.

In the library: `Reciprocity.any_resampling_scheme` in `Reciprocity.HeadlineScheme`. -/
theorem _root_.Headline.any_resampling_scheme {Z 𝒰 ι τ : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι] [Fintype τ]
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
    ∀ c < L, |γ c| ≤ R (c + 1) - R c :=
  Reciprocity.any_resampling_scheme P ν L loss hmeas hsq g hg W E w hW hE F hF R hR h h' hh hh' γ hγ

end Reciprocity
end

/-! ## Two models that share test rows show the covariance of their errors -/

section
namespace DoubleDifference

/-- **The double difference.** The rows `ω.1` are independent with law `P`, the seed `ω.2` has
law `ν` and may contain all randomness of both fits. One model is trained on the rows `W` and
tested on the rows `I`, the other is trained on `W'` and tested on `I'`; no model is tested on
its own training rows, and at least two test rows are common to both. The loss `ℓ` of the first
model is any square integrable function of the labelled family of its training rows, of the seed
and of the scored row, and so is the loss `ℓ'` of the second model: the two fits may follow
different rules and use different numbers of rows, and neither has to be symmetric in its rows.
`r` and `r'` are the true risks of the two trained models, `m` and `m'` their mean test losses,
`mA` and `mA'` the means of the same losses over the common test rows, and `cA` is the sample
covariance of the two losses over the common test rows. Then
`(m - mA) (m' - mA') + (1 / |I| + 1 / |I'| - 1 / |I ∩ I'|) cA`, a function of the test losses
alone, is integrable, and its mean is exactly the covariance of the two errors `m - r` and
`m' - r'`. The second form is the same identity for the sums of the losses minus the risks. No
stability is assumed and the sample size is arbitrary.

In the library: `DoubleDifference.double_difference` in `DoubleDifference.HeadlineTwoModels`. -/
theorem _root_.Headline.double_difference {Z 𝒰 ι : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (W W' I I' : Finset ι) (hW : Disjoint W I) (hW' : Disjoint W' I') (hA : 2 ≤ (I ∩ I').card)
    (ℓ : (W → Z) × 𝒰 × Z → ℝ) (ℓ' : (W' → Z) × 𝒰 × Z → ℝ)
    (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (hℓ' : MemLp ℓ' 2 ((Measure.pi fun _ => P).prod (ν.prod P)))
    (e e' : (ι → Z) × 𝒰 → ι → ℝ)
    (he : ∀ ω i, e ω i = ℓ (fun j => ω.1 j, ω.2, ω.1 i)) (he' : ∀ ω i, e' ω i = ℓ' (fun j => ω.1 j, ω.2, ω.1 i))
    (r r' m m' mA mA' cA : (ι → Z) × 𝒰 → ℝ)
    (hr : ∀ ω, r ω = ∫ ζ, ℓ (fun j => ω.1 j, ω.2, ζ) ∂P) (hr' : ∀ ω, r' ω = ∫ ζ, ℓ' (fun j => ω.1 j, ω.2, ζ) ∂P)
    (hm : ∀ ω, m ω = (∑ i ∈ I, e ω i) / I.card) (hm' : ∀ ω, m' ω = (∑ i ∈ I', e' ω i) / I'.card)
    (hmA : ∀ ω, mA ω = (∑ i ∈ I ∩ I', e ω i) / (I ∩ I').card) (hmA' : ∀ ω, mA' ω = (∑ i ∈ I ∩ I', e' ω i) / (I ∩ I').card)
    (hcA : ∀ ω, cA ω = (∑ i ∈ I ∩ I', (e ω i - mA ω) * (e' ω i - mA' ω)) / ((I ∩ I').card - 1)) :
    Integrable (fun ω => (m ω - mA ω) * (m' ω - mA' ω) + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) * cA ω)
      ((Measure.pi fun _ => P).prod ν) ∧
    cov[fun ω => m ω - r ω, fun ω => m' ω - r' ω; (Measure.pi fun _ => P).prod ν]
      = ∫ ω, ((m ω - mA ω) * (m' ω - mA' ω) + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) * cA ω) ∂(Measure.pi fun _ => P).prod ν ∧
    ∫ ω, (∑ i ∈ I, (e ω i - r ω)) * (∑ i ∈ I', (e' ω i - r' ω)) ∂(Measure.pi fun _ => P).prod ν
      = I.card * I'.card
        * ∫ ω, ((m ω - mA ω) * (m' ω - mA' ω) + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) * cA ω) ∂(Measure.pi fun _ => P).prod ν :=
  DoubleDifference.double_difference P ν W W' I I' hW hW' hA ℓ ℓ' hℓ hℓ' e e' he he' r r' m m' mA mA' cA hr hr' hm hm' hmA hmA' hcA

end DoubleDifference
end

section
namespace DoubleDifference

/-- **An exactly unbiased variance for overlapping test sets.** The rows `ω.1` are independent
with law `P`, the seed `ω.2` has law `ν` and may contain all randomness of all fits. Model `t` is
trained on the rows `W t` and tested on the rows `I t`, which it has not seen; its loss `ℓ t` is
any square integrable function of the labelled family of its training rows, of the seed and of
the scored row. The plan `W`, `I` and the weights `c` are fixed in advance, and each two test
sets have at least two rows in common; the case `s = t` asks for two test rows per model. `r ω t`
is the true risk of model `t`, `m ω t` its mean test loss, `mA ω s t` the mean loss of model `s`
over the test rows that it shares with model `t`, and `cA ω s t` the sample covariance of the
losses of the models `s` and `t` over these rows. Then `V`, a function of the test losses alone,
is integrable, the weighted error `∑ t, c t * (m ω t - r ω t)` has mean zero, and the mean of `V`
is exactly its variance. No symmetry of the fits and no stability is assumed, and the sample size
is arbitrary.

In the library: `DoubleDifference.variance_of_shared_tests` in `DoubleDifference.HeadlineManyModels`. -/
theorem _root_.Headline.variance_of_shared_tests {Z 𝒰 ι τ : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι] [Fintype τ]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (W I : τ → Finset ι) (hW : ∀ t, Disjoint (W t) (I t)) (hA : ∀ s t, 2 ≤ (I s ∩ I t).card)
    (ℓ : ∀ t, (W t → Z) × 𝒰 × Z → ℝ) (hℓ : ∀ t, MemLp (ℓ t) 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (c : τ → ℝ)
    (e : (ι → Z) × 𝒰 → τ → ι → ℝ) (he : ∀ ω t i, e ω t i = ℓ t (fun j => ω.1 j, ω.2, ω.1 i))
    (r m : (ι → Z) × 𝒰 → τ → ℝ) (hr : ∀ ω t, r ω t = ∫ ζ, ℓ t (fun j => ω.1 j, ω.2, ζ) ∂P)
    (hm : ∀ ω t, m ω t = (∑ i ∈ I t, e ω t i) / (I t).card)
    (mA cA : (ι → Z) × 𝒰 → τ → τ → ℝ) (hmA : ∀ ω s t, mA ω s t = (∑ i ∈ I s ∩ I t, e ω s i) / (I s ∩ I t).card)
    (hcA : ∀ ω s t, cA ω s t = (∑ i ∈ I s ∩ I t, (e ω s i - mA ω s t) * (e ω t i - mA ω t s)) / ((I s ∩ I t).card - 1))
    (V : (ι → Z) × 𝒰 → ℝ)
    (hV : ∀ ω, V ω = ∑ s, ∑ t, c s * c t * ((m ω s - mA ω s t) * (m ω t - mA ω t s)
      + (1 / (I s).card + 1 / (I t).card - 1 / (I s ∩ I t).card) * cA ω s t)) :
    Integrable V ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, ∑ t, c t * (m ω t - r ω t) ∂(Measure.pi fun _ => P).prod ν = 0 ∧
    ∫ ω, V ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => ∑ t, c t * (m ω t - r ω t); (Measure.pi fun _ => P).prod ν] :=
  DoubleDifference.variance_of_shared_tests P ν W I hW hA ℓ hℓ c e he r m hr hm mA cA hmA hcA V hV

end DoubleDifference
end

/-! ## Repeated cross-validation reads its own variance -/

section
namespace DoubleDifference

/-- **Repeated cross-validation reads its own variance for any folds of one size.** No balance is
assumed. `loss (u, w) l z` is the loss at the row `z` of the model trained on the list of rows
`l`; the seed `u` is shared by all fits and `w (r, k)` is the randomness that the model of the
fold `k` in round `r` draws afresh. The one symmetry that is assumed is `hsym`: the loss averaged
over the fresh randomness does not depend on the order of the training rows. The loss is square
integrable at training size `L = (K - 1) b`. `K`-fold cross-validation with `K ≥ 3` is run
`R ≥ 2` times on `n = K b` independent rows. `f r i` is the fold of the row `i` in round `r`. The
folds are fixed without looking at the rows, for example drawn at random; each has `b` rows, and
`a r s k l`, the number of rows that the fold `k` of round `r` and the fold `l` of round `s` have
in common, may be any number `≥ 2`. `e` are the held-out losses, `ρ` the risks of the `R K`
models, `J` the losses minus the risk of the same model, `Rhat` the mean score, `Rbar` the mean
risk, `Dhat` the average within-fold sample variance, and `C` the covariance that one round
omits. For two rounds `r ≠ s` lay the differences `e ω r i - e ω s i` out in the `K × K` table of
the two folds: `c` are the cell means, `v` the sample variances within the cells, `t` the
interactions of the cell means, and `lam` explicit weights that depend on the cell sizes alone.
`Ghat`, `Bhat` and `Mhat` are averages over the pairs of rounds. Then `Mhat` is exactly unbiased
for what two rounds have in common over the pairs of rows that both separate, the mean of
`Vhat = Dhat - (1 - 1 / R) Ghat + Bhat / R + (1 - 1 / R) Mhat` is the variance of
`√n (Rhat - Rbar)` plus `(E Bhat - C) / R`, this excess is nonnegative and at most
`2 E Bhat / R`, and the bar is still not too short on average if `Mhat` is cut off at zero. No
stability is assumed and the sample size is arbitrary.

In the library: `DoubleDifference.any_folds_read_their_variance` in `DoubleDifference.HeadlineAnyFolds`. -/
theorem _root_.Headline.any_folds_read_their_variance {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
    (K R b n L : ℕ) (hK : 3 ≤ K) (hR : 2 ≤ R) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hb : ∀ r k, (univ.filter fun i => f r i = k).card = b)
    (a : Fin R → Fin R → Fin K → Fin K → ℕ) (ha : ∀ r s k l, a r s k l = (univ.filter fun i => f r i = k ∧ f s i = l).card)
    (ha2 : ∀ r s, r ≠ s → ∀ k l, 2 ≤ a r s k l)
    (ord : Finset (Fin n) → List (Fin n)) (hord : ∀ S, (ord S : Multiset (Fin n)) = S.val)
    (μ : Measure ((Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲))) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ => κ)))
    (e J : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin n → ℝ)
    (ρ : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin K → ℝ)
    (he : ∀ x u w r i, e (x, u, w) r i = loss (u, w (r, f r i)) ((ord (univ.filter fun j => f r j ≠ f r i)).map x) (x i))
    (hρ : ∀ x u w r k, ρ (x, u, w) r k = ∫ ζ, loss (u, w (r, k)) ((ord (univ.filter fun j => f r j ≠ k)).map x) ζ ∂P)
    (hJ : ∀ ω r i, J ω r i = e ω r i - ρ ω r (f r i))
    (Rhat Rbar Dhat Ghat Bhat Mhat Vhat : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n)) (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ρ ω r k) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂μ) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (c v t : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin R → Fin K → Fin K → ℝ) (lam : Fin R → Fin R → Fin K → Fin K → ℝ)
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i)) / a r s k l)
    (hv : ∀ ω r s k l, v ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i - c ω r s k l) ^ 2) / (a r s k l - 1))
    (ht : ∀ ω r s k l, t ω r s k l = c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K + (∑ k', ∑ l', c ω r s k' l') / K ^ 2)
    (hlam : ∀ r s k l, lam r s k l = (K / (K - 2)) ^ 2 * ((b - a r s k l) ^ 2 - (∑ l', ((b : ℝ) - a r s k l') ^ 2) / (K * (K - 1))
      - (∑ k', ((b : ℝ) - a r s k' l) ^ 2) / (K * (K - 1)) + (∑ k', ∑ l', ((b : ℝ) - a r s k' l') ^ 2) / (K * (K - 1)) ^ 2))
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, a r s k l * v ω r s k l) / (2 * n)) / (R * (R - 1)))
    (hBhat : ∀ ω, Bhat ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, L / (b - a r s k l) * v ω r s k l) / (2 * K ^ 2)) / (R * (R - 1)))
    (hMhat : ∀ ω, Mhat ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, (((b : ℝ) - a r s k l) ^ 2 / a r s k l * v ω r s k l - lam r s k l * t ω r s k l ^ 2))
      / (2 * n)) / (R * (R - 1)))
    (hVhat : ∀ ω, Vhat ω = Dhat ω - (1 - 1 / R) * Ghat ω + Bhat ω / R + (1 - 1 / R) * Mhat ω) :
    Integrable Vhat μ ∧
    ∫ ω, Mhat ω ∂μ = (∑ r, ∑ s with s ≠ r, (∑ i, ∑ j with f r i ≠ f r j ∧ f s i ≠ f s j, ∫ ω, J ω r i * J ω s j ∂μ) / n) / (R * (R - 1)) ∧
    ∫ ω, Vhat ω ∂μ = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] + (∫ ω, Bhat ω ∂μ - C) / R ∧
    0 ≤ (∫ ω, Bhat ω ∂μ - C) / R ∧ (∫ ω, Bhat ω ∂μ - C) / R ≤ 2 * (∫ ω, Bhat ω ∂μ) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ]
      ≤ ∫ ω, (Dhat ω - (1 - 1 / R) * Ghat ω + Bhat ω / R + (1 - 1 / R) * max (Mhat ω) 0) ∂μ :=
  DoubleDifference.any_folds_read_their_variance P ν κ K R b n L hK hR hn hL loss hsym hmeas hsq f hb a ha ha2 ord hord μ hμ e J ρ he hρ hJ Rhat Rbar Dhat Ghat Bhat Mhat Vhat hRhat hRbar r₀ C hC hDhat c v t lam hc hv ht hlam hGhat hBhat hMhat hVhat

end DoubleDifference
end

section
namespace DoubleDifference

/-- **Two-way tables read the variance of repeated cross-validation for every randomised
learner.** Here `loss (u, w) l z` is the loss at the row `z` of the model trained on the list of
rows `l`. The model may depend on the order of the list, as with minibatches or the bootstrap.
The seed `u` is shared by all fits; `w (r, k)` is the randomness that the model of the fold `k`
in round `r` draws afresh. The one symmetry that is assumed is `hsym`: the loss averaged over the
fresh randomness does not depend on the order in which the training rows are listed. (`w` with a
single value gives one common seed and a symmetric learner; `u` with a single value gives fits
that share nothing but rows.) The loss is square integrable at training size `L = (K - 1) b`.
`K`-fold cross-validation is run `R ≥ 2` times on `n = K b` independent rows; `f r i` is the fold
of the row `i` in round `r`, fixed in advance, and each two folds of two different rounds have
exactly `a = b / K ≥ 2` rows in common. `ord` is any fixed way to list a set of rows. `e` are the
held-out losses, `ρ` the risks of the `R K` models, `J` the losses minus the risk of the same
model, `Rhat` the mean score, `Rbar` the mean risk, `Dhat` the average within-fold sample
variance, and `C` the covariance that one round omits. For two rounds `r ≠ s` lay the differences
`e ω r i - e ω s i` out in the `K × K` table of the two folds, with cell means `c ω r s k l`.
`Ghat` is half the mean square within the cells and `Hhat` half the mean square of the
interaction, both averaged over the pairs of rounds. Then `(K - 1)² (Ghat - Hhat)` is exactly
unbiased for `n (1 - 1 / K)²` times the covariance of `J ω r i` and `J ω s j` for two rows that
both rounds separate. The mean of
`Vhat = Dhat + ((K + 1) / R - 1) Ghat + (1 - 1 / R) (K - 1)² (Ghat - Hhat)` is the variance of
`√n (Rhat - Rbar)` plus `(K E Ghat - C) / R`, this excess is nonnegative and at most
`2 K E Ghat / R`, and the bar is still not too short on average if the last part is cut off at
zero. No stability is assumed and the sample size is arbitrary.

In the library: `DoubleDifference.two_way_tables_own_seeds` in `DoubleDifference.HeadlineTableOwnSeeds`. -/
theorem _root_.Headline.two_way_tables_own_seeds {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (ord : Finset (Fin n) → List (Fin n)) (hord : ∀ S, (ord S : Multiset (Fin n)) = S.val)
    (μ : Measure ((Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲))) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ => κ)))
    (e J : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin n → ℝ)
    (ρ : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin K → ℝ)
    (he : ∀ x u w r i, e (x, u, w) r i = loss (u, w (r, f r i)) ((ord (univ.filter fun j => f r j ≠ f r i)).map x) (x i))
    (hρ : ∀ x u w r k, ρ (x, u, w) r k = ∫ ζ, loss (u, w (r, k)) ((ord (univ.filter fun j => f r j ≠ k)).map x) ζ ∂P)
    (hJ : ∀ ω r i, J ω r i = e ω r i - ρ ω r (f r i))
    (Rhat Rbar Dhat Ghat Hhat Vhat : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n)) (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ρ ω r k) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂μ) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (c : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin R → Fin K → Fin K → ℝ)
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i)) / a)
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i - c ω r s k l) ^ 2) / (a - 1) / 2)
      / (R * (R - 1) * K ^ 2))
    (hHhat : ∀ ω, Hhat ω = (∑ r, ∑ s with s ≠ r, a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K
        + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2) / (R * (R - 1)))
    (hVhat : ∀ ω, Vhat ω = Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * ((K - 1) ^ 2 * (Ghat ω - Hhat ω))) :
    Integrable Vhat μ ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j →
      n * (1 - 1 / K) ^ 2 * ∫ ω, J ω r i * J ω s j ∂μ = ∫ ω, (K - 1) ^ 2 * (Ghat ω - Hhat ω) ∂μ) ∧
    ∫ ω, Vhat ω ∂μ = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] + (K * ∫ ω, Ghat ω ∂μ - C) / R ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂μ - C) / R ∧ (K * ∫ ω, Ghat ω ∂μ - C) / R ≤ 2 * (K * ∫ ω, Ghat ω ∂μ) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ]
      ≤ ∫ ω, (Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * max ((K - 1) ^ 2 * (Ghat ω - Hhat ω)) 0) ∂μ :=
  DoubleDifference.two_way_tables_own_seeds P ν κ K R a b n L hK hR ha hb hn hL loss hsym hmeas hsq f hf ord hord μ hμ e J ρ he hρ hJ Rhat Rbar Dhat Ghat Hhat Vhat hRhat hRbar r₀ C hC hDhat c hc hGhat hHhat hVhat

end DoubleDifference
end

section
namespace DoubleDifference

/-- **Repeated cross-validation reads its own variance from two-way tables.** The `n = K b` rows
`ω.1` are independent with law `P`, all models use one seed `ω.2`, and the learner `loss u S z`
is symmetric in its training rows `S` and square integrable at training size `L = (K - 1) b`.
`K`-fold cross-validation is run `R ≥ 2` times; `f r i` is the fold of the row `i` in round `r`,
fixed in advance, and each two folds of two different rounds have exactly `a = b / K ≥ 2` rows in
common. `e` are the held-out losses, `J` these losses minus the risk of the same model, `Rhat`
the mean score, `Rbar` the mean risk of all `R K` models, `Dhat` the average within-fold sample
variance, and `C` the covariance that one round omits. For two rounds `r ≠ s` lay the differences
`e ω r i - e ω s i` out in the `K × K` table of the two folds, with cell means `c ω r s k l`.
`Ghat` is half the mean square within the cells and `Hhat` half the mean square of the
interaction, both averaged over the pairs of rounds. Then `(K - 1)² (Ghat - Hhat)` is exactly
unbiased for `n (1 - 1 / K)²` times the covariance of `J ω r i` and `J ω s j` for two rows that
both rounds separate. The mean of
`Vhat = Dhat + ((K + 1) / R - 1) Ghat + (1 - 1 / R) (K - 1)² (Ghat - Hhat)` is the variance of
`√n (Rhat - Rbar)` plus `(K E Ghat - C) / R`, this excess is nonnegative, and the bar is still
not too short on average if the last part is cut off at zero. No weights have to be solved for,
no stability is assumed, and the sample size is arbitrary.

In the library: `DoubleDifference.two_way_tables_read_variance` in `DoubleDifference.HeadlineTable`. -/
theorem _root_.Headline.two_way_tables_read_variance {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (Rhat Rbar Dhat Ghat Hhat Vhat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ k).val.map ω.1) ζ ∂P) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂(Measure.pi fun _ => P).prod ν) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (c : (Fin n → Z) × 𝒰 → Fin R → Fin R → Fin K → Fin K → ℝ)
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i)) / a)
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i - c ω r s k l) ^ 2) / (a - 1) / 2)
      / (R * (R - 1) * K ^ 2))
    (hHhat : ∀ ω, Hhat ω = (∑ r, ∑ s with s ≠ r, a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K
        + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2) / (R * (R - 1)))
    (hVhat : ∀ ω, Vhat ω = Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * ((K - 1) ^ 2 * (Ghat ω - Hhat ω))) :
    Integrable Vhat ((Measure.pi fun _ => P).prod ν) ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j → n * (1 - 1 / K) ^ 2 * ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν
      = ∫ ω, (K - 1) ^ 2 * (Ghat ω - Hhat ω) ∂(Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      + (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      ≤ ∫ ω, (Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * max ((K - 1) ^ 2 * (Ghat ω - Hhat ω)) 0) ∂(Measure.pi fun _ => P).prod ν :=
  DoubleDifference.two_way_tables_read_variance P ν K R a b n L hK hR ha hb hn hL loss hmeas hsq f hf e J he hJ Rhat Rbar Dhat Ghat Hhat Vhat hRhat hRbar r₀ C hC hDhat c hc hGhat hHhat hVhat

end DoubleDifference
end

section
namespace DoubleDifference

/-- **Repeated cross-validation reads its own variance.** The `n = K b` rows `ω.1` are
independent with law `P`, all models use one seed `ω.2`, and the learner `loss u S z` is
symmetric in its training rows `S` and square integrable at training size `L = (K - 1) b`. There
are `R ≥ 2` rounds of `K` folds; `f r i` is the fold of the row `i` in round `r`. The plan is
fixed in advance and balanced: each two folds of two different rounds have exactly
`a = b / K ≥ 2` rows in common. `e ω r i` is the loss at the held-out row `i` in round `r` and
`J ω r i` this loss minus the risk of the same model; `Rhat` is the mean score of all rounds and
`Rbar` the mean risk of all `R K` models. `C` is the covariance that one round `r₀` omits, the
sum over pairs in different folds. `Dhat` is the usual variance estimate, the average within-fold
sample variance. `Ghat` averages, over the pairs of rounds and the cells of rows that two folds
have in common, half the sample variance of the difference of the two losses. For two rows
`i ≠ j` let `δ r i j` be one if round `r` separates them and zero otherwise, `q i j` the number
of separating rounds, and `u` the losses minus their mean over the rounds. `x₁` and `x₂` solve
the two linear equations `h1`, `h2`, which depend on the plan alone, and `ghat` is the quadratic
form of `u` with these weights, divided by `N`. Then `N` is positive; the mean of `ghat` is
exactly the covariance of `J ω r i` and `J ω s j` for two rows that the rounds `r ≠ s` both
separate; the mean of `Vhat = Dhat + ((K + 1) / R - 1) Ghat + (1 - 1 / R) n (1 - 1 / K)² ghat` is
the variance of `√n (Rhat - Rbar)` plus `(K E Ghat - C) / R`; and this excess is nonnegative, so
that the error bar is never too short on average, also after the last term has been cut off at
zero. No stability is assumed and the sample size is arbitrary.

In the library: `DoubleDifference.repeated_folds_read_their_variance` in `DoubleDifference.HeadlineRepeatedFolds`. -/
theorem _root_.Headline.repeated_folds_read_their_variance {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J u : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (hu : ∀ ω r i, u ω r i = e ω r i - (∑ s, e ω s i) / R)
    (Rhat Rbar Dhat Ghat ghat Vhat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ k).val.map ω.1) ζ ∂P) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂(Measure.pi fun _ => P).prod ν) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i
        - (∑ j with f r j = k ∧ f s j = l, (e ω r j - e ω s j)) / a) ^ 2) / (a - 1) / 2) / (R * (R - 1) * K ^ 2))
    (δ : Fin R → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, δ r i j) (x₁ x₂ N : ℝ)
    (h1 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x₁ * (R - 1) + x₂ * ((1 - 1 / R) * q i j)))
    (h2 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
      = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / R) * q i j) + x₂ * (q i j * (1 - 2 / R + q i j / R ^ 2))))
    (hN : N = ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / R) ^ 2 - x₁ * (q i j * (1 - q i j / R)) - x₂ * (q i j * (1 - q i j / R) ^ 2)))
    (hghat : ∀ ω, ghat ω = (∑ i, ∑ j with j ≠ i, ((∑ r, δ r i j * u ω r i) * (∑ s, δ s i j * u ω s j)
        - x₁ * ∑ r, u ω r i * u ω r j - x₂ * ∑ r, δ r i j * (u ω r i * u ω r j))) / N)
    (hVhat : ∀ ω, Vhat ω = Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * (n * (1 - 1 / K) ^ 2 * ghat ω)) :
    0 < N ∧ Integrable Vhat ((Measure.pi fun _ => P).prod ν) ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j →
      ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν = ∫ ω, ghat ω ∂(Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      + (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      ≤ ∫ ω, (Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * max (n * (1 - 1 / K) ^ 2 * ghat ω) 0) ∂(Measure.pi fun _ => P).prod ν :=
  DoubleDifference.repeated_folds_read_their_variance P ν K R a b n L hK hR ha hb hn hL loss hmeas hsq f hf e J u he hJ hu Rhat Rbar Dhat Ghat ghat Vhat hRhat hRbar r₀ C hC hDhat hGhat δ hδ q hq x₁ x₂ N h1 h2 hN hghat hVhat

end DoubleDifference
end

section
namespace DoubleDifference

/-- **The weights exist and are unique.** For a balanced plan of `R ≥ 2` rounds of `K ≥ 2` folds,
in which each two folds of two different rounds have exactly `a ≥ 2` rows in common, let `q i j`
be the number of rounds that put the rows `i` and `j` into different folds. Then exactly one pair
of weights solves the two linear equations that `Headline.repeated_folds_read_their_variance`
asks for, and for this pair the normalising constant is positive. So the quadratic form of that
theorem is defined for every balanced plan.

In the library: `DoubleDifference.weights_exist_unique` in `DoubleDifference.HeadlineWeights`. -/
theorem _root_.Headline.weights_exist_unique (K R a n : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (f : Fin R → Fin n → Fin K)
    (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, if f r i = f r j then 0 else 1) :
    (∃! x : ℝ × ℝ,
      ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x.1 * (R - 1) + x.2 * ((1 - 1 / R) * q i j)) ∧
      ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
        = ∑ i, ∑ j with j ≠ i, (x.1 * ((1 - 1 / R) * q i j) + x.2 * (q i j * (1 - 2 / R + q i j / R ^ 2)))) ∧
    ∀ x₁ x₂ : ℝ, ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x₁ * (R - 1) + x₂ * ((1 - 1 / R) * q i j)) →
      ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
        = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / R) * q i j) + x₂ * (q i j * (1 - 2 / R + q i j / R ^ 2))) →
      0 < ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / R) ^ 2 - x₁ * (q i j * (1 - q i j / R)) - x₂ * (q i j * (1 - q i j / R) ^ 2)) :=
  DoubleDifference.weights_exist_unique K R a n hK hR ha f hf q hq

end DoubleDifference
end

section
namespace DoubleDifference

/-- **A whole class of unbiased readings.** The `n = K b` rows `ω.1` are independent with law
`P`, all models use one seed `ω.2`, and the learner `loss u S z` is symmetric in its training
rows `S` and square integrable at training size `L = (K - 1) b`. There are `R ≥ 2` rounds of `K`
folds; `f r i` is the fold of the row `i` in round `r`, and each two folds of two different
rounds have exactly `a = b / K` rows in common. `e ω r i` is the loss at the held-out row `i` in
round `r` and `J ω r i` this loss minus the risk of the same model; `δ r i j` is one if round `r`
separates the rows `i` and `j` and zero otherwise. Take any numbers `Q i j r s` such that nothing
changes when a constant is added to all losses of one row (`hrow`, `hcol`), such that the two
total sums of the diagonal entries vanish (`hdiag`, `hdiag'`), and with the normalisation `hone`.
Then the mean of `∑ i ≠ j, ∑ r s, Q i j r s * e r i * e s j` is exactly the covariance of
`J ω r i` and `J ω s j` for two rows that the rounds `r ≠ s` both separate, whatever the learner
is.

In the library: `DoubleDifference.quadratic_forms_unbiased` in `DoubleDifference.HeadlineUnbiasedForms`. -/
theorem _root_.Headline.quadratic_forms_unbiased {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hR : 2 ≤ R) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (δ : Fin R → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (Q : Fin n → Fin n → Fin R → Fin R → ℝ) (hrow : ∀ i j r, ∑ s, Q i j r s = 0) (hcol : ∀ i j s, ∑ r, Q i j r s = 0)
    (hdiag : ∑ i, ∑ j with j ≠ i, ∑ r, Q i j r r = 0) (hdiag' : ∑ i, ∑ j with j ≠ i, ∑ r, δ r i j * Q i j r r = 0)
    (hone : ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (δ r i j * δ s i j) = 1) :
    Integrable (fun ω => ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (e ω r i * e ω s j)) ((Measure.pi fun _ => P).prod ν) ∧
    ∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j → ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν
      = ∫ ω, ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (e ω r i * e ω s j) ∂(Measure.pi fun _ => P).prod ν :=
  DoubleDifference.quadratic_forms_unbiased P ν K R a b n L hR hb hn hL loss hmeas hsq f hf e J he hJ δ hδ Q hrow hcol hdiag hdiag' hone

end DoubleDifference
end

section
namespace DoubleDifference

/-- **The least noise.** The plan has `R ≥ 2` rounds of `K` folds; `f r i` is the fold of the row
`i` in round `r`, and each two folds of two different rounds have exactly `a ≥ 2` rows in common.
The loss at the row `i` in round `r` is `e ω r i = h ω i + ε ω r i`, where `h` is any difficulty
of the row and the numbers `ε` are independent, centred and of variance `v`. `δ`, `q`, `x₁`,
`x₂`, `N` and `ghat` are those of `Headline.repeated_folds_read_their_variance`. Then `ghat` has
mean zero and variance `2 v² / N`, and no quadratic form of the class of
`Headline.quadratic_forms_unbiased` has a smaller variance.

In the library: `DoubleDifference.least_noise` in `DoubleDifference.HeadlineLeastNoise`. -/
theorem _root_.Headline.least_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K R a n : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (f : Fin R → Fin n → Fin K)
    (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (ε : Ω → Fin R → Fin n → ℝ) (v : ℝ) (hi : iIndepFun (fun (p : Fin R × Fin n) ω => ε ω p.1 p.2) μ)
    (hε : ∀ r i, MemLp (fun ω => ε ω r i) 2 μ) (hε0 : ∀ r i, ∫ ω, ε ω r i ∂μ = 0) (hεv : ∀ r i, ∫ ω, ε ω r i ^ 2 ∂μ = v)
    (h : Ω → Fin n → ℝ) (e u : Ω → Fin R → Fin n → ℝ) (he : ∀ ω r i, e ω r i = h ω i + ε ω r i)
    (hu : ∀ ω r i, u ω r i = e ω r i - (∑ s, e ω s i) / R)
    (δ : Fin R → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, δ r i j) (x₁ x₂ N : ℝ)
    (h1 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x₁ * (R - 1) + x₂ * ((1 - 1 / R) * q i j)))
    (h2 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
      = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / R) * q i j) + x₂ * (q i j * (1 - 2 / R + q i j / R ^ 2))))
    (hN : N = ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / R) ^ 2 - x₁ * (q i j * (1 - q i j / R)) - x₂ * (q i j * (1 - q i j / R) ^ 2)))
    (ghat : Ω → ℝ)
    (hghat : ∀ ω, ghat ω = (∑ i, ∑ j with j ≠ i, ((∑ r, δ r i j * u ω r i) * (∑ s, δ s i j * u ω s j)
        - x₁ * ∑ r, u ω r i * u ω r j - x₂ * ∑ r, δ r i j * (u ω r i * u ω r j))) / N) :
    ∫ ω, ghat ω ∂μ = 0 ∧ Var[ghat; μ] = 2 * v ^ 2 / N ∧
    ∀ Q : Fin n → Fin n → Fin R → Fin R → ℝ, (∀ i j r, ∑ s, Q i j r s = 0) → (∀ i j s, ∑ r, Q i j r s = 0) →
      ∑ i, ∑ j with j ≠ i, ∑ r, Q i j r r = 0 → ∑ i, ∑ j with j ≠ i, ∑ r, δ r i j * Q i j r r = 0 →
      ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (δ r i j * δ s i j) = 1 →
      Var[ghat; μ] ≤ Var[fun ω => ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (e ω r i * e ω s j); μ] :=
  DoubleDifference.least_noise μ K R a n hK hR ha f hf ε v hi hε hε0 hεv h e u he hu δ hδ q hq x₁ x₂ N h1 h2 hN ghat hghat

end DoubleDifference
end

section
namespace DoubleDifference

/-- **The ledger of repeated cross-validation.** The setting is that of
`Headline.repeated_folds_read_their_variance`: `n = K b` independent rows, one seed for all
models, a learner that is symmetric in its training rows and square integrable, `R ≥ 2` rounds of
`K` folds in which each two folds of two different rounds have exactly `a = b / K ≥ 2` rows in
common. `e ω r i` is the loss at the held-out row `i` in round `r` and `J ω r i` this loss minus
the risk of the same model. There are four numbers. `D` is the mean square of every `J ω r i`.
`Y` is the covariance of `J ω r i` and `J ω s i` for two rounds `r ≠ s` at one row. `γ` is the
covariance of `J ω r i` and `J ω s j` for two rounds at two rows that both rounds separate. `C`
is the covariance that a single round omits, the same for every round. The variance of `√n` times
the difference between the mean score and the mean risk is
`(D + C) / R + (1 - 1 / R) (Y + n (1 - 1 / K)² γ)`. The average within-fold sample variance
`Dhat` has mean `D`, the average half sample variance `Ghat` of the difference of two rounds over
a common cell has mean `D - Y`, and `|C| ≤ K (D - Y)`.

In the library: `DoubleDifference.repeated_folds_ledger` in `DoubleDifference.HeadlineLedger`. -/
theorem _root_.Headline.repeated_folds_ledger {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (Rhat Rbar Dhat Ghat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ k).val.map ω.1) ζ ∂P) / (R * K))
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i
        - (∑ j with f r j = k ∧ f s j = l, (e ω r j - e ω s j)) / a) ^ 2) / (a - 1) / 2) / (R * (R - 1) * K ^ 2)) :
    ∃ D Y γ C : ℝ, (∀ r i, ∫ ω, J ω r i * J ω r i ∂(Measure.pi fun _ => P).prod ν = D) ∧
    (∀ r s i, r ≠ s → ∫ ω, J ω r i * J ω s i ∂(Measure.pi fun _ => P).prod ν = Y) ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j → ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν = γ) ∧
    (∀ r, (∑ i, ∑ j with f r j ≠ f r i, ∫ ω, J ω r i * J ω r j ∂(Measure.pi fun _ => P).prod ν) / n = C) ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν] = (D + C) / R + (1 - 1 / R) * (Y + n * (1 - 1 / K) ^ 2 * γ) ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod ν = D ∧ ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν = D - Y ∧ |C| ≤ K * (D - Y) :=
  DoubleDifference.repeated_folds_ledger P ν K R a b n L hK hR ha hb hn hL loss hmeas hsq f hf e J he hJ Rhat Rbar Dhat Ghat hRhat hRbar hDhat hGhat

end DoubleDifference
end

section
namespace DoubleDifference

/-- **Two rounds of cross-validation read their own variance.** The `n = K b` rows `ω.1` are
independent with law `P`, all models use one seed `ω.2`, and the learner `loss u S z` is
symmetric in its training rows `S` and square integrable at training size `L = (K - 1) b`.
`K`-fold cross-validation is run twice with the folds `f` and `f'`, fixed in advance, such that
each fold of the first run and each fold of the second run have exactly `a = b / K ≥ 2` rows in
common. `e`, `e'` are the losses at the held-out rows, `J`, `J'` these losses minus the risks of
the same models, and `d = e - e'`. Four averages of the products `d ω i * d ω j` are taken over
the ordered pairs `i ≠ j`: `A₁₁` over the pairs that both runs separate, `A₁₀` and `A₀₁` over the
pairs that only the first or only the second run separates, `A₀₀` over the pairs that no run
separates. Then minus one half of the double difference, `ghat = -(A₁₁ - A₁₀ - A₀₁ + A₀₀) / 2`,
is exactly unbiased for the covariance of `J ω i` and `J' ω j` for two rows that both runs
separate. `Dhat` is the average within-fold sample variance, `Ghat` half the average sample
variance of `d` over the `K²` cells, and `C` the covariance that the first run omits. The mean of
`Vhat = Dhat + (K - 1) / 2 Ghat + n (1 - 1 / K)² / 2 ghat` is the variance of `√n` times the
difference between the mean score of both runs and the mean risk of all `2 K` models, plus
`(K E Ghat - C) / 2`, and this excess is nonnegative. No stability is assumed and the sample size
is arbitrary.

In the library: `DoubleDifference.two_rounds_read_their_variance` in `DoubleDifference.HeadlineTwoRounds`. -/
theorem _root_.Headline.two_rounds_read_their_variance {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K a b n L : ℕ) (hK : 2 ≤ K) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f f' : Fin n → Fin K) (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a)
    (e e' J J' d : (Fin n → Z) × 𝒰 → Fin n → ℝ)
    (he : ∀ ω i, e ω i = loss ω.2 ((univ.filter fun j => f j ≠ f i).val.map ω.1) (ω.1 i))
    (he' : ∀ ω i, e' ω i = loss ω.2 ((univ.filter fun j => f' j ≠ f' i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω i, J ω i = e ω i - ∫ ζ, loss ω.2 ((univ.filter fun j => f j ≠ f i).val.map ω.1) ζ ∂P)
    (hJ' : ∀ ω i, J' ω i = e' ω i - ∫ ζ, loss ω.2 ((univ.filter fun j => f' j ≠ f' i).val.map ω.1) ζ ∂P)
    (hd : ∀ ω i, d ω i = e ω i - e' ω i)
    (Rhat Rbar A₁₁ A₁₀ A₀₁ A₀₀ ghat Dhat Ghat Vhat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ i, e ω i + ∑ i, e' ω i) / (2 * n))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f j ≠ k).val.map ω.1) ζ ∂P
      + ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f' j ≠ k).val.map ω.1) ζ ∂P) / (2 * K))
    (C : ℝ) (hC : C = (∑ i, ∑ j with f j ≠ f i, ∫ ω, J ω i * J ω j ∂(Measure.pi fun _ => P).prod ν) / n)
    (h₁₁ : ∀ ω, A₁₁ ω = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₁₀ : ∀ ω, A₁₀ ω = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2).card)
    (h₀₁ : ∀ ω, A₀₁ ω = (∑ p : Fin n × Fin n with f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₀₀ : ∀ ω, A₀₀ ω = (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2).card)
    (hghat : ∀ ω, ghat ω = -(A₁₁ ω - A₁₀ ω - A₀₁ ω + A₀₀ ω) / 2)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i with f i = k, (e ω i - (∑ j with f j = k, e ω j) / b) ^ 2) / (b - 1)
      + ∑ k, (∑ i with f' i = k, (e' ω i - (∑ j with f' j = k, e' ω j) / b) ^ 2) / (b - 1)) / (2 * K))
    (hGhat : ∀ ω, Ghat ω = (∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d ω i - (∑ j with f j = k ∧ f' j = l, d ω j) / a) ^ 2) / (a - 1) / 2) / K ^ 2)
    (hVhat : ∀ ω, Vhat ω = Dhat ω + (K - 1) / 2 * Ghat ω + n * (1 - 1 / K) ^ 2 / 2 * ghat ω) :
    Integrable Vhat ((Measure.pi fun _ => P).prod ν) ∧
    (∀ i j, f i ≠ f j → f' i ≠ f' j →
      ∫ ω, J ω i * J' ω j ∂(Measure.pi fun _ => P).prod ν = ∫ ω, ghat ω ∂(Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      + (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / 2 ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / 2 :=
  DoubleDifference.two_rounds_read_their_variance P ν K a b n L hK ha hb hn hL loss hmeas hsq f f' hf e e' J J' d he he' hJ hJ' hd Rhat Rbar A₁₁ A₁₀ A₀₁ A₀₀ ghat Dhat Ghat Vhat hRhat hRbar C hC h₁₁ h₁₀ h₀₁ h₀₀ hghat hDhat hGhat hVhat

end DoubleDifference
end

section
namespace DoubleDifference

/-- **For two rounds the quadratic form is the double difference.** Two rounds of `K` folds are
given such that each fold of the first round and each fold of the second round have exactly
`a ≥ 2` rows in common. `e r i` is any number, the loss at the row `i` in round `r`, and
`d i = e 0 i - e 1 i`. `δ`, `q`, `x₁`, `x₂`, `N` and the left side of the first identity are
those of `Headline.repeated_folds_read_their_variance` for `R = 2`. The four numbers `m₁₁`,
`m₁₀`, `m₀₁`, `m₀₀` count the ordered pairs `i ≠ j` that both rounds, only the first, only the
second, and no round separates, and `A₁₁`, `A₁₀`, `A₀₁`, `A₀₀` are the averages of `d i * d j`
over these pairs. Then the quadratic form is minus one half of the double difference of the four
averages, and `1 / N` is the sum of the reciprocals of the four numbers of pairs; with
`Headline.least_noise` this is the exact noise of the double difference.

In the library: `DoubleDifference.two_rounds_double_difference` in `DoubleDifference.HeadlineSameReading`. -/
theorem _root_.Headline.two_rounds_double_difference (K a n : ℕ) (hK : 2 ≤ K) (ha : 2 ≤ a) (f : Fin 2 → Fin n → Fin K)
    (hf : ∀ k l, (univ.filter fun i => f 0 i = k ∧ f 1 i = l).card = a)
    (e u : Fin 2 → Fin n → ℝ) (hu : ∀ r i, u r i = e r i - (∑ s, e s i) / 2) (d : Fin n → ℝ) (hd : ∀ i, d i = e 0 i - e 1 i)
    (δ : Fin 2 → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, δ r i j) (x₁ x₂ N : ℝ)
    (h1 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / 2) = ∑ i, ∑ j with j ≠ i, (x₁ * (2 - 1) + x₂ * ((1 - 1 / 2) * q i j)))
    (h2 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / 2) ^ 2
      = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / 2) * q i j) + x₂ * (q i j * (1 - 2 / 2 + q i j / 2 ^ 2))))
    (hN : N = ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / 2) ^ 2 - x₁ * (q i j * (1 - q i j / 2)) - x₂ * (q i j * (1 - q i j / 2) ^ 2)))
    (m₁₁ m₁₀ m₀₁ m₀₀ A₁₁ A₁₀ A₀₁ A₀₀ : ℝ)
    (hm₁₁ : m₁₁ = (univ.filter fun p : Fin n × Fin n => f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2).card)
    (hm₁₀ : m₁₀ = (univ.filter fun p : Fin n × Fin n => f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 = f 1 p.2).card)
    (hm₀₁ : m₀₁ = (univ.filter fun p : Fin n × Fin n => f 0 p.1 = f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2).card)
    (hm₀₀ : m₀₀ = (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f 0 p.1 = f 0 p.2 ∧ f 1 p.1 = f 1 p.2).card)
    (h₁₁ : A₁₁ = (∑ p : Fin n × Fin n with f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2, d p.1 * d p.2) / m₁₁)
    (h₁₀ : A₁₀ = (∑ p : Fin n × Fin n with f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 = f 1 p.2, d p.1 * d p.2) / m₁₀)
    (h₀₁ : A₀₁ = (∑ p : Fin n × Fin n with f 0 p.1 = f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2, d p.1 * d p.2) / m₀₁)
    (h₀₀ : A₀₀ = (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f 0 p.1 = f 0 p.2 ∧ f 1 p.1 = f 1 p.2, d p.1 * d p.2) / m₀₀) :
    (∑ i, ∑ j with j ≠ i, ((∑ r, δ r i j * u r i) * (∑ s, δ s i j * u s j)
        - x₁ * ∑ r, u r i * u r j - x₂ * ∑ r, δ r i j * (u r i * u r j))) / N = -(A₁₁ - A₁₀ - A₀₁ + A₀₀) / 2 ∧
    1 / N = 1 / m₁₁ + 1 / m₁₀ + 1 / m₀₁ + 1 / m₀₀ :=
  DoubleDifference.two_rounds_double_difference K a n hK ha f hf e u hu d hd δ hδ q hq x₁ x₂ N h1 h2 hN m₁₁ m₁₀ m₀₁ m₀₀ A₁₁ A₁₀ A₀₁ A₀₀ hm₁₁ hm₁₀ hm₀₁ hm₀₀ h₁₁ h₁₀ h₀₁ h₀₀

end DoubleDifference
end

section
namespace DoubleDifference

/-- **The double difference is read from a two-way table.** Two rounds of `K` folds, `f` and
`f'`, are given such that each fold of the first round and each fold of the second round have
exactly `a ≥ 2` rows in common, and `d i` is any number, the difference of the two losses of the
row `i`. Lay the rows out in the `K × K` table of their two folds, with the cell means `c k l`.
`G` is half the average sample variance within the cells, that is half the mean square within,
and `H` is half the mean square of the interaction: the squares of the cell means minus row mean
minus column mean plus overall mean, times `a`, over `(K - 1)²`. `A₁₁`, `A₁₀`, `A₀₁`, `A₀₀` are
the averages of `d i * d j` over the ordered pairs `i ≠ j` that both rounds, only the first, only
the second, and no round separates. Then `(K - 1)² (G - H)` is `n (1 - 1 / K)²` times minus one
half of the double difference of the four averages. No pairs of rows have to be formed.

In the library: `DoubleDifference.two_way_table_double_difference` in `DoubleDifference.HeadlineTableForm`. -/
theorem _root_.Headline.two_way_table_double_difference (K a n : ℕ) (hK : 2 ≤ K) (ha : 2 ≤ a) (f f' : Fin n → Fin K)
    (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) (d : Fin n → ℝ)
    (c : Fin K → Fin K → ℝ) (hc : ∀ k l, c k l = (∑ i with f i = k ∧ f' i = l, d i) / a) (G H A₁₁ A₁₀ A₀₁ A₀₀ : ℝ)
    (hG : G = (∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d i - c k l) ^ 2) / (a - 1) / 2) / K ^ 2)
    (hH : H = a * (∑ k, ∑ l, (c k l - (∑ l', c k l') / K - (∑ k', c k' l) / K + (∑ k', ∑ l', c k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2)
    (h₁₁ : A₁₁ = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₁₀ : A₁₀ = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2).card)
    (h₀₁ : A₀₁ = (∑ p : Fin n × Fin n with f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₀₀ : A₀₀ = (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2).card) :
    (K - 1) ^ 2 * (G - H) = n * (1 - 1 / K) ^ 2 * (-(A₁₁ - A₁₀ - A₀₁ + A₀₀) / 2) :=
  DoubleDifference.two_way_table_double_difference K a n hK ha f f' hf d c hc G H A₁₁ A₁₀ A₀₁ A₀₀ hG hH h₁₁ h₁₀ h₀₁ h₀₀

end DoubleDifference
end

/-! ## What the corrected t interval of repeated cross-validation reads -/

section
namespace DoubleDifference

/-- **The corrected t interval of repeated cross-validation.** `X ω` is a sample of `n = K b`
independent rows with the law `P`, `U ω` is one seed for all models, the learner is symmetric in
its training rows and square integrable, and almost all its models have the same risk `ϑ`. There
are `R ≥ 1` rounds of `K` folds with `b` rows each. The plan `f ω r i`, the fold of the row `i`
in round `r`, is fixed or random; if it is random, it is independent of the rows and the seed.
`e ω r i` is the loss at the held-out row `i` in round `r` and `J ω r i` this loss minus the risk
of the same model. `x ω r k` is the mean loss of the fold `k` in round `r`, `S2 ω` is the sample
variance of all `R K` fold means, and `Vhat ω = n (1 / (R K) + 1 / (K - 1)) S2 ω` is the variance
estimate of the corrected t interval. There are three numbers. `D` is the mean square of every
`J ω r i`. `C` is the covariance between different folds that a single round omits, the same for
every round. `W` is `n` times the mean of the sample variance of the `R` round means. The
variance of `√n` times the difference between the mean score and the mean risk is
`D + C - (1 - 1 / R) W`. The estimate has mean
`(R K + K - 1) (R ((K - 1) D - C) + (R - 1) W) / (R (K - 1) (R K - 1))`. This mean is at least
the variance if and only if `C ≤ (K - 1) / (R K) D + (1 - 1 / R) W`.

In the library: `DoubleDifference.corrected_t_any_plan` in `DoubleDifference.HeadlineCorrectedT`. -/
theorem _root_.Headline.corrected_t_any_plan {Ω Z 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R b n L : ℕ) (hK : 2 ≤ K) (hR : 1 ≤ R) (hb : 1 ≤ b) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ϑ : ℝ) (hrisk : ∀ᵐ q ∂ν.prod (Measure.pi fun _ : Fin L => P), ∫ ζ, loss q.1 (univ.val.map q.2) ζ ∂P = ϑ)
    (X : Ω → Fin n → Z) (U : Ω → 𝒰) (hXU : MeasurePreserving (fun ω => (X ω, U ω)) μ ((Measure.pi fun _ => P).prod ν))
    (f : Ω → Fin R → Fin n → Fin K) (hfm : Measurable f) (hfi : IndepFun (fun ω => (X ω, U ω)) f μ)
    (hf : ∀ ω r k, (univ.filter fun i => f ω r i = k).card = b)
    (e J : Ω → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss (U ω) ((univ.filter fun j => f ω r j ≠ f ω r i).val.map (X ω)) (X ω i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss (U ω) ((univ.filter fun j => f ω r j ≠ f ω r i).val.map (X ω)) ζ ∂P)
    (Rhat Rbar : Ω → ℝ) (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss (U ω) ((univ.filter fun j => f ω r j ≠ k).val.map (X ω)) ζ ∂P) / (R * K))
    (x : Ω → Fin R → Fin K → ℝ) (hx : ∀ ω r k, x ω r k = (∑ i with f ω r i = k, e ω r i) / b)
    (S2 Vhat : Ω → ℝ) (hS2 : ∀ ω, S2 ω = (∑ r, ∑ k, (x ω r k - (∑ s, ∑ l, x ω s l) / (R * K)) ^ 2) / (R * K - 1))
    (hVhat : ∀ ω, Vhat ω = n * (1 / (R * K) + 1 / (K - 1)) * S2 ω)
    (W : ℝ) (hW : W = n * ∫ ω, (∑ r, ((∑ k, x ω r k) / K - (∑ s, ∑ l, x ω s l) / (R * K)) ^ 2) / (R - 1) ∂μ) :
    ∃ D C : ℝ, (∀ r i, ∫ ω, J ω r i * J ω r i ∂μ = D) ∧
    (∀ r, (∑ i, ∑ j, ∫ ω, (if f ω r j ≠ f ω r i then J ω r i * J ω r j else 0) ∂μ) / n = C) ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] = D + C - (1 - 1 / R) * W ∧ Integrable Vhat μ ∧
    ∫ ω, Vhat ω ∂μ = (R * K + K - 1) * (R * ((K - 1) * D - C) + (R - 1) * W) / (R * (K - 1) * (R * K - 1)) ∧
    (Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, Vhat ω ∂μ ↔ C ≤ (K - 1) / (R * K) * D + (1 - 1 / R) * W) :=
  DoubleDifference.corrected_t_any_plan μ P ν K R b n L hK hR hb hn hL loss hmeas hsq ϑ hrisk X U hXU f hfm hfi hf e J he hJ Rhat Rbar hRhat hRbar x hx S2 Vhat hS2 hVhat W hW

end DoubleDifference
end

/-! ## What the loss table alone says about the variance -/

section
namespace PriceOfTable

/-- **Without another fit every variance estimate has to be widened by `1 + μ`.** `K ≥ 2` folds
of `b ≥ 1` rows; `μ` is the greatest of the numbers `k C((K-2)b, k-1) / C((K-1)b-1, k-1)`,
`1 ≤ k ≤ (K-1)b`. For all `η > 0` there are a space of rows and a learner without randomness,
symmetric in its training rows, such that for every `D₀ > 0` there are two laws `P₀` and `P₁` of
a row with the following properties. `e x p` is the loss at the row `p` of the model that is
trained without the fold of `p`, `risk P x k` the risk of the model of fold `k`, `J` the loss
minus this risk, `D` the mean of `J²` and `C` the sum of the covariances of `J` over pairs of
rows in different folds, divided by `K b`. All of these are square integrable (integrable for the
risks); `D = D₀` for both laws; `C = 0` for `P₀`, so that the true variance `K b E(Rhat - Rbar)²`
is `D₀` there. Every event of the loss table has almost the same probability under both laws: the
ratio is at most `1 + η` in both directions. Let `V ≥ 0` be any measurable variance estimate that
reads the loss table and an independent random number. If `V` is not too small in the mean for
`P₁`, then its mean for `P₀` is at least `(1 + μ - η) D₀`; the premise contains that the mean for
`P₁` is finite. For `b ≥ 2` the within-fold estimate times `1 + μ` is never too small in the mean
(`Headline.widened_estimate_never_short`), so `1 + μ` is the smallest factor.

In the library: `PriceOfTable.nonneg_estimate_must_widen` in `PriceLean.HeadlineAnyEstimate`. -/
theorem _root_.Headline.nonneg_estimate_must_widen (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (η : ℝ) (hη : 0 < η) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (loss : Multiset Z → Z → ℝ),
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rhat : (Fin K × Fin b → Z) → ℝ)
      (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ) (D C : Measure Z → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) →
      (∀ x, Rhat x = (∑ p, e x p) / (K * b)) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
      (∀ P, D P = (∑ p, ∫ x, J P x p ^ 2 ∂Measure.pi fun _ => P) / (K * b)) →
      (∀ P, C P = (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J P x p * J P x q ∂Measure.pi fun _ => P) / (K * b)) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ P, P = P₀ ∨ P = P₁ →
        (∀ x k, Integrable (fun z => loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z) P) ∧
        (∀ p, MemLp (fun x => e x p) 2 (Measure.pi fun _ => P)) ∧ (∀ p, MemLp (fun x => J P x p) 2 (Measure.pi fun _ => P)) ∧
        (∀ k, Integrable (fun x => risk P x k) (Measure.pi fun _ => P)) ∧ Measurable (Rbar P) ∧ D P = D₀) ∧
      C P₀ = 0 ∧ K * b * ∫ x, (Rhat x - Rbar P₀ x) ^ 2 ∂(Measure.pi fun _ => P₀) = D₀ ∧
      (∀ S, MeasurableSet S →
        ((Measure.pi fun _ => P₁).map e).real S ≤ (1 + η) * ((Measure.pi fun _ => P₀).map e).real S ∧
        ((Measure.pi fun _ => P₀).map e).real S ≤ (1 + η) * ((Measure.pi fun _ => P₁).map e).real S) ∧
      ∀ (𝒰 : Type*) [MeasurableSpace 𝒰] (ρ : Measure 𝒰) [IsProbabilityMeasure ρ] (V : (Fin K × Fin b → ℝ) × 𝒰 → ℝ),
        Measurable V → (∀ t, 0 ≤ V t) →
        K * b * ∫ x, (Rhat x - Rbar P₁ x) ^ 2 ∂(Measure.pi fun _ => P₁) ≤ ∫ q, V (e q.1, q.2) ∂(Measure.pi fun _ => P₁).prod ρ →
        (1 + μ - η) * D₀ ≤ ∫ q, V (e q.1, q.2) ∂(Measure.pi fun _ => P₀).prod ρ :=
  PriceOfTable.nonneg_estimate_must_widen K b hK hb η hη μ hμ

end PriceOfTable
end

section
namespace PriceOfTable

/-- **Without another fit a variance estimate has to be widened by `1 + μ`, also if it is
unbounded.** `K ≥ 2` folds of `b ≥ 1` rows, `μ` as in `Headline.nonneg_estimate_must_widen`,
`η > 0`. There is one learner, symmetric in its training rows, whose `K` fits share one seed,
such that for every `D₀ > 0` there are two laws `P₀` and `P₁` of a row with the following
properties. Under both laws the loss minus the risk of the same model has the second moment `D₀`,
and `K b E(Rhat - Rbar)²` is `D₀` for `P₀`. Let `V` be any measurable real function of the loss
table and of independent randomness; it does not read the seed, and no bound on `V` is assumed.
If `V` is not too small in the mean for `P₁`, then its mean for `P₀` is at least
`(1 + μ - η) D₀`. For `b ≥ 2` the within-fold estimate times `1 + μ` is never too small in the
mean (`Headline.widened_estimate_never_short`), so `1 + μ` is the smallest factor.

In the library: `PriceOfTable.table_estimate_must_widen_unbounded` in `PriceLean.HeadlineSameTable`. -/
theorem _root_.Headline.table_estimate_must_widen_unbounded (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (η : ℝ) (hη : 0 < η) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) :
    ∃ (Z 𝒰 : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (loss : 𝒰 → Multiset Z → Z → ℝ),
    IsProbabilityMeasure ν ∧
    ∀ (e : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ) (law : Measure Z → Measure ((Fin K × Fin b → Z) × 𝒰))
      (risk : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K → ℝ) (J : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
      (Rhat : (Fin K × Fin b → Z) × 𝒰 → ℝ) (Rbar : Measure Z → (Fin K × Fin b → Z) × 𝒰 → ℝ),
      (∀ ω p, e ω p = loss ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)) →
      (∀ P, law P = (Measure.pi fun _ => P).prod ν) →
      (∀ P ω k, risk P ω k = ∫ z, loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) z ∂P) →
      (∀ P ω p, J P ω p = e ω p - risk P ω p.1) →
      (∀ ω, Rhat ω = (∑ p, e ω p) / (K * b)) → (∀ P ω, Rbar P ω = (∑ k, risk P ω k) / K) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ P, P = P₀ ∨ P = P₁ → ∀ p, MemLp (fun ω => J P ω p) 2 (law P) ∧ ∫ ω, J P ω p ^ 2 ∂law P = D₀) ∧
      K * b * ∫ ω, (Rhat ω - Rbar P₀ ω) ^ 2 ∂law P₀ = D₀ ∧
      ∀ (𝒱 : Type*) [MeasurableSpace 𝒱] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (V : (Fin K × Fin b → ℝ) × 𝒱 → ℝ), Measurable V →
        K * b * ∫ ω, (Rhat ω - Rbar P₁ ω) ^ 2 ∂law P₁ ≤ ∫ q, V (e q.1, q.2) ∂(law P₁).prod ρ →
        (1 + μ - η) * D₀ ≤ ∫ q, V (e q.1, q.2) ∂(law P₀).prod ρ :=
  PriceOfTable.table_estimate_must_widen_unbounded K b hK hb η hη μ hμ

end PriceOfTable
end

section
namespace PriceOfTable

/-- **The factor `1 + μ` is always enough.** `K ≥ 2` folds of `b ≥ 2` rows, any law `P` of a row,
any learner that is symmetric in its training rows, square integrable, with one seed `u` that all
fits share (a constant seed gives a learner without randomness). `e ω p` is the loss at the row
`p` of the model that is trained without the fold of `p`, `Rhat` the mean of all these losses,
`Rbar` the mean risk of the `K` models and `Dhat` the average of the `K` sample variances inside
the folds. `μ` is the number of `Headline.nonneg_estimate_must_widen`. Then
`K b E(Rhat - Rbar)² ≤ E[(1 + μ) Dhat]`.

In the library: `PriceOfTable.widened_estimate_never_short` in `PriceLean.HeadlineTable`. -/
theorem _root_.Headline.widened_estimate_never_short {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K b L : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (e : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat : (Fin K × Fin b → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K) :
    Integrable Dhat ((Measure.pi fun _ => P).prod ν) ∧
    K * b * ∫ ω, (Rhat ω - Rbar ω) ^ 2 ∂(Measure.pi fun _ => P).prod ν ≤ ∫ ω, (1 + μ) * Dhat ω ∂(Measure.pi fun _ => P).prod ν :=
  PriceOfTable.widened_estimate_never_short P ν K b L hK hb hL μ hμ loss hmeas hsq e he Rhat Rbar Dhat hRhat hRbar hDhat

end PriceOfTable
end

section
namespace PriceOfTable

/-- **The law of the loss table does not determine the omitted covariance, for any fold size.**
`K ≥ 2` folds have `b ≥ 1` rows each, and `μ` is the greatest of the numbers
`k C((K-2)b, k-1) / C((K-1)b-1, k-1)`, `1 ≤ k ≤ (K-1)b`. Take any two numbers `c 0` and `c 1`
strictly between `-1` and `μ`. There is one learner, symmetric in its training rows, whose `K`
fits share one seed `u` with law `ν`, such that for every `D₀ > 0` there are two laws `P 0` and
`P 1` of a row with the following properties. `e ω p` is the loss at the row `p` of the model
that is trained without the fold of `p`, `risk P ω k` the risk of the model of fold `k`, and `J`
the loss minus this risk. The two loss tables have exactly the same law. Under both laws every
`J p` has the second moment `D₀`. The omitted covariance, the sum of the covariances of `J` over
pairs of rows in different folds divided by the number of rows, is `c 0 D₀` for `P 0` and
`c 1 D₀` for `P 1`. So `K b E(Rhat - Rbar)²` is `(1 + c 0) D₀` for `P 0` and `(1 + c 1) D₀` for
`P 1`. All losses are square integrable.

In the library: `PriceOfTable.same_table_any_covariance` in `PriceLean.HeadlineSameTable`. -/
theorem _root_.Headline.same_table_any_covariance (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) (c : Fin 2 → ℝ) (hc : ∀ m, -1 < c m ∧ c m < μ) :
    ∃ (Z 𝒰 : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (loss : 𝒰 → Multiset Z → Z → ℝ),
    IsProbabilityMeasure ν ∧
    ∀ (e : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ) (law : Measure Z → Measure ((Fin K × Fin b → Z) × 𝒰))
      (risk : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K → ℝ) (J : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
      (Rhat : (Fin K × Fin b → Z) × 𝒰 → ℝ) (Rbar : Measure Z → (Fin K × Fin b → Z) × 𝒰 → ℝ),
      (∀ ω p, e ω p = loss ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)) →
      (∀ P, law P = (Measure.pi fun _ => P).prod ν) →
      (∀ P ω k, risk P ω k = ∫ z, loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) z ∂P) →
      (∀ P ω p, J P ω p = e ω p - risk P ω p.1) →
      (∀ ω, Rhat ω = (∑ p, e ω p) / (K * b)) → (∀ P ω, Rbar P ω = (∑ k, risk P ω k) / K) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P : Fin 2 → Measure Z, (∀ m, IsProbabilityMeasure (P m)) ∧
      (law (P 0)).map e = (law (P 1)).map e ∧ ∀ m,
        (∀ (ω : (Fin K × Fin b → Z) × 𝒰) (k : Fin K),
          Integrable (fun z => loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) z) (P m)) ∧
        (∀ p, MemLp (fun ω => e ω p) 2 (law (P m))) ∧ (∀ p, MemLp (fun ω => J (P m) ω p) 2 (law (P m))) ∧
        (∀ p, ∫ ω, J (P m) ω p ^ 2 ∂law (P m) = D₀) ∧
        (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J (P m) ω p * J (P m) ω q ∂law (P m)) / (K * b) = c m * D₀ ∧
        K * b * ∫ ω, (Rhat ω - Rbar (P m) ω) ^ 2 ∂law (P m) = (1 + c m) * D₀ :=
  PriceOfTable.same_table_any_covariance K b hK hb μ hμ c hc

end PriceOfTable
end

section
namespace PriceOfTable

/-- **One learner without randomness, one law of the loss table, and every omitted covariance
strictly between `-D₀` and `D₀`.** For all numbers `K ≥ 2` of folds and `b ≥ 1` of rows in a
fold, every `c₁ < 1` and `D₀ > 0` there are a space of rows, a learner without randomness,
symmetric in its training rows, and laws `P c` of a row, one for every `c` with `|c| ≤ c₁`, with
the following properties. `e x p` is the loss at the row `p` of the model that is trained without
the fold of `p`, `risk P x k` the risk of the model of fold `k` and `J` the loss minus this risk.
The loss table has the same law `T` for all `c`. Every `J p` has the second moment `D₀` for all
`c`. The omitted covariance, the sum of the covariances of `J` over pairs of rows in different
folds divided by `K b`, is `c D₀`, and the true variance `K b E(Rhat - Rbar)²` is `(1 + c) D₀`.
So the true variance can be any number above `0` and below `2 D₀`, and everything that is
computed from the loss table and independent randomness has the same law for all of them. For
`K = 2` these are all possible values but for the two ends. For `K ≥ 3` the omitted covariance
can also be greater than `D₀`, and those values are not covered here;
`Headline.same_table_any_covariance` covers them for fits that share a seed.

In the library: `PriceOfTable.same_table_no_seed` in `PriceLean.HeadlineNoSeed`. -/
theorem _root_.Headline.same_table_no_seed (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (c₁ D₀ : ℝ) (hc₁ : c₁ < 1) (hD₀ : 0 < D₀) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (loss : Multiset Z → Z → ℝ) (T : Measure (Fin K × Fin b → ℝ)) (P : ℝ → Measure Z),
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rhat : (Fin K × Fin b → Z) → ℝ)
      (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) →
      (∀ x, Rhat x = (∑ p, e x p) / (K * b)) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
    Measurable e ∧ ∀ c, |c| ≤ c₁ →
      IsProbabilityMeasure (P c) ∧ (Measure.pi fun _ => P c).map e = T ∧
      (∀ (x : Fin K × Fin b → Z) (k : Fin K), Integrable (fun z => loss ((univ.filter fun q => q.1 ≠ k).val.map x) z) (P c)) ∧
      (∀ p, MemLp (fun x => e x p) 2 (Measure.pi fun _ => P c)) ∧ (∀ p, MemLp (fun x => J (P c) x p) 2 (Measure.pi fun _ => P c)) ∧
      (∀ p, ∫ x, J (P c) x p ^ 2 ∂(Measure.pi fun _ => P c) = D₀) ∧
      (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J (P c) x p * J (P c) x q ∂(Measure.pi fun _ => P c)) / (K * b) = c * D₀ ∧
      K * b * ∫ x, (Rhat x - Rbar (P c) x) ^ 2 ∂(Measure.pi fun _ => P c) = (1 + c) * D₀ :=
  PriceOfTable.same_table_no_seed K b hK hb c₁ D₀ hc₁ hD₀

end PriceOfTable
end

section
namespace PriceOfTable

/-- **For leave-one-out the law of the loss table says nothing about the omitted covariance.**
There are `K ≥ 2` rows, and every row is a fold. A row is a vector `z` of five numbers. The
learner has no randomness and is symmetric in its training rows: the loss at `z` is
`z 0 + ∑ w 1 + z 2 (∏ w 2) (z 3 + ∑ w 4)`, where the sums and the product are over the training
rows `w`. `e x k` is the loss at the row `k` of the model that is trained on the other rows,
`risk P x k` the risk of this model and `J` the loss minus the risk. Let `c₀ > -1` and `D₀ > 0`.
There are laws `P c` of a row, one for every `c` between `c₀` and `K - 1`, with the following
properties. The loss table has the same law `T` for all `c`. Every `J k` has the second moment
`D₀` for all `c`. The omitted covariance, the sum of the covariances of `J` over pairs of
different rows divided by `K`, is `c D₀`, and the true variance `K E(Rhat - Rbar)²` is
`(1 + c) D₀`. So the true variance can be any number above `0` and up to `K D₀`, its greatest
possible value, and nothing that is computed from the loss table and independent randomness has
another law.

In the library: `PriceOfTable.leave_one_out_same_table` in `PriceLean.HeadlineLeaveOneOut`. -/
theorem _root_.Headline.leave_one_out_same_table (K : ℕ) (hK : 2 ≤ K) (loss : Multiset (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hloss : ∀ S z, loss S z = z 0 + (S.map fun w => w 1).sum + z 2 * (S.map fun w => w 2).prod * (z 3 + (S.map fun w => w 4).sum))
    (e : (Fin K → Fin 5 → ℝ) → Fin K → ℝ) (he : ∀ x k, e x k = loss ((univ.filter fun j => j ≠ k).val.map x) (x k))
    (risk : Measure (Fin 5 → ℝ) → (Fin K → Fin 5 → ℝ) → Fin K → ℝ)
    (hrisk : ∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun j => j ≠ k).val.map x) z ∂P)
    (J : Measure (Fin 5 → ℝ) → (Fin K → Fin 5 → ℝ) → Fin K → ℝ) (hJ : ∀ P x k, J P x k = e x k - risk P x k)
    (c₀ D₀ : ℝ) (hc₀ : -1 < c₀) (hD₀ : 0 < D₀) :
    Measurable e ∧ ∃ (T : Measure (Fin K → ℝ)) (P : ℝ → Measure (Fin 5 → ℝ)), ∀ c, c₀ ≤ c → c ≤ K - 1 →
      IsProbabilityMeasure (P c) ∧ (Measure.pi fun _ => P c).map e = T ∧
      (∀ (x : Fin K → Fin 5 → ℝ) (k : Fin K), Integrable (fun z => loss ((univ.filter fun j => j ≠ k).val.map x) z) (P c)) ∧
      (∀ k, MemLp (fun x => e x k) 2 (Measure.pi fun _ => P c)) ∧ (∀ k, MemLp (fun x => J (P c) x k) 2 (Measure.pi fun _ => P c)) ∧
      (∀ k, ∫ x, J (P c) x k ^ 2 ∂(Measure.pi fun _ => P c) = D₀) ∧
      (∑ k, ∑ l with l ≠ k, ∫ x, J (P c) x k * J (P c) x l ∂(Measure.pi fun _ => P c)) / K = c * D₀ ∧
      K * ∫ x, ((∑ k, e x k) / K - (∑ k, risk (P c) x k) / K) ^ 2 ∂(Measure.pi fun _ => P c) = (1 + c) * D₀ :=
  PriceOfTable.leave_one_out_same_table K hK loss hloss e he risk hrisk J hJ c₀ D₀ hc₀ hD₀

end PriceOfTable
end

section
namespace PriceOfTable

/-- **Two populations with one law of the table of zero-one losses and different omitted
covariances.** For all numbers `K ≥ 2` of folds and `b ≥ 1` of rows in a fold there are a finite
space of rows, a learner without randomness, symmetric in its training rows, whose losses are `0`
or `1`, and two laws `P₀` and `P₁` of a row with the following properties. `e x p` is the loss at
the row `p` of the model that is trained without the fold of `p`, `risk P x k` the risk of the
model of fold `k`, `J` the loss minus this risk, `D` the mean of `J²` and `C` the sum of the
covariances of `J` over pairs of rows in different folds, divided by `K b`. The loss tables of
`P₀` and `P₁` have exactly the same law, and `D` is the same and at most `1 / 4`. But `C`, and
with it the true variance `K b E(Rhat - Rbar)²`, is greater for `P₁` by at least
`(K - 1) / (22 K²)`, whatever the fold size `b` is.

In the library: `PriceOfTable.zero_one_same_table` in `PriceLean.HeadlineZeroOne`. -/
theorem _root_.Headline.zero_one_same_table (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∃ (Z : Type) (_ : Finite Z) (_ : MeasurableSpace Z) (_ : DiscreteMeasurableSpace Z) (loss : Multiset Z → Z → ℝ) (P₀ P₁ : Measure Z),
    IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ (∀ S z, loss S z = 0 ∨ loss S z = 1) ∧
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rhat : (Fin K × Fin b → Z) → ℝ)
      (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ) (D C : Measure Z → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) →
      (∀ x, Rhat x = (∑ p, e x p) / (K * b)) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
      (∀ P, D P = (∑ p, ∫ x, J P x p ^ 2 ∂Measure.pi fun _ => P) / (K * b)) →
      (∀ P, C P = (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J P x p * J P x q ∂Measure.pi fun _ => P) / (K * b)) →
    Measurable e ∧ (Measure.pi fun _ => P₀).map e = (Measure.pi fun _ => P₁).map e ∧ D P₀ = D P₁ ∧ D P₀ ≤ 1 / 4 ∧
      C P₀ + (K - 1) / (22 * K ^ 2) ≤ C P₁ ∧
      K * b * ∫ x, (Rhat x - Rbar P₀ x) ^ 2 ∂(Measure.pi fun _ => P₀) + (K - 1) / (22 * K ^ 2)
        ≤ K * b * ∫ x, (Rhat x - Rbar P₁ x) ^ 2 ∂(Measure.pi fun _ => P₁) :=
  PriceOfTable.zero_one_same_table K b hK hb

end PriceOfTable
end

section
namespace PriceOfTable

/-- **Two learners with one and the same law of the loss table.** Leave-one-out on `K ≥ 2` rows.
A row is a pair `z = (a, s)` of two independent fair signs; the seed `u` is another independent
fair sign, shared by all fits. Learner `0` has the loss `a + s · ∏ s_j`, the product over its
training rows; learner `1` has the loss `a + u`. Both are symmetric in their training rows.
`e m ω k` is the loss of learner `m` at the row `k` of its model trained on the other rows, `r`
the risk of this model, `J = e - r`. The laws of the two loss tables are equal, so everything
that is computed from the table, with or without further independent random numbers, has the same
law for both. The true variance `K Var(mean of e - mean of r)` is `K + 1` for learner `0` and `1`
for learner `1`; the covariance between the folds, `C = K⁻¹ ∑_{k ≠ l} E J_k J_l`, is `K - 1` and
`0`; the mean of `J²` is `2` and `1`.

In the library: `PriceOfTable.same_table_different_variance` in `PriceLean.HeadlineTable`. -/
theorem _root_.Headline.same_table_different_variance (K : ℕ) (hK : 2 ≤ K) (coin : Measure ℝ)
    (hcoin : coin = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1))
    (law : Measure ((Fin K → ℝ × ℝ) × ℝ)) (hlaw : law = (Measure.pi fun _ => coin.prod coin).prod coin)
    (loss : Fin 2 → ℝ → Multiset (ℝ × ℝ) → ℝ × ℝ → ℝ)
    (h0 : ∀ u S z, loss 0 u S z = z.1 + z.2 * (S.map Prod.snd).prod) (h1 : ∀ u S z, loss 1 u S z = z.1 + u)
    (e r J : Fin 2 → (Fin K → ℝ × ℝ) × ℝ → Fin K → ℝ)
    (he : ∀ m ω k, e m ω k = loss m ω.2 ((univ.filter fun j => j ≠ k).val.map ω.1) (ω.1 k))
    (hr : ∀ m ω k, r m ω k = ∫ ζ, loss m ω.2 ((univ.filter fun j => j ≠ k).val.map ω.1) ζ ∂coin.prod coin)
    (hJ : ∀ m ω k, J m ω k = e m ω k - r m ω k) :
    IsProbabilityMeasure law ∧ (∀ m, Measurable (e m)) ∧ law.map (e 0) = law.map (e 1) ∧
    (∀ (𝒱 𝒲 : Type*) [MeasurableSpace 𝒱] [MeasurableSpace 𝒲] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (V : (Fin K → ℝ) × 𝒱 → 𝒲),
      Measurable V → (law.prod ρ).map (fun q => V (e 0 q.1, q.2)) = (law.prod ρ).map (fun q => V (e 1 q.1, q.2))) ∧
    K * Var[fun ω => (∑ k, e 0 ω k) / K - (∑ k, r 0 ω k) / K; law] = K + 1 ∧
    K * Var[fun ω => (∑ k, e 1 ω k) / K - (∑ k, r 1 ω k) / K; law] = 1 ∧
    (∑ k, ∑ l with l ≠ k, ∫ ω, J 0 ω k * J 0 ω l ∂law) / K = K - 1 ∧
    (∑ k, ∑ l with l ≠ k, ∫ ω, J 1 ω k * J 1 ω l ∂law) / K = 0 ∧
    (∑ k, ∫ ω, J 0 ω k ^ 2 ∂law) / K = 2 ∧ (∑ k, ∫ ω, J 1 ω k ^ 2 ∂law) / K = 1 :=
  PriceOfTable.same_table_different_variance K hK coin hcoin law hlaw loss h0 h1 e r J he hr hJ

end PriceOfTable
end

section
namespace PriceOfTable

/-- **The omitted covariance cannot be estimated from the loss table.** The setting and the
notation are those of `Headline.nonneg_estimate_must_widen`. For all `ε, δ > 0` there are a space
of rows and a learner, symmetric in its training rows, such that for every `D₀ > 0` there are two
laws of a row with `D = D₀` for both, whose loss tables differ by at most `ε` in total variation,
while the omitted covariances `C` differ by at least `(1 + μ - δ) D₀`. Every estimate of `C` that
reads the loss table and an independent random number is off by at least half of this distance
with probability at least `(1 - ε) / 2` for one of the two laws.

In the library: `PriceOfTable.omitted_covariance_not_estimable` in `PriceLean.HeadlineTable`. -/
theorem _root_.Headline.omitted_covariance_not_estimable (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (loss : Multiset Z → Z → ℝ),
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ) (D C : Measure Z → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
      (∀ P, D P = (∑ p, ∫ x, J P x p ^ 2 ∂Measure.pi fun _ => P) / (K * b)) →
      (∀ P, C P = (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J P x p * J P x q ∂Measure.pi fun _ => P) / (K * b)) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ P, P = P₀ ∨ P = P₁ →
        (∀ x k, Integrable (fun z => loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z) P) ∧
        (∀ p, MemLp (fun x => e x p) 2 (Measure.pi fun _ => P)) ∧ (∀ p, MemLp (fun x => J P x p) 2 (Measure.pi fun _ => P)) ∧
        (∀ k, Integrable (fun x => risk P x k) (Measure.pi fun _ => P)) ∧ Measurable (Rbar P) ∧ D P = D₀) ∧
      (∀ S, MeasurableSet S → |((Measure.pi fun _ => P₀).map e).real S - ((Measure.pi fun _ => P₁).map e).real S| ≤ ε) ∧
      C P₀ + (1 + μ - δ) * D₀ ≤ C P₁ ∧
      ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ρ : Measure 𝒰), IsProbabilityMeasure ρ →
        ∀ est : (Fin K × Fin b → ℝ) × 𝒰 → ℝ, Measurable est →
          (1 - ε) / 2 ≤ ((Measure.pi fun _ => P₀).prod ρ).real {q | (1 + μ - δ) * D₀ / 2 ≤ |est (e q.1, q.2) - C P₀|} ∨
          (1 - ε) / 2 ≤ ((Measure.pi fun _ => P₁).prod ρ).real {q | (1 + μ - δ) * D₀ / 2 ≤ |est (e q.1, q.2) - C P₁|} :=
  PriceOfTable.omitted_covariance_not_estimable K b hK hb ε δ hε hδ μ hμ

end PriceOfTable
end

/-! ## How much longer an interval from the loss table alone must be -/

section
namespace PriceOfTable

/-- **Without another fit, an interval from the loss table must be longer by the factor
`√(1 + μ)` on some problem.** For every number `K ≥ 2` of folds, every fold size `b ≥ 1`, every
level `α` and every `η > 0` there is one learner without randomness, symmetric in its training
rows, and for every `D > 0` there are two populations `P₀` and `P₁` as follows. For both the
average within-fold variance (`Dn`) is `D`. For `P₀` the cross-fold covariance (`Cn`) is `0`, and
the textbook interval `R̂ ± z_{α/2} √(D/n)` contains `R̄` with probability at least `1 - α - η`.
The laws of the two loss tables differ by at most `η` in total variation (`TVLe`). All integrals
in these quantities exist (`Regular`).

Let a confidence set for `R̄` be computed from the loss table and an independent random number;
it may be any measurable set. If it contains `R̄` with probability at least `1 - α` for `P₁`,
then its mean length for `P₀` is at least `√(1 + μ) - η` times the length of the textbook
interval (`plainWidth`). Here `μ` (`mu K b`) is the number of
`Headline.nonneg_estimate_must_widen`, the greatest possible ratio of the cross-fold covariance
to `D`. The learner is constructed for this purpose; the theorem says nothing about a particular
learner.

In the library: `PriceOfTable.price_constant` in `PriceLean.Final`. -/
theorem _root_.Headline.price_constant {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := K) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧
        Dn K b ℓ P₀ = D ∧ Dn K b ℓ P₁ = D ∧ Cn K b ℓ P₀ = 0 ∧
        TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η ∧
        1 - α - η ≤ (sampleLaw K b P₀).real
          {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ plainWidth ((K : ℝ) * b) α D / 2} ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b ℓ P₁ ν C →
            ENNReal.ofReal ((√(1 + mu K b) - η) * plainWidth ((K : ℝ) * b) α D)
              ≤ meanWidth K b ℓ P₀ ν C :=
  PriceOfTable.price_constant hK hb hα hα1 hη

end PriceOfTable
end

section
namespace PriceOfTable

/-- **Five folds.** The statement of `Headline.price_constant` for `K = 5`: for every fold size
`b ≥ 1` the mean length is at least `1.639` times the length of the textbook interval.

In the library: `PriceOfTable.five_fold_price` in `PriceLean.Final`. -/
theorem _root_.Headline.five_fold_price {b : ℕ} (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := 5) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular 5 b ℓ P₀ ∧ Regular 5 b ℓ P₁ ∧
        Dn 5 b ℓ P₀ = D ∧ Dn 5 b ℓ P₁ = D ∧ Cn 5 b ℓ P₀ = 0 ∧
        TVLe (tableLaw 5 b ℓ P₀) (tableLaw 5 b ℓ P₁) η ∧
        1 - α - η ≤ (sampleLaw 5 b P₀).real
          {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ plainWidth (5 * b) α D / 2} ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ C : Set (((Pt 5 b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage 5 b ℓ P₁ ν C →
            ENNReal.ofReal (1.639 * plainWidth (5 * b) α D) ≤ meanWidth 5 b ℓ P₀ ν C :=
  PriceOfTable.five_fold_price hb hα hα1 hη

end PriceOfTable
end

/-! ## Keeping the training run or only the loss table: exact prices -/

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- The main theorem in units of the true width, with one table of constants and one sequence of
pairs of populations `D b`; the true width is `2z_{α/2}√(s²/n)`. (1) Keeping only the loss tables
(all `T+1` along the training path): every measurable confidence set with coverage at least
`1-α-δ` on the hard population has expected length at least `√(1+c) - ε` times the true width on
the easy population. (2) Keeping the training run, without retraining: for large sample sizes the
interval has coverage at least `1-α-ε` on both populations, and its expected width lies between
`1-ε` and `1+ε` times the true width.

In the library: `PolyPrice.headline_true_width` in `PolyPrice.Widen`. -/
theorem _root_.Headline.widths (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
        PathPaysTrue.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
        (1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √((D b hb).s2H / (D b hb).hard.n)))
            ≤ readWidth (D b hb).hard h w all (zq (α / 2)) ∧
          readWidth (D b hb).hard h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).s2H / (D b hb).hard.n)))) ∧
        (1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n)))
            ≤ readWidth (D b hb).easy h w all (zq (α / 2)) ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n))))) :=
  PolyPrice.headline_true_width K T hK hT hα hα1 hε

end PolyPrice
end

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- The main theorem. For every number of folds `K ≥ 2`, number of steps `T ≥ 1`, level `α ∈
(0,1)` and accuracy `ε > 0`, with `c = cKT K T`, there is a table of constants `κ` depending on
these only such that the following four statements hold for one and the same class (gradient
training that satisfies `GDHyp κ`, for all sample sizes, dimensions and laws). (1) Keeping the
training run, without retraining, uniformly on the class: for all instances with true variance at
least `σ²` and all large enough sample sizes (depending on `κ, σ, ρ, η` only), the coverage of
the interval `R̂ ± z_{α/2}√(V̂/n)` is within `η` of `1-α`, and its expected width is at most
`(1+η)·2z_{α/2}√(s²/n)`. (2) Keeping only the loss tables costs the factor `√(1+c)`: for every `b
≥ 2` there are two instances `D b` in the class (one training rule with step size 1, two
populations) such that every measurable confidence set that reads all loss tables along the
training path, possibly with an independent seed, and has coverage at least `1-α-δ` on the hard
population has expected length at least `√(1+c) - ε` times the textbook width on the easy
population. (3) On these two instances, reading the training run costs the factor 1: for large
sample sizes the interval has coverage at least `1-α-ε` on both populations; `V̂` is close to
`1+c` on the hard and to the within-fold variance `D` on the easy population, with mean absolute
error at most `ε`; and the expected width on the easy population is at most `1+ε` times the
textbook width. (4) Statement (2) is not vacuous and its factor cannot be larger: for large
sample sizes there is an interval that reads only the loss table, has coverage at least `1-α` on
both populations and expected width at most `√(1+c) + ε` times the textbook width on the easy
population.

In the library: `PolyPrice.headline` in `PolyPrice.Headline`. -/
theorem _root_.Headline.main (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
          |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
          PathPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          readErr (D b hb).hard h w all (1 + cKT K T) ≤ ENNReal.ofReal ε ∧
          readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) :=
  PolyPrice.headline K T hK hT hα hα1 hε

end PolyPrice
end

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- The loss tables do not separate the two populations; the textbook error bar is accurate on
one of them and too short on the other; covering on both costs the factor `√(1+c)`. For every
number of folds `K ≥ 2`, number of steps `T ≥ 1`, level `α` and accuracy `ε` there are a table of
constants and a sequence of hard pairs `D b` (step size 1) such that the following holds. (1) The
laws of all `T+1` loss tables along the training path differ by at most `ε` between the two
populations (`PathAlike`). (2) For large sample sizes the coverage of the textbook interval `R̂ ±
z_{α/2}√(D̂/n)` is within `ε` of `1-α` on the easy population and within `ε` of `gIn
(z_{α/2}/√(1+c))` on the hard one; the latter number is strictly smaller than `1-α`
(`gIn_short`). (3) Every measurable confidence set that reads these tables and has coverage at
least `1-α-δ` on the hard population has expected length at least `√(1+c) - ε` times the true
width on the easy population.

In the library: `PolyPrice.usual_interval` in `PolyPrice.Usual`. -/
theorem _root_.Headline.textbook_interval (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧ PathAlike.{v} (D b hb) ε ∧
        PathPaysTrue.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
      ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b →
        |usualCover (D b hb).easy α - (1 - α)| ≤ ε ∧
        |usualCover (D b hb).hard α - gIn (zq (α / 2) / √(1 + cKT K T))| ≤ ε :=
  PolyPrice.usual_interval K T hK hT hα hα1 hε

end PolyPrice
end

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- The equation for the price in explicit class notation. The class `ℳ_b(κ)` consists of the
training runs with `GDHyp κ`, one initial value for all folds, full batches (hence symmetric in
the training points) and true variance `s² ≥ 1`. For uniformly asymptotically valid measurable
confidence sets that read only the last loss table, `sup_κ inf limsup_b sup_{ℳ_b(κ)} E
Leb(C)/(2z_{α/2}√(D/n)) = √(1+c)`.

In the library: `PolyPrice.paper_price` in `PolyPrice.Price`. -/
theorem _root_.Headline.exact_price (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (⨆ κ : Tab K T, price κ.1 NetPrice.Sym 1 α (usualW α)) = ENNReal.ofReal √(1 + cKT K T) :=
  PolyPrice.paper_price K T hK hT h0 h1

end PolyPrice
end

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- In units of the true width the price is still at least `√(1+c)`, also when all `T+1` loss
tables are read and the lower limit is taken.

In the library: `PolyPrice.true_price` in `PolyPrice.Price`. -/
theorem _root_.Headline.price_in_true_width (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α σ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (𝒞 : ∀ κ : Const, Inst.{0} κ → Prop) (hlo : ∀ κ I, Steady I → 𝒞 κ I) :
    ENNReal.ofReal √(1 + cKT K T) ≤ ⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (trueW α) :=
  PolyPrice.true_price K T hK hT h0 h1 hσ hσ1 𝒞 hlo

end PolyPrice
end

/-! ## What is kept determines what is paid -/

section
namespace Ladder.Calm
open PriceOfTable hiding sampleLaw
open NetPrice CVNet PolyPrice

/-- The more is kept, the less is paid. For every number of folds `K ≥ 2`, number of steps `T ≥
1`, level `α` and accuracy `ε` there are a table of constants `κ` and, for every sample size, one
pair of populations, hard and easy, for one training procedure (full batches, step size 1) on
which the following holds (`RungsOnPair`). Lengths are in units of the textbook width `2 z_{α/2}
√(D/n)` of the easy population, and `c = cKT K T`. (1) Kept: the held-out losses. A confidence
set that is valid on the hard population has on the easy one at least the average length `√(1+c)
- ε`, and `√(1+c) + ε` is enough. (2) Kept in addition: the final models, evaluated at `m` fresh
inputs. An interval that is valid on both populations has length at most `√(1 + min c ((K-1)/2 ·
A/D))`, where `A` is the mean squared difference of the losses of two final models at a fresh
point. On this pair the length is at most `1 + ε`, also for the version that does not use the
labels of the fresh points (last part of the statement; `see` is what is seen of a data point
without its label). (3) Bought in addition: retraining without a group of points. For every
grouping the missing covariance is exactly an average of products of group effects; with groups
of one point the factor is 1. (4) Kept: the training runs. The factor is 1 and nothing is
retrained. Each of the four readings is also valid, uniformly, for every training problem of the
class of `κ` (`RungsOnClass`). `Ladder.Fresh.ladder_one_class_inputs` gives two such pairs inside
one class, with the same training procedure and the same hard population. On one of them the
final models help as described here. On the other they do not: a confidence set that reads the
loss tables of all steps, the losses of the `K` final models at no more than `Q` labelled fresh
points and an independent seed still needs the factor `√(1+c) - ε`, and so does one that reads
instead, at no more than `Q` unlabelled fresh inputs, the loss of every final model under every
value of the label. Retraining and the training record give `1 + ε` there as well.

In the library: `Ladder.Calm.ladder_strict` in `Ladder.RungsApart`. -/
theorem _root_.Headline.four_rungs (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ RungsOnClass.{u} κ α ∧ ∃ D : ∀ b, 2 ≤ b → Duo κ b,
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ Numbers (D b hb) (cKT K T) ε) ∧
      RungsOnPair.{v} κ α ε (cKT K T) D ∧
      ∃ (𝒳 : ℕ → Type) (see : ∀ b (hb : 2 ≤ b), (D b hb).Z → 𝒳 b),
        (∀ b (hb : 2 ≤ b), ∃ u₀, ∀ᵐ ζ ∂(D b hb).PE, see b hb ζ = u₀) ∧
        ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ m : ℕ, 1 ≤ m → ∀ a : (D b hb).easy.Ω → (Fin m → (D b hb).easy.Z) → ℝ,
          (∀ x w, a x w ≤ labelFreeGap (D b hb).easy.cv (see b hb) x fun i => see b hb (w i)) →
          gapWidth (D b hb).easy a (zq (α / 2)) (cKT K T)
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n))) :=
  Ladder.Calm.ladder_strict K T hK hT hα hα1 hε

end Ladder.Calm
end

/-! ## One training objective withheld -/

section
namespace Secret

/-- **One training objective is withheld: the full price remains.** Every definition is written
out. There are `K ≥ 2` folds of `b` points, `n = K b`. The model of fold `k` is trained on the
points outside fold `k` by `T` full-batch gradient steps of size one from zero; step `t` uses the
training objective `g i t` of the member `i` of a family. A data point is a pair of vectors of
dimension `d = κ(K-1)b`, and the evaluation loss is linear in the parameters. `D` is the
within-fold variance and `s2` the variance of `√n (R̂ - R̄)`, so `s2 - D` is the cross-fold
covariance; `D̂` is the usual estimate of `D`. The record `Rec i x` contains the data with their
folds, the parameters of all `K` models after every step, all evaluation losses, all values of
the training objectives, and all per-example gradients and Hessians of the training objectives
except those of the single step `t₀`. For every `ε > 0` there are two families with these
properties. All training objectives are smooth, and the members differ only in the objective of
step `t₀` and in the unknown mean of the data: at every other step they share one objective. `D`
is within `ε` of `1` on both; `s2 - D` is within `ε` of `0` on the easy family, and `(s2 - D) /
D` is within `ε` of `μ_K` on the hard family. The probability that the textbook interval `R̂ ±
z√(D̂/n)` contains `R̄` is within `ε` of `1 - α` at every member of the easy family; at every
member of the hard family it is within `ε` of `P(|N(0,1)| ≤ z/√(1+μ_K))`, which is less than `1 -
α`. If a measurable set computed from the record and an independent seed contains `R̄` with
probability at least `1 - α - δ` at every member of the hard family, then at some member of the
easy family its expected length is at least `√(1+μ_K) - ε` times the length `2z√(D/n)` of the
textbook interval. The numbers `κ` and `δ > 0` do not depend on `b`.

In the library: `Secret.price_spelled` in `Secret.Spell`. -/
theorem _root_.Headline.hidden_objective (K T t₀ : ℕ) (hK : 2 ≤ K) (h1 : 1 ≤ t₀) (h2 : t₀ < T) (α ε z μ : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hμ : μ = ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2)) :
    ∃ (κ b₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ b ≥ b₀, ∀ d, d = κ * ((K - 1) * b) →
    -- two families; member `i` has the training objectives `g i t` (one for every step `t`) and the unknown mean `u i`
    ∃ (ι : Type) (Easy Hard : Set ι) (g : ι → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ) (u : ι → Fin d → ℝ),
      Easy.Nonempty ∧ Hard.Nonempty ∧
      -- the objectives are smooth, and the members share them at every step other than `t₀`
      (∀ i ∈ Easy ∪ Hard, ∀ t s, ∀ m : ℕ, ContDiff ℝ m (g i t s)) ∧
      (∀ i ∈ Easy ∪ Hard, ∀ j ∈ Easy ∪ Hard, ∀ t, t ≠ t₀ → g i t = g j t) ∧
    ∀ (P : ι → Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (θ : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → EuclideanSpace ℝ (Fin d ⊕ Fin d))
      (e : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
      (R : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℝ)
      (Rhat Rbar Dhat : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ) (D s2 : ι → ℝ)
      (Rec : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) →
        (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))),
      -- a data point is a pair of independent vectors `x ~ N(u, I)` and `x' ~ N(0, I)`
      (∀ i, P i = (Measure.pi fun j => gaussianReal (u i j) 1).prod (Measure.pi fun _ => gaussianReal 0 1)) →
      -- `θ i x k t`: parameters of the model of fold `k` after `t` full-batch gradient steps on the data outside fold `k`
      (∀ i x k, θ i x k 0 = 0) →
      (∀ i x k t, θ i x k (t + 1) = θ i x k t
        - (((K : ℝ) - 1) * b)⁻¹ • ∑ p : Fin K × Fin b with p.1 ≠ k, gradient (g i t (x p)) (θ i x k t)) →
      -- evaluation loss of this model at a data point `s`: inner product of `x` with the second half of the parameters
      (∀ i x k t s, e i x k t s = ∑ j, s.1 j * θ i x k t (Sum.inr j)) →
      -- risk of the model of fold `k`, the cross-validation estimate, and the average of the `K` risks
      (∀ i x k, R i x k = ∫ s, e i x k T s ∂P i) → (∀ i x, Rhat i x = (∑ p, e i x p.1 T (x p)) / ((K : ℝ) * b)) →
      (∀ i x, Rbar i x = (∑ k, R i x k) / K) →
      -- the usual variance estimate: average over the folds of the sample variance of the held-out losses
      (∀ i x, Dhat i x = (∑ k, (∑ j, (e i x k T (x (k, j)) - (∑ l, e i x k T (x (k, l))) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- within-fold variance and total variance
      (∀ i, D i = (∑ k, ∫ x, ∫ s, (e i x k T s - R i x k) ^ 2 ∂P i ∂Measure.pi fun _ : Fin K × Fin b => P i) / K) →
      (∀ i, s2 i = (K : ℝ) * b * ∫ x, (Rhat i x - Rbar i x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P i) →
      -- the record: data with folds, parameters after every step, evaluation losses, values of the training objectives, their
      -- gradients and Hessians at every data point; gradients and Hessians of the step `t₀` are replaced by zero
      (∀ i x, Rec i x = (x, fun k (t : Fin (T + 1)) => θ i x k t, fun k (t : Fin (T + 1)) p => e i x k t (x p),
        fun k (t : Fin T) p => g i t (x p) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) = t₀ then 0 else gradient (g i t (x p)) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) = t₀ then 0 else fderiv ℝ (gradient (g i t (x p))) (θ i x k t))) →
      (∀ i ∈ Easy ∪ Hard, |D i - 1| ≤ ε) ∧ (∀ i ∈ Easy, |s2 i - D i| ≤ ε) ∧ (∀ i ∈ Hard, |(s2 i - D i) / D i - μ| ≤ ε) ∧
      -- the textbook interval `R̂ ± z √(D̂ / n)` has the nominal coverage on the easy family, but not on the hard family
      (∀ i ∈ Easy, |(Measure.pi fun _ : Fin K × Fin b => P i).real
        {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))} - (1 - α)| ≤ ε) ∧
      (∀ i ∈ Hard, |(Measure.pi fun _ : Fin K × Fin b => P i).real {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))}
        - (gaussianReal 0 1).real (Set.Icc (-(z / √(1 + μ))) (z / √(1 + μ)))| ≤ ε) ∧
      -- a set computed from the record and an independent seed that is valid on the hard family is long on the easy family
      ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set ((((Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))) × 𝒰) × ℝ)),
        MeasurableSet S →
        (∀ i ∈ Hard, 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => P i).prod ν).real
          {w | ((Rec i w.1, w.2), Rbar i w.1) ∈ S}) →
        ∃ i ∈ Easy, ENNReal.ofReal ((√(1 + μ) - ε) * (2 * z * √(D i / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((Rec i w.1, w.2), r) ∈ S} ∂((Measure.pi fun _ : Fin K × Fin b => P i).prod ν) :=
  Secret.price_spelled K T t₀ hK h1 h2 α ε z μ hα hα1 hε hz hμ

end Secret
end

section
namespace Secret

/-- **The withheld objective is returned: the intervals are right again.** Every definition is
written out; the setting is the one of `Headline.hidden_objective`. The record `Rec H i x`
contains everything that is computed in the run, except the per-example gradients and Hessians of
the training objectives at the steps in the set `H`. The same two families have both properties;
the textbook interval has the nominal coverage on the easy family and is too short on the hard
one. With `H = {t₀}`, a set computed from the record and an independent seed that contains `R̄`
with probability at least `1 - α - δ` at every member of the hard family has, at some member of
the easy family, an expected length of at least `√(1+μ_K) - ε` times the length `2z√(D/n)` of the
textbook interval. With `H = ∅`, one measurable function `V` of the record and of a choice of `h`
points per fold gives the intervals `R̂ ± z√(V/n)`, for every `h` between `b^τ` and `b^(1-τ)`: at
every member of both families, on average over the choices of the points, their coverage is
within `ε` of `1 - α` and their length divided by the ideal length `2z√(s2/n)` differs from `1`
by at most `ε` in mean absolute value.

In the library: `Secret.returned_spelled` in `Secret.Spell`. -/
theorem _root_.Headline.hidden_objective_returned (K T t₀ : ℕ) (hK : 2 ≤ K) (h1 : 1 ≤ t₀) (h2 : t₀ < T) (α ε τ z μ : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hμ : μ = ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2)) :
    ∃ (κ b₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ b ≥ b₀, ∀ d, d = κ * ((K - 1) * b) →
    -- two families; member `i` has the training objectives `g i t` (one for every step `t`) and the unknown mean `u i`
    ∃ (ι : Type) (Easy Hard : Set ι) (g : ι → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ) (u : ι → Fin d → ℝ),
      Easy.Nonempty ∧ Hard.Nonempty ∧
      -- the objectives are smooth, and the members share them at every step other than `t₀`
      (∀ i ∈ Easy ∪ Hard, ∀ t s, ∀ m : ℕ, ContDiff ℝ m (g i t s)) ∧
      (∀ i ∈ Easy ∪ Hard, ∀ j ∈ Easy ∪ Hard, ∀ t, t ≠ t₀ → g i t = g j t) ∧
    ∀ (P : ι → Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (θ : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → EuclideanSpace ℝ (Fin d ⊕ Fin d))
      (e : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
      (R : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℝ)
      (Rhat Rbar Dhat : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ) (D s2 : ι → ℝ)
      (Rec : Finset ℕ → ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) →
        (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))),
      -- a data point is a pair of independent vectors `x ~ N(u, I)` and `x' ~ N(0, I)`
      (∀ i, P i = (Measure.pi fun j => gaussianReal (u i j) 1).prod (Measure.pi fun _ => gaussianReal 0 1)) →
      -- `θ i x k t`: parameters of the model of fold `k` after `t` full-batch gradient steps on the data outside fold `k`
      (∀ i x k, θ i x k 0 = 0) →
      (∀ i x k t, θ i x k (t + 1) = θ i x k t
        - (((K : ℝ) - 1) * b)⁻¹ • ∑ p : Fin K × Fin b with p.1 ≠ k, gradient (g i t (x p)) (θ i x k t)) →
      -- evaluation loss of this model at a data point `s`: inner product of `x` with the second half of the parameters
      (∀ i x k t s, e i x k t s = ∑ j, s.1 j * θ i x k t (Sum.inr j)) →
      -- risk of the model of fold `k`, the cross-validation estimate, and the average of the `K` risks
      (∀ i x k, R i x k = ∫ s, e i x k T s ∂P i) → (∀ i x, Rhat i x = (∑ p, e i x p.1 T (x p)) / ((K : ℝ) * b)) →
      (∀ i x, Rbar i x = (∑ k, R i x k) / K) →
      -- the usual variance estimate: average over the folds of the sample variance of the held-out losses
      (∀ i x, Dhat i x = (∑ k, (∑ j, (e i x k T (x (k, j)) - (∑ l, e i x k T (x (k, l))) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- within-fold variance and total variance
      (∀ i, D i = (∑ k, ∫ x, ∫ s, (e i x k T s - R i x k) ^ 2 ∂P i ∂Measure.pi fun _ : Fin K × Fin b => P i) / K) →
      (∀ i, s2 i = (K : ℝ) * b * ∫ x, (Rhat i x - Rbar i x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P i) →
      -- the record: data with folds, parameters after every step, evaluation losses, values of the training objectives, their
      -- gradients and Hessians at every data point; gradients and Hessians of the steps in `H` are replaced by zero
      (∀ H i x, Rec H i x = (x, fun k (t : Fin (T + 1)) => θ i x k t, fun k (t : Fin (T + 1)) p => e i x k t (x p),
        fun k (t : Fin T) p => g i t (x p) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) ∈ H then 0 else gradient (g i t (x p)) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) ∈ H then 0 else fderiv ℝ (gradient (g i t (x p))) (θ i x k t))) →
      (∀ i ∈ Easy ∪ Hard, |D i - 1| ≤ ε) ∧ (∀ i ∈ Easy, |s2 i - D i| ≤ ε) ∧ (∀ i ∈ Hard, |(s2 i - D i) / D i - μ| ≤ ε) ∧
      -- the textbook interval `R̂ ± z √(D̂ / n)` has the nominal coverage on the easy family, but not on the hard family
      (∀ i ∈ Easy, |(Measure.pi fun _ : Fin K × Fin b => P i).real
        {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))} - (1 - α)| ≤ ε) ∧
      (∀ i ∈ Hard, |(Measure.pi fun _ : Fin K × Fin b => P i).real {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))}
        - (gaussianReal 0 1).real (Set.Icc (-(z / √(1 + μ))) (z / √(1 + μ)))| ≤ ε) ∧
      -- step `t₀` withheld: a set valid on the hard family is long on the easy family
      (∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set ((((Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))) × 𝒰) × ℝ)),
        MeasurableSet S →
        (∀ i ∈ Hard, 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => P i).prod ν).real
          {w | ((Rec {t₀} i w.1, w.2), Rbar i w.1) ∈ S}) →
        ∃ i ∈ Easy, ENNReal.ofReal ((√(1 + μ) - ε) * (2 * z * √(D i / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((Rec {t₀} i w.1, w.2), r) ∈ S} ∂((Measure.pi fun _ : Fin K × Fin b => P i).prod ν)) ∧
      -- nothing withheld: one function `V` of the record gives intervals `R̂ ± z √(V / n)` that are right on both families
      (∃ V : (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d)) →
          (Fin K → Finset (Fin b)) → ℝ,
        (∀ a, Measurable fun r => V r a) ∧ ∀ i ∈ Easy ∪ Hard, ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
        -- averages over all choices `a` of `h` points in every fold
        ∀ A : Finset (Fin K → Finset (Fin b)), (∀ a, a ∈ A ↔ ∀ k, (a k).card = h) →
          (∀ a ∈ A, Integrable (fun x => V (Rec ∅ i x) a) (Measure.pi fun _ : Fin K × Fin b => P i)) ∧
          |(∑ a ∈ A, (Measure.pi fun _ : Fin K × Fin b => P i).real
              {x | |Rhat i x - Rbar i x| ≤ z * √(V (Rec ∅ i x) a / ((K : ℝ) * b))}) / A.card - (1 - α)| ≤ ε ∧
          (∑ a ∈ A, ∫ x, |√(V (Rec ∅ i x) a) / √(s2 i) - 1| ∂Measure.pi fun _ : Fin K × Fin b => P i) / A.card ≤ ε) :=
  Secret.returned_spelled K T t₀ hK h1 h2 α ε τ z μ hα hα1 hε hτ hz hμ

end Secret
end

/-! ## Two steps of gradient descent attain the ceiling -/

section
namespace TwoStepNetwork
open PriceOfTable

/-- **The same theorem with every definition written out**; no definition of the library occurs
in the statement. The sample is `x : Fin K × Fin b → ℝ × ℝ`, a table of pairs (input, label); all
inputs and labels are independent fair coins with the values `1` and `-1`. `f` is the network
with the parameters `θ_0 = a` (output weight) and `θ_1, …, θ_h` (hidden weights), `Tr x k` the
average squared loss on the points outside fold `k`, `θ x k t` the parameters of fold `k` after
`t` steps of gradient descent (`gradient` is the gradient of Mathlib), `J x p` the held-out loss
at the point `p` minus the risk of the model that produced it, `D` and `C` the within-fold
variance and the cross-fold covariance.

In the library: `TwoStepNetwork.two_steps_network_spelled` in `PriceLean.TwoSteps.Restate`. -/
theorem _root_.Headline.two_steps (K b q : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    ∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧
    ∀ (coin : Measure ℝ) (P : Measure (ℝ × ℝ)) (law : Measure (Fin K × Fin b → ℝ × ℝ)),
      coin = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) →
      P = coin.prod coin →
      law = Measure.pi (fun _ => P) →
    ∀ (f : EuclideanSpace ℝ (Fin ((q - 1) / 2 + 1)) → ℝ → ℝ)
      (Tr : (Fin K × Fin b → ℝ × ℝ) → Fin K → EuclideanSpace ℝ (Fin ((q - 1) / 2 + 1)) → ℝ)
      (θ : (Fin K × Fin b → ℝ × ℝ) → Fin K → ℕ → EuclideanSpace ℝ (Fin ((q - 1) / 2 + 1)))
      (J : (Fin K × Fin b → ℝ × ℝ) → Fin K × Fin b → ℝ) (D C : ℝ),
      -- the network, one neuron per layer
      (∀ ϑ x, f ϑ x = (∏ l, ϑ l) * x) →
      -- the training loss of fold `k`
      (∀ x k ϑ, Tr x k ϑ = (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin b => p.1 ≠ k), ((x p).2 - f ϑ (x p).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- gradient descent from output weight zero and hidden weights `ω`
      (∀ x k, θ x k 0 0 = 0) → (∀ x k l, θ x k 0 (Fin.succ l) = ω l) →
      (∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) →
      -- held-out loss after two steps minus risk
      (∀ x p, J x p = ((x p).2 - f (θ x p.1 2) (x p).1) ^ 2 - ∫ z, (z.2 - f (θ x p.1 2) z.1) ^ 2 ∂P) →
      D = (∑ p, ∫ x, J x p ^ 2 ∂law) / ((K : ℝ) * b) →
      C = (∑ p, ∑ r, if p.1 = r.1 then 0 else ∫ x, J x p * J x r ∂law) / ((K : ℝ) * b) →
      0 < D ∧ C = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q * D :=
  TwoStepNetwork.two_steps_network_spelled K b q hK hb hq hqK

end TwoStepNetwork
end

section
namespace TwoStepNetwork
open PriceOfTable
open Matrix

/-- **Two gradient steps of a small network reach the ceiling.** `K ≥ 2` folds and `q` is the odd
number among `K-2` and `K-1`. The label is a fair coin, independent of the input `x = ±1`, which
may have any law. The linear network has `h = (q-1)/2` hidden layers and the output layer,
`⌊K/2⌋` layers in all, one width `w` and no biases; it starts from orthogonal hidden layers,
scaled by `ω_l`, and a zero output layer, and takes two full-batch gradient steps with one step
size `η`; the squared loss is used in training and in scoring. For every fold size `b ≥ 1` there
are `η > 0` and `ω_l > 0`, the same for all widths, such that `C / D = L C((K-2)b, q-1) / C(L,
q)` with `L = (K-1) b`. The ratio is `μ_{K,b}` for even `K`; for all `K` it tends to `μ_K = (K-1)
((K-2)/(K-1))^{K-2}` as `b` grows.

In the library: `TwoStepNetwork.two_steps_proposition` in `PriceLean.TwoSteps.Proposition`. -/
theorem _root_.Headline.two_steps_any_width {K q : ℕ} (hK : 2 ≤ K) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    (q - 1) / 2 + 1 = K / 2 ∧
    (∀ b : ℕ, 1 ≤ b → ∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧
      ∀ (w : ℕ) (u : Fin w → ℝ) (O : ℕ → Matrix (Fin w) (Fin w) ℝ), u ⬝ᵥ u = 1 → (∀ l, (O l)ᵀ * O l = 1) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x = 1 ∨ x = -1) →
        0 < Dn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) (ν.prod signCoin) ∧
        Cn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) (ν.prod signCoin)
            / Dn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) (ν.prod signCoin)
          = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q) ∧
    (Even K → ∀ b : ℕ, 1 ≤ b →
      (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q = mu K b) ∧
    Tendsto (fun b : ℕ => (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q) atTop
      (𝓝 (((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2))) :=
  TwoStepNetwork.two_steps_proposition hK hq hqK

end TwoStepNetwork
end

/-! ## A public deterministic rule, all labels and all held-out predictions -/

section
namespace OpenPrice
open PriceOfTable TwoStepNetwork

/-- **Many data points, every definition written out.** `z` is the normal quantile and `μ =
(2h+1) ((K-2)/(K-1))^{2h}`, which is `μ_K = (K-1) ((K-2)/(K-1))^{K-2}` when `2h + 1` is the
largest odd number below `K` (`factor_top`). The interval with multiplier `t` is `m x ± t √(v x /
n)`, where `m x` is the average of the held-out losses, `v x` the average of the sample variances
inside the folds and `n = K b`; its length is `2 t √(v x / n)`.

In the library: `OpenPrice.open_price_limit_spelled` in `OpenPrice.Restate`. -/
theorem _root_.Headline.open_rule (K h : ℕ) (hh : 1 ≤ h) (hK : 2 * h + 2 ≤ K) (α ε z μ : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hμ : μ = (2 * (h : ℝ) + 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (2 * h)) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ (Λ δ : ℝ) (p₀ : ℕ), 0 < Λ ∧ 0 < δ ∧ ∀ p : ℕ, p₀ ≤ p →
    -- a step size, the scales of a public starting point and two families of laws of a pair (features, label)
    ∃ (η : ℝ) (ω : Fin h → ℝ) (PE PH : ℝ → Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ)), 0 < η ∧ (∀ l, 0 < ω l) ∧
      (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
        (PE ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)) ∧
    ∀ (f : EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ × ℝ × (Fin p → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ)
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℕ → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))))
      (g e : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (m v : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (D C : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ),
      -- the predictor: a fixed base score, one trainable weight, a diagonal linear adapter with `h + 1` layers
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, (∏ l, ϑ (some (u, l))) * x.2.2 u) →
      -- training loss of fold `k`: average squared loss on the other folds
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- public deterministic starting point: all weights `0`, hidden layers `ω`
      (∀ x k, θ x k 0 none = 0) → (∀ x k u, θ x k 0 (some (u, 0)) = 0) →
      (∀ x k u l, θ x k 0 (some (u, Fin.succ l)) = ω l) →
      -- full-batch gradient descent
      (∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) →
      -- held-out predictions and losses after two steps, their average, and the variance estimate
      (∀ x i, g x i = f (θ x i.1 2) (x i).1) → (∀ x i, e x i = ((x i).2 - g x i) ^ 2) →
      (∀ x, m x = (∑ i, e x i) / ((K : ℝ) * b)) →
      (∀ x, v x = (∑ k : Fin K, ∑ i : Fin b, (e x (k, i) - (∑ j : Fin b, e x (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))) →
      -- risk of the model of fold `k`; the target is the average of the `K` risks
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k 2) s.1) ^ 2 ∂P) → (∀ P x, T P x = (∑ k, R P x k) / K) →
      -- within-fold variance and cross-fold covariance of the centred losses
      (∀ P, D P = (∑ i, ∫ x, (e x i - R P x i.1) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ P, C P = (∑ i, ∑ j, if i.1 = j.1 then 0 else
        ∫ x, (e x i - R P x i.1) * (e x j - R P x j.1) ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ ϑ, C (PE ϑ) = 0 ∧ 0 < D (PE ϑ)) ∧ (∀ ϑ, |ϑ| ≤ Λ → 0 < D (PH ϑ) ∧ |C (PH ϑ) / D (PH ϑ) - μ| ≤ ε) ∧
      -- on both families all `K` classifiers `sign f_k` have accuracy at least `1 - ε` with probability at least `1 - ε`
      (∀ ϑ, |ϑ| ≤ Λ →
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | ∀ k, 1 - ε ≤ (PE ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real {x | ∀ k, 1 - ε ≤ (PH ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}}) ∧
      -- (i) the textbook interval is right on the easy family: coverage and expected width
      (∀ ϑ, |ϑ| ≤ Λ → |(Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))} - (1 - α)| ≤ ε ∧
        ENNReal.ofReal ((1 - ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b))))
          ≤ ∫⁻ x, ENNReal.ofReal (2 * z * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PE ϑ) ∧
        ∫⁻ x, ENNReal.ofReal (2 * z * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PE ϑ)
          ≤ ENNReal.ofReal (2 * z * √(D (PE ϑ) / ((K : ℝ) * b)))) ∧
      -- (ii) it covers too rarely on every member of the hard family
      (∀ ϑ, |ϑ| ≤ Λ → |(Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))}
          - (2 * (gaussianReal 0 1).real (Set.Iic (z / √(1 + μ))) - 1)| ≤ ε) ∧
      -- (iii) every confidence set computed from all labels, all held-out predictions and an independent seed pays
      (∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set (((Fin K × Fin b → ℝ) × (Fin K × Fin b → ℝ) × 𝒰) × ℝ)), MeasurableSet S →
        (∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PH ϑ).prod ν).real
          {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PH ϑ) w.1) ∈ S}) →
        ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + μ) - ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), r) ∈ S}
              ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) ∧
      -- (iv) this price is enough: coverage on both families, and expected width there
      ∀ ϑ, |ϑ| ≤ Λ →
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ (√(1 + μ) + ε) * z * √(v x / ((K : ℝ) * b))} ∧
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ (√(1 + μ) + ε) * z * √(v x / ((K : ℝ) * b))} ∧
        ∫⁻ x, ENNReal.ofReal (2 * ((√(1 + μ) + ε) * z) * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PE ϑ)
          ≤ ENNReal.ofReal ((√(1 + μ) + ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b)))) ∧
        ∫⁻ x, ENNReal.ofReal (2 * ((√(1 + μ) + ε) * z) * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PH ϑ)
          ≤ ENNReal.ofReal ((√(1 + μ) + ε) * (2 * z * √(D (PH ϑ) / ((K : ℝ) * b)))) :=
  OpenPrice.open_price_limit_spelled K h hh hK α ε z μ hα hα1 hε hz hμ

end OpenPrice
end

section
namespace OpenPrice
open PriceOfTable TwoStepNetwork

/-- **Fixed number of data points, every definition written out.** The number `(K-1)b · C((K-2)b,
2h) / C((K-1)b, 2h+1)` is called `r`; for `K` even and `h = K/2 - 1` it is the largest value of
`C / D` for any learning rule.

In the library: `OpenPrice.open_price_spelled` in `OpenPrice.Restate`. -/
theorem _root_.Headline.open_rule_fixed_n (K b h : ℕ) (hb : 1 ≤ b) (hh : 1 ≤ h) (hK : 2 * h + 2 ≤ K) (α ε z r : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    -- `z` is the normal quantile
    (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hr : r = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (2 * h) / ((K - 1) * b).choose (2 * h + 1)) :
    ∃ (Λ δ : ℝ) (p₀ : ℕ), 0 < Λ ∧ 0 < δ ∧ ∀ p : ℕ, p₀ ≤ p →
    -- a step size, the scales of a public starting point and two families of laws of a pair (features, label)
    ∃ (η : ℝ) (ω : Fin h → ℝ) (PE PH : ℝ → Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ)), 0 < η ∧ (∀ l, 0 < ω l) ∧
      (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
        (PE ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)) ∧
    ∀ (f : EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ × ℝ × (Fin p → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ)
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℕ → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))))
      (g e : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (D C : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ),
      -- the predictor: a fixed base score, one trainable weight, a diagonal linear adapter with `h + 1` layers
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, (∏ l, ϑ (some (u, l))) * x.2.2 u) →
      -- training loss of fold `k`: average squared loss on the other folds
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- public deterministic starting point: all weights `0`, hidden layers `ω`
      (∀ x k, θ x k 0 none = 0) → (∀ x k u, θ x k 0 (some (u, 0)) = 0) →
      (∀ x k u l, θ x k 0 (some (u, Fin.succ l)) = ω l) →
      -- full-batch gradient descent
      (∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) →
      -- held-out predictions and losses after two steps
      (∀ x i, g x i = f (θ x i.1 2) (x i).1) → (∀ x i, e x i = ((x i).2 - g x i) ^ 2) →
      -- risk of the model of fold `k`; the target is the average of the `K` risks
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k 2) s.1) ^ 2 ∂P) → (∀ P x, T P x = (∑ k, R P x k) / K) →
      -- within-fold variance and cross-fold covariance of the centred losses
      (∀ P, D P = (∑ i, ∫ x, (e x i - R P x i.1) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ P, C P = (∑ i, ∑ j, if i.1 = j.1 then 0 else
        ∫ x, (e x i - R P x i.1) * (e x j - R P x j.1) ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ ϑ, C (PE ϑ) = 0 ∧ 0 < D (PE ϑ)) ∧ (∀ ϑ, |ϑ| ≤ Λ → 0 < D (PH ϑ) ∧ |C (PH ϑ) / D (PH ϑ) - r| ≤ ε) ∧
      -- on both families all `K` classifiers `sign f_k` have accuracy at least `1 - ε` with probability at least `1 - ε`
      (∀ ϑ, |ϑ| ≤ Λ →
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | ∀ k, 1 - ε ≤ (PE ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real {x | ∀ k, 1 - ε ≤ (PH ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}}) ∧
      -- every confidence set computed from all labels, all held-out predictions and an independent seed pays
      (∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set (((Fin K × Fin b → ℝ) × (Fin K × Fin b → ℝ) × 𝒰) × ℝ)), MeasurableSet S →
        (∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PH ϑ).prod ν).real
          {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PH ϑ) w.1) ∈ S}) →
        ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + r) - ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), r) ∈ S}
              ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) :=
  OpenPrice.open_price_spelled K b h hb hh hK α ε z r hα hα1 hε hz hr

end OpenPrice
end

/-! ## Training to zero error, all labels and all predictions -/

section
namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-- **Training to zero error, every definition written out.** `z` is the normal quantile and `r =
κ cosh((K-2)κ/(K-1)) / sinh κ`. The model has two layers and is trained by gradient flow on the
average squared loss until convergence. The analyst sees all labels and the whole table `g x k i`
of the predictions of all `K` models at all `n = K b` data points. The interval with multiplier
`t` is `m x ± t √(v x / n)`, where `m x` is the average of the held-out losses and `v x` the
average of the sample variances inside the folds; its length is `2 t √(v x / n)`. By (v) and (vi)
the smallest worst-case expected length on the easy family of a set that is valid there is `W`,
up to a factor `1 ± ε`. By (iii) and (v) it is `√(1 + r) W`, up to `± ε W`, if the set has to be
valid on the hard family as well. So in the limit the price of validity on both families is
exactly the factor `√(1 + r)`.

In the library: `OpenInterp.open_interp_spelled` in `OpenInterp.RestateI`. -/
theorem _root_.Headline.trained_to_zero (K : ℕ) (κ α ε z r : ℝ) (hK : 3 ≤ K) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hr : r = κ * Real.cosh (((K : ℝ) - 2) / ((K : ℝ) - 1) * κ) / Real.sinh κ) :
    ∃ (δ : ℝ) (b₀ : ℕ), 0 < δ ∧ ∀ b : ℕ, b₀ ≤ b → ∃ (Λ : ℝ) (p₀ : ℕ), 0 < Λ ∧ ∀ p : ℕ, p₀ ≤ p →
    -- the scale of a public starting point, a number `W`, and two families of laws of a pair (features, label)
    ∃ (ω W : ℝ) (PE PH : ℝ → Measure ((ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ)), 0 < ω ∧ 0 < W ∧
      -- labels are fair coins; on the hard family the base score `x₀` is independent of the label
      (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
        (PE ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map (fun s => (s.1.1, s.2)) = ((PH ϑ).map fun s => s.1.1).prod
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1))) ∧
    ∀ (f : EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)) → ℝ × ℝ × (Fin (p + p ^ 2) → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)) → ℝ)
      (γ : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → ℝ → EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)))
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin (p + p ^ 2) × Fin 2)))
      (g : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → Fin K × Fin b → ℝ)
      (e : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (m v : (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin (p + p ^ 2) → ℝ)) × ℝ) → ℝ),
      -- the predictor `x₀ + c x' + ∑ᵤ a_u w_u x_u`: `c` is the coordinate `none`, `a_u` is `(u, 0)`, `w_u` is `(u, 1)`
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, ϑ (some (u, 0)) * ϑ (some (u, 1)) * x.2.2 u) →
      -- training loss of fold `k`: average squared loss on the other folds
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- `γ x k`: gradient flow of this loss from the public starting point `c = 0`, `a = 0`, `w = ω`
      (∀ x k, γ x k 0 none = 0 ∧ ∀ u, γ x k 0 (some (u, 0)) = 0 ∧ γ x k 0 (some (u, 1)) = ω) →
      (∀ x k (t : ℝ), 0 ≤ t → HasDerivWithinAt (γ x k) (-gradient (Tr x k) (γ x k t)) (Set.Ici 0) t) →
      -- the trained model of fold `k` is the limit of the flow (the starting point if there is no limit)
      (∀ x k, (∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → Tendsto (γ x k) atTop (𝓝 (θ x k))) →
      (∀ x k, (¬ ∃ ϑ, Tendsto (γ x k) atTop (𝓝 ϑ)) → θ x k = γ x k 0) →
      -- all predictions of all models, held-out losses, their average, and the variance estimate
      (∀ x k i, g x k i = f (θ x k) (x i).1) → (∀ x i, e x i = ((x i).2 - g x i.1 i) ^ 2) →
      (∀ x, m x = (∑ i, e x i) / ((K : ℝ) * b)) →
      (∀ x, v x = (∑ k : Fin K, ∑ i : Fin b, (e x (k, i) - (∑ j : Fin b, e x (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))) →
      -- risk of the model of fold `k`; the target is the average of the `K` risks
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k) s.1) ^ 2 ∂P) → (∀ P x, T P x = (∑ k, R P x k) / K) →
      -- trained models, targets and the event of (0) are measurable, so every event below is; the risks are true integrals
      (Measurable θ ∧ MeasurableSet {x | ∀ k, Tendsto (γ x k) atTop (𝓝 (θ x k)) ∧ Tr x k (θ x k) = 0} ∧
        (∀ ϑ, Measurable (T (PE ϑ)) ∧ Measurable (T (PH ϑ))) ∧
        (∀ ϑ k, Measurable (fun x => (PE ϑ).real {s | 0 < s.2 * f (θ x k) s.1}) ∧
          Measurable fun x => (PH ϑ).real {s | 0 < s.2 * f (θ x k) s.1}) ∧
        ∀ ϑ a, Integrable (fun s => (s.2 - f a s.1) ^ 2) (PE ϑ) ∧ Integrable (fun s => (s.2 - f a s.1) ^ 2) (PH ϑ)) ∧
      (∀ ϑ, |ϑ| ≤ Λ →
        -- (0) with probability `≥ 1 - ε` training converges on all `K` training sets, to a model with training error `0`
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | ∀ k, Tendsto (γ x k) atTop (𝓝 (θ x k)) ∧ Tr x k (θ x k) = 0} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | ∀ k, Tendsto (γ x k) atTop (𝓝 (θ x k)) ∧ Tr x k (θ x k) = 0} ∧
        -- with probability `≥ 1 - ε` all `K` trained classifiers `sign f` have accuracy `≥ 1 - ε` at a new point
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | ∀ k, 1 - ε ≤ (PE ϑ).real {s | 0 < s.2 * f (θ x k) s.1}} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real {x | ∀ k, 1 - ε ≤ (PH ϑ).real {s | 0 < s.2 * f (θ x k) s.1}} ∧
        -- (i) the usual interval is right on the easy family, and its length is close to `W`
        |(Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))} - (1 - α)| ≤ ε ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | |2 * z * √(v x / ((K : ℝ) * b)) - W| ≤ ε * W} ∧
        -- (ii) it covers too rarely on the hard family
        |(Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))}
          - (2 * (gaussianReal 0 1).real (Set.Iic (z / √(1 + r))) - 1)| ≤ ε ∧
        -- (iv) the factor `√(1 + r)` is enough on both families, up to `ε` in the coverage
        1 - α - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ √(1 + r) * z * √(v x / ((K : ℝ) * b))} ∧
        1 - α - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ √(1 + r) * z * √(v x / ((K : ℝ) * b))} ∧
        -- (v) cut the usual interval off at the length `W`: the factor `1 + ε` is enough on the easy family, the factor
        -- `√(1 + r) + ε` on both. These intervals are never longer than `(1 + ε) W` and `(√(1 + r) + ε) W`
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ (1 + ε) * min (z * √(v x / ((K : ℝ) * b))) (W / 2)} ∧
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ (√(1 + r) + ε) * min (z * √(v x / ((K : ℝ) * b))) (W / 2)} ∧
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ (√(1 + r) + ε) * min (z * √(v x / ((K : ℝ) * b))) (W / 2)}) ∧
      -- every confidence set computed from all labels, all `K × n` predictions and an independent seed pays: (iii) if it is valid
      -- on the hard family, up to the tolerance `δ`, it has at least the expected length `(√(1 + r) - ε) W` somewhere on the easy
      -- family; (vi) if it is valid on the easy family, up to `δ`, it has at least the expected length `(1 - ε) W` there
      ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set (((Fin K × Fin b → ℝ) × (Fin K → Fin K × Fin b → ℝ) × 𝒰) × ℝ)), MeasurableSet S →
        ((∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PH ϑ).prod ν).real
            {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PH ϑ) w.1) ∈ S}) →
          ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + r) - ε) * W)
            ≤ ∫⁻ w, volume {y : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), y) ∈ S}
                ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) ∧
        ((∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν).real
            {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PE ϑ) w.1) ∈ S}) →
          ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((1 - ε) * W)
            ≤ ∫⁻ w, volume {y : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), y) ∈ S}
                ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) :=
  OpenInterp.open_interp_spelled K κ α ε z r hK hκ hα hα1 hε hz hr

end OpenInterp
end

/-! ## The order of training determines the price -/

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq muLim)

/-- The price of keeping only the loss table is determined by the order of training. For `K ≥ 3`
folds and level `0 < α < 1`, `price` is the least worst-case ratio of expected length to textbook
width (upper limit, infimum over uniformly asymptotically valid measurable confidence sets that
read only the loss table), followed by the supremum over tables of constants. (1) One step of
training, all training rules of the table: exactly `√2`. (2) Symmetric training (one initial
value for all folds, full batch, so that the order of the training points does not matter) with
`T ≥ 2` steps: exactly `√(1+μ_K)`, `μ_K = (K-1)((K-2)/(K-1))^{K-2}`. (3) Without symmetry, with
`T ≥ K-1` steps: exactly `√K`; mini-batch gradient descent with batches fixed by index, step size
1 and one algorithm for all folds already has the price `√K`, with sample weights arbitrarily
close to 1. (4) The order of the three numbers: `2 ≤ 1+μ_K < K`, with `2 < 1+μ_K` for `K ≥ 4` and
`1+μ_K = 2` for `K = 3`.

In the library: `PolyPrice.price_by_order` in `PolyPrice.AsymOrder`. -/
theorem _root_.Headline.price_by_order (K : ℕ) (hK : 3 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (⨆ κ : Tab K 1, price κ.1 (fun _ => True) 1 α (usualW α)) = ENNReal.ofReal √2 ∧
    (∀ T, 2 ≤ T → (⨆ κ : Tab K T, price κ.1 NetPrice.Sym 1 α (usualW α)) = ENNReal.ofReal √(1 + muLim K)) ∧
    (∀ T, K - 1 ≤ T → (⨆ κ : Tab K T, price κ.1 (fun _ => True) 1 α (usualW α)) = ENNReal.ofReal √(K : ℝ) ∧
      ∀ γ : ℝ, 0 < γ → (⨆ κ : Tab K T, price κ.1 (SteadyByIndex γ) 1 α (usualW α)) = ENNReal.ofReal √(K : ℝ)) ∧
    ((4 ≤ K → 2 < 1 + muLim K) ∧ (K = 3 → 1 + muLim K = 2) ∧ 1 + muLim K < K) :=
  PolyPrice.price_by_order K hK h0 h1

end PolyPrice
end

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- The main theorem for training whose order is fixed by index. The number of folds `K ≥ 3`, the
number of steps `T ≥ K-1`, the level `α ∈ (0,1)`, the accuracy `ε > 0` and the slack `γ > 0` of
the sample weights are arbitrary. There is a table of constants `κ` depending on these only such
that the following four statements hold for one and the same class (gradient training that
satisfies `GDHyp κ`, for all sample sizes, dimensions, laws and orders of training). (1) Keeping
the training run, without retraining, uniformly on the class: for all instances with true
variance at least `σ²` and all large enough sample sizes, the coverage of `R̂ ± z_{α/2}√(V̂/n)`
is within `η` of `1-α`, and its expected width lies between `1-η` and `1+η` times the true width
`2z_{α/2}√(s²/n)`. (2) Keeping only the loss tables costs the factor `√K`: for every `b ≥ 2`
there are two instances `D b` in the class (one training rule whose batches are fixed by index,
with step size 1, and two populations) such that every measurable confidence set that reads all
loss tables along the training path, possibly with an independent seed, and has coverage at least
`1-α-δ` on the hard population has expected length at least `√K - ε` times the textbook width on
the easy population. (3) On these two instances, reading the training run costs the factor 1:
coverage at least `1-α-ε` on both populations, `V̂` close to `K` on the hard and to the
within-fold variance `D` on the easy population with mean absolute error at most `ε`, and
expected width at most `1+ε` times the textbook width on the easy population. (4) Statement (2)
is not vacuous and its factor cannot be larger: there is an interval that reads only the loss
table, has coverage at least `1-α` on both populations and expected width at most `√K + ε` times
the textbook width on the easy population.

In the library: `PolyPrice.asym_headline` in `PolyPrice.AsymHeadline`. -/
theorem _root_.Headline.main_index_order (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
          |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          ENNReal.ofReal ((1 - η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n))) ≤ readWidth I h w all (zq (α / 2)) ∧
          readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → BatchDuo γ κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near ((K : ℝ) - 1) ε ∧
          BatchDuo.PathPays.{v} (D b hb) α δ (√(K : ℝ) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          readErr (D b hb).hard h w all K ≤ ENNReal.ofReal ε ∧
          readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(K : ℝ) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) :=
  PolyPrice.asym_headline K T hK hT hα hα1 hε hγ

end PolyPrice
end

/-! ## The model trained on all data -/

section
namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- Both readings for the model that is deployed: the target is `R(f_n)` (`Inst.riskAll`), the
risk of the model obtained by running the same rule once on all `n = K b` points, each point
entering a step with the average of its fold weights (weight `1/n` for full batches). Any number
of folds `K ≥ 2`, any number of steps `T ≥ 1`, any level `α ∈ (0,1)`, any `ε > 0`; `c = cKT K T`,
which is `1` for one step and `(K-1)((K-2)/(K-1))^{K-2}` for two steps or more. There is one
table of constants `κ` such that: (1) the training trace is kept, the whole class: uniformly over
the balanced rules of the class of `κ` whose single samples have the moments `Rp` and whose true
variance is at least `σ²`, from some sample size on the reading interval covers `R(f_n)`, and
covers `R̄` and `R(f_n)` together, with probability within `η` of `1-α`, and its average width is
at most `1+η` times the exact one; and there are one margin `δ > 0` and, for every `b ≥ 2`, one
training rule (full-batch gradient descent with constant step size one) with a hard and an easy
population, all in the class of `κ`, such that (2) only the loss tables are kept: `√n E|R(f_n) -
R̄| ≤ ε` on both populations, and every measurable confidence set read from the loss tables of
all `T+1` steps and an independent seed that covers `R(f_n)` on the hard population with
probability at least `1-α-δ` is on the easy population on average at least `√(1+c) - ε` times as
long as the usual interval; the same for the target `R̄`; (3) the training trace is kept, the
same pair: from some sample size on, the reading interval covers `R(f_n)`, and covers `R̄` and
`R(f_n)` together, with probability within `ε` of `1-α` on both populations, and its average
width on the easy population is within a factor `1 ± ε` of the usual width; (4) the factor cannot
be larger: from some sample size on, an interval that reads only the final loss table covers
`R(f_n)` with probability at least `1-α` on both populations and is on the easy population at
most `√(1+c) + ε` times as wide as the usual interval. The pair in (2)-(4) has feature dimension
`(K-1)b`, which grows with `b`; it is not covered by one moment table `Rp` in (1), and (3) is
proved separately.

In the library: `PolyPrice.headline_deployed` in `PolyPrice.DeployedHeadline`. -/
theorem _root_.Headline.deployed (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ (Rp : ℕ → ℝ) (σ : ℝ), 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ I.b → I.Balanced → RowHyp I.S I.P Rp → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
          |readCoverOf I I.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          |readCoverTwo I I.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ s, (D b hb).S.lr s = 1) ∧ (D b hb).Near (cKT K T) ε ∧ PathAlike.{v} (D b hb) ε ∧
          gapOf (D b hb).hard ≤ ε ∧ gapOf (D b hb).easy ≤ ε ∧
          PathPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε) ∧ DeployPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          (|readCoverOf (D b hb).hard (D b hb).hard.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε ∧
            |readCoverTwo (D b hb).hard (D b hb).hard.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε) ∧
          (|readCoverOf (D b hb).easy (D b hb).easy.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε ∧
            |readCoverTwo (D b hb).easy (D b hb).easy.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε) ∧
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))
            ≤ readWidth (D b hb).easy h w all (zq (α / 2)) ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCoverOf (D b hb).hard (D b hb).hard.riskAll (Measure.dirac ()) A B ∧
          1 - α ≤ tableCoverOf (D b hb).easy (D b hb).easy.riskAll (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) :=
  PolyPrice.headline_deployed K T hK hT hα hα1 hε

end PolyPrice
end

/-! ## What the data of one run cannot give -/

section
namespace CVNet

/-- The missing covariance has no unbiased estimator from the data of one run; two more
observations are enough. A run of `K`-fold cross-validation on `K b` observations has the
variance `n E(R̂ - R̄)² = D + C`; the textbook interval estimates `D` and leaves out `C` (`Cn`).
`Learner Z` is the class of symmetric learners with bounded loss: the loss at a point is a
function of the multiset of training points, one function for every training size. The left side
says: for every space `Z` of observations and every such learner there is a statistic of `N`
independent observations and a random seed that has mean `C` for every population. The statistic
may be chosen with full knowledge of the learner and may retrain it as often as it likes
(`Estimable`). This holds if and only if `N ≥ K b + 2`. For the `K b` observations of the run
itself, one fixed classifier under 0-1 loss already rules out such a statistic
(`CVNet.kfold_not_estimable`). If one point is deleted from each of the two training sets, as in
the reading by deletion and retraining, the covariance of the two models can be estimated from
the run (`CVNet.deletions_needed`). `CVNet.kfold_boundary` states these facts together, adds the
same statement for the whole variance, and gives the exact means of the trace of the deletion
table and of the variance estimate built from it.

In the library: `CVNet.kfold_cov_estimable_iff` in `CVNet.Estimable.KFold`. -/
theorem _root_.Headline.no_unbiased_estimate {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (N : ℕ) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P => (A.kfold K b).Cn P) ↔ K * b + 2 ≤ N :=
  CVNet.kfold_cov_estimable_iff hK hb N

end CVNet
end

/-! ## Labels without signal -/

section
namespace NoSignal

/-- Labels without signal: the variance of the cross-validated error rate, with every definition
unfolded. Labels `y i` are independent and equal to `1` or `-1` with probability one half each,
on any probability space. The loss at `i` is `0` if `y i` has the sign of the score, `1` if it
has the opposite sign, and `1/2` if the score is zero (a tie); `R` is the average loss over all
points. (1) `n` points, `K ≥ 2` folds given by any map, any real weights `h i j` that vanish
inside a fold, score `∑ j, h i j * y j`, normalized weights `w`, and any set `bad` of points
outside which the rows are nonzero with entries of `w` at most `η` in absolute value. Then `E R =
1/2`, and `4 n E (R - 1/2)²` differs from `1 + (2/π) A` by at most `21 K √(#bad/n + η^{1/4})`;
the number `A` is an explicit average over the products `w i j * w j i`. (2) The nearest-mean
rule in its linear form, with the score `∑ j, ⟨X i, X j⟩ y j` over the points `j` outside the
fold of `i`: `K` folds of `b t` points, features `X` with independent standard normal coordinates
and independent of the labels, `b t → ∞` and `p t → ∞`. Then `4 n` times the variance given the
features converges in probability to `1 + 2/π`, and `4 n` times the variance over features and
labels converges to the same number. The textbook value is `1`, so the textbook standard error is
too small by the factor `√(1 + 2/π)`, which lies between `1.279` and `1.28`
(`NoSignal.standard_error_ratio`).

In the library: `NoSignal.multiplier_spelled` in `NoSignal.Final`. -/
theorem _root_.Headline.no_signal :
    (∀ (n K : ℕ) (_ : 1 ≤ n) (_ : 2 ≤ K) (fold : Fin n → Fin K) (h : Fin n → Fin n → ℝ)
      (_ : ∀ i j, fold i = fold j → h i j = 0)
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (y : Fin n → Ω → ℝ)
      (_ : ∀ i, Measurable (y i)) (_ : iIndepFun y P)
      (_ : ∀ i, P {ω | y i ω = 1} = 1 / 2) (_ : ∀ i, P {ω | y i ω = -1} = 1 / 2)
      (R : Ω → ℝ)
      (_ : ∀ ω, R ω = (∑ i, if 0 < y i ω * ∑ j, h i j * y j ω then (0:ℝ)
        else if y i ω * ∑ j, h i j * y j ω < 0 then 1 else 1 / 2) / n)
      (w : Fin n → Fin n → ℝ) (_ : ∀ i j, w i j = h i j / √(∑ m, h i m ^ 2))
      (A : ℝ) (_ : A = (∑ i, ∑ j, w i j * w j i / √(1 - (∑ m, w i m * w j m) ^ 2)) / n)
      (η : ℝ) (_ : 0 < η) (_ : η ≤ 1) (bad : Finset (Fin n))
      (_ : ∀ i ∉ bad, 0 < ∑ m, h i m ^ 2 ∧ ∀ l, |w i l| ≤ η),
      ∫ ω, R ω ∂P = 1 / 2 ∧
      |4 * n * (∫ ω, (R ω - 1 / 2) ^ 2 ∂P) - (1 + 2 / Real.pi * A)| ≤
        21 * K * √(#bad / n + η ^ (1 / 4 : ℝ))) ∧
    (∀ (K : ℕ) (_ : 2 ≤ K) (b p : ℕ → ℕ) (_ : Tendsto b atTop atTop) (_ : Tendsto p atTop atTop)
      (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
      [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ)
      (_ : ∀ t i, Measurable (y t i)) (_ : ∀ t, iIndepFun (y t) (P t))
      (_ : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (_ : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
      (γ : ∀ t, Measure (Fin K × Fin (b t) → Fin (p t) → ℝ))
      (_ : ∀ t, γ t = Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (f : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → Fin K × Fin (b t) → ℝ)
      (_ : ∀ t X ω i, f t X ω i = ∑ j with j.1 ≠ i.1, (∑ a, X i a * X j a) * y t j ω)
      (R : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → ℝ)
      (_ : ∀ t X ω, R t X ω = (∑ i, if 0 < y t i ω * f t X ω i then (0:ℝ)
        else if y t i ω * f t X ω i < 0 then 1 else 1 / 2) / (K * b t)),
      (∀ e : ℝ, 0 < e → Tendsto (fun t => (γ t).real
        {X | e ≤ |4 * (K * b t : ℝ) * (∫ ω, (R t X ω - 1 / 2) ^ 2 ∂P t) - (1 + 2 / Real.pi)|})
        atTop (𝓝 0)) ∧
      Tendsto (fun t => 4 * (K * b t : ℝ) *
        ∫ q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t, (R t q.1 q.2 - 1 / 2) ^ 2 ∂((γ t).prod (P t)))
        atTop (𝓝 (1 + 2 / Real.pi))) :=
  NoSignal.multiplier_spelled

end NoSignal
end

section
namespace NoSignal

/-- Labels without signal, the nearest-class-mean rule: every definition is unfolded. There are
`K ≥ 2` folds of `b t` points, `n = K b t` in total. The features are vectors of `p t`
independent standard normal coordinates; the labels are independent fair signs, independent of
the features. For the point `i`, `mp` and `mn` are the means of the points outside the fold of
`i` that have label `1` and label `-1` (the mean of an empty class is set to `0`), and `dp` and
`dn` are the squared distances of `X i` to these two means. The predicted label is that of the
nearer mean; an error costs `1` and a tie `1/2`; `R` is the average cost over all points. If `p t
→ ∞` and `p t / (K b t) → 0`, then the mean of `R` given the features is `1/2`; `4 n` times the
variance given the features converges in probability to `1 + 2/π`; `4 n` times the variance over
features and labels converges to the same number; and the standard deviation of `R` divided by
the textbook value `√(1/(4n))` tends to `√(1 + 2/π)`, which lies between `1.279` and `1.28`.

In the library: `NoSignal.nearest_class_mean_spelled` in `NoSignal.NcmSpell`. -/
theorem _root_.Headline.no_signal_class_means (K : ℕ) (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb1 : ∀ t, 1 ≤ b t)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) / (K * b t)) atTop (𝓝 0))
    (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ)
    (hm : ∀ t i, Measurable (y t i)) (hi : ∀ t, iIndepFun (y t) (P t))
    (hpl : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (hmi : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
    (γ : ∀ t, Measure (Fin K × Fin (b t) → Fin (p t) → ℝ))
    (hγ : ∀ t, γ t = Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
    (mp mn : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → Fin K × Fin (b t) → Fin (p t) → ℝ)
    (hmp : ∀ t X ω i a, mp t X ω i a = (∑ j with j.1 ≠ i.1 ∧ y t j ω = 1, X j a) /
      #{j : Fin K × Fin (b t) | j.1 ≠ i.1 ∧ y t j ω = 1})
    (hmn : ∀ t X ω i a, mn t X ω i a = (∑ j with j.1 ≠ i.1 ∧ y t j ω = -1, X j a) /
      #{j : Fin K × Fin (b t) | j.1 ≠ i.1 ∧ y t j ω = -1})
    (dp dn : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → Fin K × Fin (b t) → ℝ)
    (hdp : ∀ t X ω i, dp t X ω i = ∑ a, (X i a - mp t X ω i a) ^ 2)
    (hdn : ∀ t X ω i, dn t X ω i = ∑ a, (X i a - mn t X ω i a) ^ 2)
    (R : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Ω t → ℝ)
    (hR : ∀ t X ω, R t X ω = (∑ i, if 0 < y t i ω * (dn t X ω i - dp t X ω i) then (0:ℝ)
      else if y t i ω * (dn t X ω i - dp t X ω i) < 0 then 1 else 1 / 2) / (K * b t)) :
    (∀ t X, ∫ ω, R t X ω ∂P t = 1 / 2) ∧
    (∀ e : ℝ, 0 < e → Tendsto (fun t => (γ t).real
      {X | e ≤ |4 * (K * b t : ℝ) * (∫ ω, (R t X ω - 1 / 2) ^ 2 ∂P t) - (1 + 2 / Real.pi)|})
      atTop (𝓝 0)) ∧
    Tendsto (fun t => 4 * (K * b t : ℝ) *
      ∫ q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t, (R t q.1 q.2 - 1 / 2) ^ 2 ∂((γ t).prod (P t)))
      atTop (𝓝 (1 + 2 / Real.pi)) ∧
    Tendsto (fun t => √(∫ q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t,
      (R t q.1 q.2 - 1 / 2) ^ 2 ∂((γ t).prod (P t))) / √(1 / 4 / (K * b t)))
      atTop (𝓝 √(1 + 2 / Real.pi)) :=
  NoSignal.nearest_class_mean_spelled K hK b p hb1 hp hpn Ω P y hm hi hpl hmi γ hγ mp mn hmp hmn dp dn hdp hdn R hR

end NoSignal
end

section
namespace NoSignal

/-- Labels without signal, for rules that use the labels to weight the features; every definition
is unfolded. `K ≥ 2` folds of `b t` points each, `n t` points in total, `p t` features; `b t → ∞`
and `p t → ∞`, with no condition on `p t / n t`. The feature entries are independent with a
symmetric law `ν` of variance one and finite fourth moment; the labels are independent fair
signs, independent of the features. For fold `l`, feature `a` gets the weight `T t l (y · X a)`,
a symmetric function of the label-signed training entries of this feature (their sum gives the
nearest-mean rule) whose square, divided by its mean `m t l`, is uniformly integrable. The
prediction at the point `i` is the sign of `f`; a zero score counts as half an error; `R` is the
error rate and `V` its variance over features and labels. `q` is `1/n` times the sum, over
ordered pairs of points in different folds, of the correlation of the two contributions of one
feature. As `t → ∞`: the mean of `R` is `1/2`; `4 n V - (1 + (2/π) q)` tends to `0`; `q` is at
most an explicit ratio of binomial coefficients, which tends to `μ_K = (K-1)
((K-2)/(K-1))^{K-2}`. So, for every `e > 0` and all large `t`, the standard deviation of `R` is
at most `√(1 + (2/π) μ_K) + e` times the textbook value `√(1/(4n))`.

In the library: `NoSignal.selection_spelled` in `NoSignal.SelFinal`. -/
theorem _root_.Headline.no_signal_selection (K : ℕ) (hK : 2 ≤ K) (b p n : ℕ → ℕ)
    (hb : Tendsto b atTop atTop) (hp : Tendsto p atTop atTop)
    (fold : ∀ t, Fin (n t) → Fin K) (hfold : ∀ t l, #{i | fold t i = l} = b t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (hfour : Integrable (fun x => x ^ 4) ν)
    (T : ∀ t, Fin K → (Fin (n t) → ℝ) → ℝ) (hTm : ∀ t l, Measurable (T t l))
    (hTtrain : ∀ t l w w', (∀ j, fold t j ≠ l → w j = w' j) → T t l w = T t l w')
    (hTsymm : ∀ t l w x y, fold t x ≠ l → fold t y ≠ l → T t l (w ∘ Equiv.swap x y) = T t l w)
    (hTsq : ∀ t l, Integrable (fun w => T t l w ^ 2) (Measure.pi fun _ => ν))
    (m : ∀ _ : ℕ, Fin K → ℝ) (hm : ∀ t l, m t l = ∫ w, T t l w ^ 2 ∂(Measure.pi fun _ => ν))
    (hmpos : ∀ t l, 0 < m t l)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t l,
      ∫ w, (if B < T t l w ^ 2 / m t l then T t l w ^ 2 / m t l else 0) ∂(Measure.pi fun _ => ν) ≤ ε)
    (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin (n t) → Ω t → ℝ)
    (hym : ∀ t i, Measurable (y t i)) (hyi : ∀ t, iIndepFun (y t) (P t))
    (hyp : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (hyn : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
    (f : ∀ t, (Fin (p t) → Fin (n t) → ℝ) → Ω t → Fin (n t) → ℝ)
    (hf : ∀ t X ω i, f t X ω i = ∑ a, X a i * T t (fold t i) (fun j => y t j ω * X a j))
    (R : ∀ t, (Fin (p t) → Fin (n t) → ℝ) × Ω t → ℝ)
    (hR : ∀ t x, R t x = (∑ i, if 0 < y t i x.2 * f t x.1 x.2 i then (0:ℝ)
      else if y t i x.2 * f t x.1 x.2 i < 0 then 1 else 1 / 2) / n t)
    (μ : ∀ t, Measure ((Fin (p t) → Fin (n t) → ℝ) × Ω t))
    (hμ : ∀ t, μ t = (Measure.pi fun _ => Measure.pi fun _ => ν).prod (P t))
    (V : ℕ → ℝ) (hV : ∀ t, V t = ∫ x, (R t x - 1 / 2) ^ 2 ∂μ t)
    (q : ℕ → ℝ) (hq : ∀ t, q t = (∑ i, ∑ j, if fold t i = fold t j then 0 else
      (∫ w, w i * w j * (T t (fold t i) w * T t (fold t j) w) ∂(Measure.pi fun _ => ν)) /
        (√(m t (fold t i)) * √(m t (fold t j)))) / n t) :
    (∀ᶠ t in atTop, ∫ x, R t x ∂μ t = 1 / 2) ∧
    Tendsto (fun t => 4 * n t * V t - (1 + 2 / Real.pi * q t)) atTop (𝓝 0) ∧
    (∀ᶠ t in atTop, q t ≤ (K - 1 : ℝ) * (((K - 2) * b t).choose (K - 2) : ℝ) /
      (((K - 1) * b t - 1).choose (K - 2) : ℝ)) ∧
    Tendsto (fun t => (K - 1 : ℝ) * (((K - 2) * b t).choose (K - 2) : ℝ) /
      (((K - 1) * b t - 1).choose (K - 2) : ℝ)) atTop
      (𝓝 ((K - 1 : ℝ) * (((K - 2 : ℝ) / (K - 1)) ^ (K - 2)))) ∧
    (∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, √(V t) / √(1 / 4 / n t) ≤
      √(1 + 2 / Real.pi * ((K - 1 : ℝ) * ((K - 2 : ℝ) / (K - 1)) ^ (K - 2))) + e) :=
  NoSignal.selection_spelled K hK b p n hb hp fold hfold ν hsymm hvar hfour T hTm hTtrain hTsymm hTsq m hm hmpos hUI Ω P y hym hyi hyp hyn f hf R hR μ hμ V hV q hq

end NoSignal
end

section
namespace NoSignal

/-- The bound of `Headline.no_signal_selection` is attained; every definition is unfolded. The
setting is the same, and the law `ν` of the feature entries has all moments. The weight of a
feature for fold `l` is the elementary symmetric polynomial of degree `K - 1` in its label-signed
training entries. Then the standard deviation of the error rate `R` divided by the textbook value
`√(1/(4n))` tends to `√(1 + (2/π) μ_K)`, where `μ_K = (K-1) ((K-2)/(K-1))^{K-2}`.

In the library: `NoSignal.selection_sharp` in `NoSignal.Sharp`. -/
theorem _root_.Headline.no_signal_selection_attained (K : ℕ) (hK : 2 ≤ K) (b p n : ℕ → ℕ)
    (hb1 : ∀ t, 1 ≤ b t) (hb : Tendsto b atTop atTop) (hp : Tendsto p atTop atTop)
    (fold : ∀ t, Fin (n t) → Fin K) (hfold : ∀ t l, #{i | fold t i = l} = b t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (hmom : ∀ r : ℕ, MemLp (fun x : ℝ => x) r ν)
    (T : ∀ t, Fin K → (Fin (n t) → ℝ) → ℝ)
    (hT : ∀ t l w, T t l w = ∑ B ∈ powersetCard (K - 1) {j | fold t j ≠ l}, ∏ j ∈ B, w j)
    (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin (n t) → Ω t → ℝ)
    (hym : ∀ t i, Measurable (y t i)) (hyi : ∀ t, iIndepFun (y t) (P t))
    (hyp : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (hyn : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
    (f : ∀ t, (Fin (p t) → Fin (n t) → ℝ) → Ω t → Fin (n t) → ℝ)
    (hf : ∀ t X ω i, f t X ω i = ∑ a, X a i * T t (fold t i) (fun j => y t j ω * X a j))
    (R : ∀ t, (Fin (p t) → Fin (n t) → ℝ) × Ω t → ℝ)
    (hR : ∀ t x, R t x = (∑ i, if 0 < y t i x.2 * f t x.1 x.2 i then (0:ℝ)
      else if y t i x.2 * f t x.1 x.2 i < 0 then 1 else 1 / 2) / n t)
    (μ : ∀ t, Measure ((Fin (p t) → Fin (n t) → ℝ) × Ω t))
    (hμ : ∀ t, μ t = (Measure.pi fun _ => Measure.pi fun _ => ν).prod (P t))
    (V : ℕ → ℝ) (hV : ∀ t, V t = ∫ x, (R t x - 1 / 2) ^ 2 ∂μ t) :
    Tendsto (fun t => √(V t) / √(1 / 4 / n t)) atTop
      (𝓝 √(1 + 2 / Real.pi * ((K - 1 : ℝ) * ((K - 2 : ℝ) / (K - 1)) ^ (K - 2)))) :=
  NoSignal.selection_sharp K hK b p n hb1 hb hp fold hfold ν hsymm hvar hmom T hT Ω P y hym hyi hyp hyn f hf R hR μ hμ V hV

end NoSignal
end

/-! ## An arbitrary learner -/

section
namespace CVNet

/-- Coverage for an arbitrary learner. Every definition is written out: no definition of the
library occurs in the statement. `φ x k B ζ` is the loss at the test point `ζ` of the model of
fold `k` trained on the sample `x` without fold `k` and without the points of `B`. On an event
`G` whose complement has probability at most `Cω n⁻⁸`, three inequalities hold: deleting one
training point, possibly after another one, moves each held-out loss by at most `ℓ/√n`; the table
of first-order deletion differences of each fold has operator norm at most `ℓ`; so has the table
of second-order deletion differences, as a map from training points to pairs of a held-out point
and a training point. The losses are bounded by `A₀` and the true variance is at least `c₀`. Then
the interval `R̂ ± z √(max(V,0)/n)`, where `V` is the average within-fold sample variance plus
the quadratic form of the centred deletion table, contains the average risk of the `K` models
with probability within `C ℓ⁴/√n` of `1 - α`. The constant `C` depends only on `K`, `A₀`, `c₀`
and `Cω`: not on the learner, the law of the data, the sample size or the level. The version for
sampled source points is `CVNet.any_learner_sampled_interval`, and the version for approximate
readings of the variance is `CVNet.any_learner_interval_approx`.

In the library: `CVNet.any_learner_ci_spelled` in `CVNet.AnyLearner.Restate`. -/
theorem _root_.Headline.any_learner (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    ∀ (φ : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → Z → ℝ),
      -- the model of fold `k` reads the points outside fold `k` and outside `B` only
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) →
        (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) → φ x k B = φ x' k B') →
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)), Measurable fun q : (Fin K × Fin b → Z) × Z => φ q.1 k B q.2) →
      -- bounded losses
      (∀ x k B ζ, |φ x k B ζ| ≤ A₀) →
    ∀ ℓ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
    -- the good event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- one deletion, possibly after another one, moves each held-out loss by at most `ℓ / √n`
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |φ x p.1 B (x p) - φ x p.1 (insert j B) (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      -- operator norm of the table of first-order deletion differences of each fold
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (φ x k ∅ (x (k, i)) - φ x k {r} (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      -- operator norm of the table of second-order deletion differences of each fold
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r *
              (φ x k ∅ (x (k, i)) - φ x k {q} (x (k, i)) - φ x k {r} (x (k, i)) + φ x k {r, q} (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
    -- the cross-validation estimate, its target, the deletion table, its centring, the variance estimate
    ∀ (Rhat Rbar V : (Fin K × Fin b → Z) → ℝ) (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ),
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, φ x p.1 ∅ (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, φ x k ∅ ζ ∂P) / K) →
      (∀ x p q, d x p q = if p.1 = q.1 then 0 else φ x p.1 ∅ (x p) - φ x p.1 {q} (x p)) →
      (∀ x p q, dc x p q = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (φ x k ∅ (x (k, i)) - (∑ u : Fin b, φ x k ∅ (x (k, u))) / b) ^ 2)
            / ((b : ℝ) - 1)) / K
          + (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)) →
      -- the true variance is bounded below
      c₀ ≤ ((K : ℝ) * b) * ∫ x, (Rhat x - Rbar x) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => P) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real {x | Rbar x ∈ Set.Icc
          (Rhat x - z * √(max (V x) 0 / ((K : ℝ) * b))) (Rhat x + z * √(max (V x) 0 / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C * ℓ ^ 4 / √((K : ℝ) * b) :=
  CVNet.any_learner_ci_spelled K hK A₀ c₀ Cω hc

end CVNet
end

/-! ## Stable training for any number of steps -/

section
namespace CVNet

/-- Coverage after training of any length, without refitting a model. `S : GDSpec Z Θ E K b` is a
gradient method in which every example enters through a linear reading of the parameters of
dimension at most `m`. `S.StableTraining P T A ϱ Cx Cω Λ m` collects the assumptions: no
momentum; the training gradient and the score, as functions of the reading, have derivatives up
to order three bounded by `A`; the readings are sub-Gaussian with constant `Cx`; and, on an event
of probability at least `1 - Cω n⁻⁸`, the data matrix has operator norm at most `ϱ √n` and
training is stable: after deleting at most two points, the effects of a small change at one step
on all later steps, times the step sizes, add up to at most `Λ`. `S.tangentVhat T` is computed
from the data and the `K` stored training runs. If the true variance is at least `c₀ > 0`, the
interval `R̂ ± z √(V/n)` covers the average risk of the `K` models with probability within `C Λ⁴⁴
(log (e n (T + 1)))¹² / √n` of `1 - α`. The constant `C` does not depend on the number of steps
`T`, the step sizes, the batches, the starting point, the number of parameters or the law of the
data. Ridge-type heads and training with bounded total step size are stable
(`CVNet.ridge_head_interval`, `CVNet.bounded_time_interval`).

In the library: `CVNet.stable_training_interval_without_retraining` in `CVNet.StableTraining.TangentInterval`. -/
theorem _root_.Headline.stable_training (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |(sampleLaw K b P).real
              {x | |√((K : ℝ) * b) * ((S.toCV T).Rhat x - (S.toCV T).Rbar P x)| ≤ z * √(S.tangentVhat T x)} - (1 - α)|
            ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) :=
  CVNet.stable_training_interval_without_retraining K hK A ϱ Cx Cω c₀ m hc

end CVNet
end

section
namespace CVNet

/-- The same class of training runs, read with two passes per fold and one round of random signs.
The interval adds to `D̂` a reading of the cross-fold covariance that costs one forward and one
backward pass along each stored run; its coverage error tends to zero at a rate that does not
depend on the number of steps except through logarithms.

In the library: `CVNet.stable_training_one_round_interval` in `CVNet.StableTraining.TwoPassRates`. -/
theorem _root_.Headline.stable_training_one_round (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m →
        (sampleLaw K b P).real {x | ¬ ∀ k, S.StableSteps T Λ x k} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P →
        ∀ h : ℕ, ((K : ℝ) * b) ^ ((1 : ℝ) / 3) ≤ h → (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ ((1 : ℝ) / 3) → h ≤ b →
        ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h 1)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √(S.twoPassVhat T h q.1 q.2)} - (1 - α)|
            ≤ C * Λ ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((K : ℝ) * b) ^ ((1 : ℝ) / 3) :=
  CVNet.stable_training_one_round_interval K hK A ϱ Cx Cω c₀ m hc

end CVNet
end

section
namespace Freeze

/-- **Contractive training at a fixed batch and step size, written out.** For every number of steps
`T`, every batch size and every sample size, the cross-fold covariance `C_n`, the part of the
variance that the textbook interval leaves out, satisfies `|C_n| ≤ (4 K / n) (Λ η G₀ / (1 -
ϱ))²`. For every sample the same bound holds for its reading from deletions, `Q(d) = n⁻¹ ∑ d_{pq}
d_{qp}` over all pairs in different folds, and for `Q(P_b d)`, where the table is centred inside
the folds.

* `batch`, `θ₀`: batches and starting values are fixed before the data are seen; fold `k` is
  trained on points outside fold `k` only (`houtside`).
* `step k t S x θ`: the parameters after step `t` of fold `k` from `θ`, when the gradient terms
  of the examples in `S` are kept. Masking the examples of `M` means running with `batch k t \
  M`; the number of steps and the denominators stay the same. A step reads the kept examples only
  (`hreads`).
* `hinit`, `hmaps`, `hcontr`: the set `Θ₀` contains the starting values, and every step, also
  with one example masked, maps `Θ₀` into itself and contracts distances by the factor `ϱ < 1`,
  for all data.
* `hmask`: masking one example of a batch moves that step by at most `η G₀ / |batch|` on `Θ₀`.
* `hψb`, `hψl`: on `Θ₀` the score is bounded by `A₀` and Lipschitz in the parameters with
  constant `Λ`.
* `θ x k M t`: parameters of fold `k` after `t` steps with the examples of `M` masked.
* `J x p`: score at the held-out point `p` minus the risk of the same model at a new point.
* `d`, `dc`: changes of the held-out scores when one training point is masked, and the same table
  centred inside the folds (`P_b`).

In the library: `Freeze.constant_step` in `Freeze.ConstantStep`. -/
theorem _root_.Headline.constant_step (K b : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) {Z : Type u} {Θ : Type v} [MeasurableSpace Z]
    [MeasurableSpace Θ] [PseudoMetricSpace Θ] (P : Measure Z) [IsProbabilityMeasure P]
    (T : ℕ) (θ₀ : Fin K → Θ) (batch : Fin K → ℕ → Finset (Fin K × Fin b))
    (houtside : ∀ k t, ∀ p ∈ batch k t, p.1 ≠ k)
    (step : Fin K → ℕ → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Θ → Θ)
    (hreads : ∀ k t S x x', (∀ p ∈ S, x p = x' p) → step k t S x = step k t S x')
    (hmeas : ∀ k t S, Measurable fun q : (Fin K × Fin b → Z) × Θ => step k t S q.1 q.2)
    (ψ : Θ → Z → ℝ) (hψm : Measurable fun q : Θ × Z => ψ q.1 q.2)
    (Θ₀ : Set Θ) (ϱ η G₀ Λ A₀ : ℝ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (hη : 0 ≤ η) (hG : 0 ≤ G₀) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A₀)
    (hinit : ∀ k, θ₀ k ∈ Θ₀)
    (hmaps : ∀ k, ∀ t < T, ∀ x M, M.card ≤ 1 → ∀ θ ∈ Θ₀, step k t (batch k t \ M) x θ ∈ Θ₀)
    (hcontr : ∀ k, ∀ t < T, ∀ x M, M.card ≤ 1 → ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀,
      dist (step k t (batch k t \ M) x θ) (step k t (batch k t \ M) x θ') ≤ ϱ * dist θ θ')
    (hmask : ∀ k, ∀ t < T, ∀ x, ∀ j ∈ batch k t, ∀ θ ∈ Θ₀,
      dist (step k t (batch k t) x θ) (step k t (batch k t \ {j}) x θ) ≤ η * G₀ / (batch k t).card)
    (hψb : ∀ θ ∈ Θ₀, ∀ ζ, |ψ θ ζ| ≤ A₀)
    (hψl : ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, ∀ ζ, |ψ θ ζ - ψ θ' ζ| ≤ Λ * dist θ θ')
    -- the trained parameters
    (θ : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → ℕ → Θ)
    (hθ0 : ∀ x k M, θ x k M 0 = θ₀ k)
    (hθ1 : ∀ x k M t, θ x k M (t + 1) = step k t (batch k t \ M) x (θ x k M t))
    -- centred held-out scores, deletion table, centred deletion table
    (J : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ)
    (hJ : ∀ x p, J x p = ψ (θ x p.1 ∅ T) (x p) - ∫ ζ, ψ (θ x p.1 ∅ T) ζ ∂P)
    (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ)
    (hd : ∀ x p q, d x p q = if p.1 = q.1 then 0 else ψ (θ x p.1 ∅ T) (x p) - ψ (θ x p.1 {q} T) (x p))
    (hdc : ∀ x p q, dc x p q
      = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) :
    |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else
        ∫ x, J x p * J x q ∂(Measure.pi fun _ : Fin K × Fin b => P)) / ((K : ℝ) * b)|
        ≤ 4 * K / ((K : ℝ) * b) * (Λ * η * G₀ / (1 - ϱ)) ^ 2
    ∧ ∀ x : Fin K × Fin b → Z,
        |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else d x p q * d x q p) / ((K : ℝ) * b)|
          ≤ 4 * K / ((K : ℝ) * b) * (Λ * η * G₀ / (1 - ϱ)) ^ 2
        ∧ |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)|
          ≤ 4 * K / ((K : ℝ) * b) * (Λ * η * G₀ / (1 - ϱ)) ^ 2 :=
  Freeze.constant_step K b hK hb P T θ₀ batch houtside step hreads hmeas ψ hψm Θ₀ ϱ η G₀ Λ A₀ hϱ0 hϱ1 hη hG hΛ hA hinit hmaps hcontr hmask hψb hψl θ hθ0 hθ1 J hJ d dc hd hdc

end Freeze
end

section
namespace Freeze

/-- **Contractive training at a fixed batch and step size: coverage of the standard interval, written
out.** The standard interval `Rhat ± z √(V / n)`, with `V` the average of the within-fold sample
variances, covers the average risk `Rbar` of the `K` trained models with error at most `C
n^{-1/2} (1 + K B log (e n) / (1 - ϱ))`, at every level, for every number of steps `T`, every
sample size `n = K b` and all batches of at most `B` points.

* `batch`, `θ₀`: batches and starting values are fixed before the data are seen; fold `k` is
  trained on points outside fold `k` only.
* `step k t S x θ`: the parameters after step `t` of fold `k` from `θ`, with the gradient terms
  of the examples in `S`; a step reads the examples of `S` only. The training uses `S = batch k
  t`.
* `Θ₀`: contains the starting values, has diameter at most `R₁`, and every step maps it into
  itself and contracts distances by the factor `ϱ < 1`, for all data.
* `ψ`: the score; on `Θ₀` it is bounded by `A₀` and Lipschitz in the parameters with constant
  `Λ`, and its variance at a new point is at least `c₀`.
* `θ x k t`: parameters of fold `k` after `t` steps.
* `C` depends on `K`, `A₀`, `c₀` and on the bound `D₁` for `Λ R₁` only.

In the library: `Freeze.constant_step_coverage` in `Freeze.ConstantStepCoverage`. -/
theorem _root_.Headline.constant_step_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ D₁ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (Θ : Type v) [MeasurableSpace Θ] [PseudoMetricSpace Θ]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    -- preset batches outside the fold, steps that read their batch only, measurability
    ∀ (T : ℕ) (θ₀ : Fin K → Θ) (batch : Fin K → ℕ → Finset (Fin K × Fin b))
      (step : Fin K → ℕ → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Θ → Θ) (ψ : Θ → Z → ℝ),
      (∀ k t, ∀ p ∈ batch k t, p.1 ≠ k) →
      (∀ k t S x x', (∀ p ∈ S, x p = x' p) → step k t S x = step k t S x') →
      (∀ k t S, Measurable fun q : (Fin K × Fin b → Z) × Θ => step k t S q.1 q.2) →
      (Measurable fun q : Θ × Z => ψ q.1 q.2) →
    ∀ (Θ₀ : Set Θ) (ϱ Λ R₁ : ℝ) (B : ℕ), 0 ≤ ϱ → ϱ < 1 → 0 ≤ Λ → Λ * R₁ ≤ D₁ → 1 ≤ B →
      -- the set `Θ₀`: starting values, invariance, contraction, diameter
      (∀ k, θ₀ k ∈ Θ₀) →
      (∀ k, ∀ t < T, ∀ x, ∀ θ ∈ Θ₀, step k t (batch k t) x θ ∈ Θ₀) →
      (∀ k, ∀ t < T, ∀ x, ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀,
        dist (step k t (batch k t) x θ) (step k t (batch k t) x θ') ≤ ϱ * dist θ θ') →
      (∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, dist θ θ' ≤ R₁) →
      (∀ k, ∀ t < T, (batch k t).card ≤ B) →
      -- the score: bounded, Lipschitz, variance bounded below
      (∀ θ ∈ Θ₀, ∀ ζ, |ψ θ ζ| ≤ A₀) →
      (∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, ∀ ζ, |ψ θ ζ - ψ θ' ζ| ≤ Λ * dist θ θ') →
      (∀ θ ∈ Θ₀, c₀ ≤ ∫ ζ, (ψ θ ζ - ∫ ζ', ψ θ ζ' ∂P) ^ 2 ∂P) →
    -- the trained parameters
    ∀ θ : (Fin K × Fin b → Z) → Fin K → ℕ → Θ, (∀ x k, θ x k 0 = θ₀ k) →
      (∀ x k t, θ x k (t + 1) = step k t (batch k t) x (θ x k t)) →
    -- the cross-validation estimate, its target, the average of the within-fold sample variances
    ∀ Rhat Rbar V : (Fin K × Fin b → Z) → ℝ,
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, ψ (θ x p.1 T) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, ψ (θ x k T) ζ ∂P) / K) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (ψ (θ x k T) (x (k, i))
        - (∑ u : Fin b, ψ (θ x k T) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real
          {x | Rbar x ∈ Set.Icc (Rhat x - z * √(V x / ((K : ℝ) * b))) (Rhat x + z * √(V x / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C / √((K : ℝ) * b) * (1 + K * B * Real.log (Real.exp 1 * ((K : ℝ) * b)) / (1 - ϱ)) :=
  Freeze.constant_step_coverage K hK A₀ c₀ D₁ hc

end Freeze
end

/-! ## Choices made during training: stopping times and tuned quantities -/

section
namespace Freeze

/-- **Coverage when tuned quantities are kept fixed in the deletions, written out.** No definition of
the library appears in the statement. `n = K b`; points are indexed by pairs (fold, position in
the fold).

* `tune x k B`: the quantity chosen on the training data of fold `k` without the points of `B`,
  in a convex set `H₀` of a Hilbert space `H` of any dimension. `e x k B h ζ`: loss at `ζ` of the
  model trained on the same data with the quantity set to `h`. The learner is `e x k B (tune x k
  B)`.
* `G`: event of probability at least `1 - Cω / n⁸` on which the following conditions hold. (F1)
  at every fixed `h`: one deletion moves each held-out loss by at most `ℓ / √n`, and for each
  fold the tables of first- and second-order deletion differences have operator norm at most `ℓ`.
  (F2) `h ↦ e x k B h (x p)` is differentiable with gradient `g x p B h`, bounded by `ℓ` and
  Lipschitz with constant `ℓ`, and one deletion moves the gradient by at most `ℓ / √n`. (F3)
  deleting the training points one at a time moves the chosen quantity by at most `λ² / n` in
  total squared length, also after one point has been deleted; the array of its second-order
  deletion differences has operator norm at most `λ₂ / √n`.
* `d`: the frozen table. The deleted point is left out of the training, the quantity keeps its
  full-data value `tune x k ∅`. `dc`: the table centred inside the folds. `V`: the variance
  estimate computed from it.

Conclusion: the interval `Rhat ± z √(V / n)` covers the average risk `Rbar` of the `K` models
with error at most `C (ℓ (λ² + λ₂))⁴ / √n`, at every level; `C` depends on `K`, `A₀`, `c₀`, `Cω`
only.

In the library: `Freeze.frozen_coverage` in `Freeze.FrozenCoverage`. -/
theorem _root_.Headline.frozen_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (H : Type v) [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] (b : ℕ), 2 ≤ b →
    ∀ (e : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → H → Z → ℝ)
      (tune : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → H),
      -- both stages read the points outside fold `k` and outside `B` only
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) →
          e x k B = e x' k B' ∧ tune x k B = tune x' k B') →
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)),
        Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k B (tune q.1 k B) q.2) →
      -- bounded losses
      (∀ x k B ζ, |e x k B (tune x k B) ζ| ≤ A₀) →
    ∀ ℓ lam lam₂ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 → 1 ≤ lam → 1 ≤ lam₂ →
    ∀ H₀ : Set H, Convex ℝ H₀ →
    -- the event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      (∀ x ∈ G, ∀ (k : Fin K) (B : Finset (Fin K × Fin b)), B.card ≤ 2 → tune x k B ∈ H₀) →
      -- (F1) the learner at fixed values of the quantity
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 → ∀ h ∈ H₀,
        |e x p.1 B h (x p) - e x p.1 (insert j B) h (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K), ∀ h ∈ H₀, ∀ c : Fin K × Fin b → ℝ,
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (e x k ∅ h (x (k, i)) - e x k {r} h (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      (∀ x ∈ G, ∀ (k : Fin K), ∀ h ∈ H₀, ∀ c : Fin K × Fin b → ℝ,
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r * (e x k ∅ h (x (k, i))
              - e x k {q} h (x (k, i)) - e x k {r} h (x (k, i)) + e x k {r, q} h (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
    -- (F2) smoothness in the quantity
    ∀ g : (Fin K × Fin b → Z) → Fin K × Fin b → Finset (Fin K × Fin b) → H → H,
      (∀ x ∈ G, ∀ (p : Fin K × Fin b) (B : Finset (Fin K × Fin b)), B.card ≤ 2 → ∀ h ∈ H₀,
        HasGradientWithinAt (fun u => e x p.1 B u (x p)) (g x p B h) H₀ h ∧ ‖g x p B h‖ ≤ ℓ
          ∧ ∀ h' ∈ H₀, ‖g x p B h - g x p B h'‖ ≤ ℓ * ‖h - h'‖) →
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 → ∀ h ∈ H₀,
        ‖g x p B h - g x p (insert j B) h‖ ≤ ℓ / √((K : ℝ) * b)) →
      -- (F3) reaction of the quantity to one and two deletions
      (∀ x ∈ G, ∀ (k : Fin K) (B : Finset (Fin K × Fin b)), B.card ≤ 1 →
        ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), ‖tune x k B - tune x k (insert j B)‖ ^ 2
          ≤ lam ^ 2 / ((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            ‖∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q),
              c r • (tune x k ∅ - tune x k {q} - tune x k {r} + tune x k {r, q})‖ ^ 2
          ≤ lam₂ ^ 2 / ((K : ℝ) * b) * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
    -- the cross-validation estimate, its target, the frozen table, its centring, the variance estimate
    ∀ (Rhat Rbar V : (Fin K × Fin b → Z) → ℝ) (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ),
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, e x p.1 ∅ (tune x p.1 ∅) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, e x k ∅ (tune x k ∅) ζ ∂P) / K) →
      (∀ x p q, d x p q = if p.1 = q.1 then 0 else
        e x p.1 ∅ (tune x p.1 ∅) (x p) - e x p.1 {q} (tune x p.1 ∅) (x p)) →
      (∀ x p q, dc x p q = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (e x k ∅ (tune x k ∅) (x (k, i))
              - (∑ u : Fin b, e x k ∅ (tune x k ∅) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K
          + (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)) →
      -- the true variance is bounded below
      c₀ ≤ ((K : ℝ) * b) * ∫ x, (Rhat x - Rbar x) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => P) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real {x | Rbar x ∈ Set.Icc
          (Rhat x - z * √(max (V x) 0 / ((K : ℝ) * b))) (Rhat x + z * √(max (V x) 0 / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C * (ℓ * (lam ^ 2 + lam₂)) ^ 4 / √((K : ℝ) * b) :=
  Freeze.frozen_coverage K hK A₀ c₀ Cω hc

end Freeze
end

section
namespace Freeze

/-- **Coverage for any stopping rule, written out.** No definition of the library appears in the
statement. `n = K b`; points are indexed by pairs (fold, position in the fold).

* `e x k B t ζ`: loss at `ζ` of the model of fold `k` trained on the sample `x` without fold `k`
  and without the points of `B`, when the tuned quantity (for example the stopping time) is `t`.
  The set `𝒯` of possible values is arbitrary.
* `stop x k`: value chosen in fold `k`, by any rule that reads the training data of the fold
  only.
* `t₀ k`, `W k`: a value and a window that do not depend on the data.
* `G`: event of probability at least `1 - Cω / n⁸` on which the conditions hold. Preset value:
  with the quantity fixed at `t₀`, one deletion moves each held-out loss by at most `ℓ / √n`, and
  for each fold the tables of first- and second-order deletion differences have operator norm at
  most `ℓ`. Window: for `t` in the window, each held-out loss is within `ϱ` of its value at `t₀`,
  and the effect of one deletion is within `ϱ ℓ / √n` of the effect at `t₀`.
* `ε₁`: bound on the probability that the rule leaves the window of a given fold.
* `d`: the frozen table. The deleted point is left out of the training and the chosen value `stop
  x k` is kept. `dc`: the table centred inside the folds. `V`: the variance estimate computed
  from it.

Conclusion: the interval `Rhat ± z √(V / n)` covers the average risk `Rbar` of the `K` models
with error at most `C (ℓ⁴ / √n + ℓ² ϱ + ε₁)`, at every level; `C` depends on `K`, `A₀`, `c₀`,
`Cω` only.

In the library: `Freeze.any_stopping_rule` in `Freeze.StoppingRule`. -/
theorem _root_.Headline.any_stopping_rule (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    ∀ (𝒯 : Type v) (e : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → 𝒯 → Z → ℝ)
      (stop : (Fin K × Fin b → Z) → Fin K → 𝒯) (t₀ : Fin K → 𝒯) (W : Fin K → Set 𝒯),
      -- the models of fold `k` read the points outside fold `k` and outside `B` only; the rule reads the training data
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) →
          e x k B = e x' k B') →
      (∀ (k : Fin K) (x x' : Fin K × Fin b → Z), (∀ p : Fin K × Fin b, p.1 ≠ k → x p = x' p) → stop x k = stop x' k) →
      -- measurability
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)), Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k B (t₀ k) q.2) →
      (∀ k : Fin K, Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k ∅ (stop q.1 k) q.2) →
      (∀ k : Fin K, MeasurableSet {x : Fin K × Fin b → Z | stop x k ∈ W k}) →
      -- bounded losses
      (∀ x k B ζ, |e x k B (t₀ k) ζ| ≤ A₀) → (∀ x k ζ, |e x k ∅ (stop x k) ζ| ≤ A₀) →
    ∀ ℓ ϱ ε₁ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 → 0 ≤ ϱ →
    -- the event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- the learner with the preset value: one deletion, first-order table, second-order table
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |e x p.1 B (t₀ p.1) (x p) - e x p.1 (insert j B) (t₀ p.1) (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (e x k ∅ (t₀ k) (x (k, i)) - e x k {r} (t₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r * (e x k ∅ (t₀ k) (x (k, i))
              - e x k {q} (t₀ k) (x (k, i)) - e x k {r} (t₀ k) (x (k, i)) + e x k {r, q} (t₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      -- inside the window the losses and the effects of one deletion are close to those at the preset value
      (∀ x ∈ G, ∀ p : Fin K × Fin b, ∀ t ∈ W p.1, |e x p.1 ∅ t (x p) - e x p.1 ∅ (t₀ p.1) (x p)| ≤ ϱ) →
      (∀ x ∈ G, ∀ p j : Fin K × Fin b, p.1 ≠ j.1 → ∀ t ∈ W p.1,
        |(e x p.1 ∅ t (x p) - e x p.1 {j} t (x p)) - (e x p.1 ∅ (t₀ p.1) (x p) - e x p.1 {j} (t₀ p.1) (x p))|
          ≤ ϱ * ℓ / √((K : ℝ) * b)) →
      -- the rule leaves the window with probability at most `ε₁`
      (∀ k : Fin K, (Measure.pi fun _ : Fin K × Fin b => P).real {x | stop x k ∉ W k} ≤ ε₁) →
    -- the cross-validation estimate, its target, the frozen table, its centring, the variance estimate
    ∀ (Rhat Rbar V : (Fin K × Fin b → Z) → ℝ) (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ),
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, e x p.1 ∅ (stop x p.1) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, e x k ∅ (stop x k) ζ ∂P) / K) →
      (∀ x p q, d x p q = if p.1 = q.1 then 0 else e x p.1 ∅ (stop x p.1) (x p) - e x p.1 {q} (stop x p.1) (x p)) →
      (∀ x p q, dc x p q = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (e x k ∅ (stop x k) (x (k, i))
              - (∑ u : Fin b, e x k ∅ (stop x k) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K
          + (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)) →
      -- the true variance is bounded below
      2 * c₀ ≤ ((K : ℝ) * b) * ∫ x, (Rhat x - Rbar x) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => P) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real {x | Rbar x ∈ Set.Icc
          (Rhat x - z * √(max (V x) 0 / ((K : ℝ) * b))) (Rhat x + z * √(max (V x) 0 / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁) :=
  Freeze.any_stopping_rule K hK A₀ c₀ Cω hc

end Freeze
end

section
namespace Freeze

/-- **Coverage for early stopping by any rule, conditions along the path, written out.** No
definition of the library appears in the statement. `n = K b`; points are indexed by pairs (fold,
position in the fold).

* `e x k B s ζ`: loss at `ζ` of the model of fold `k` at checkpoint `s ∈ {0, …, T}`, trained on
  the sample `x` without fold `k` and without the points of `B`.
* `stop x k`: checkpoint chosen in fold `k`, by any rule that reads the training data of the fold
  only.
* `s₀ k`: a checkpoint that does not depend on the data. The rule stops farther than `ω T` from
  it with probability at most `ε₁`.
* `G`: event of probability at least `1 - Cω / n⁸` on which the conditions hold. At the preset
  checkpoint: one deletion moves each held-out loss by at most `ℓ / √n`, and the tables of first-
  and second-order deletion differences of each fold have operator norm at most `ℓ`. Along the
  path: one step moves each held-out loss by at most `ℓ / T`, and the effect of one deletion by
  at most `ℓ / (T √n)`.
* `d`: the frozen table. The deleted point is left out of the training and the chosen checkpoint
  `stop x k` is kept. `dc`: the table centred inside the folds. `V`: the variance estimate
  computed from it.

Conclusion: the interval `Rhat ± z √(V / n)` covers the average risk `Rbar` of the `K` stopped
models with error at most `C (ℓ⁴ / √n + ℓ³ ω + ε₁)`, at every level; `C` depends on `K`, `A₀`,
`c₀`, `Cω` only.

In the library: `Freeze.any_stopping_time` in `Freeze.StoppingTime`. -/
theorem _root_.Headline.any_stopping_time (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    ∀ (T : ℕ), 0 < T →
    ∀ (e : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → ℕ → Z → ℝ)
      (stop : (Fin K × Fin b → Z) → Fin K → ℕ) (s₀ : Fin K → ℕ),
      -- the models of fold `k` read the points outside fold `k` and outside `B` only; the rule reads the training data
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) →
          e x k B = e x' k B') →
      (∀ (k : Fin K) (x x' : Fin K × Fin b → Z), (∀ p : Fin K × Fin b, p.1 ≠ k → x p = x' p) → stop x k = stop x' k) →
      -- measurability, bounded losses, range of the checkpoints
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)) (s : ℕ), Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k B s q.2) →
      (∀ k : Fin K, Measurable fun x : Fin K × Fin b → Z => stop x k) →
      (∀ x k B s ζ, |e x k B s ζ| ≤ A₀) → (∀ x k, stop x k ≤ T) → (∀ k, s₀ k ≤ T) →
    ∀ ℓ ω ε₁ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 → 0 ≤ ω →
    -- the event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- the preset checkpoint: one deletion, first-order table, second-order table
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |e x p.1 B (s₀ p.1) (x p) - e x p.1 (insert j B) (s₀ p.1) (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (e x k ∅ (s₀ k) (x (k, i)) - e x k {r} (s₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r * (e x k ∅ (s₀ k) (x (k, i))
              - e x k {q} (s₀ k) (x (k, i)) - e x k {r} (s₀ k) (x (k, i)) + e x k {r, q} (s₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      -- the path: change of a held-out loss, and of the effect of one deletion on it, in one step
      (∀ x ∈ G, ∀ p : Fin K × Fin b, ∀ s < T, (T : ℝ) * |e x p.1 ∅ (s + 1) (x p) - e x p.1 ∅ s (x p)| ≤ ℓ) →
      (∀ x ∈ G, ∀ p j : Fin K × Fin b, p.1 ≠ j.1 → ∀ s < T,
        (T : ℝ) * |(e x p.1 ∅ (s + 1) (x p) - e x p.1 {j} (s + 1) (x p)) - (e x p.1 ∅ s (x p) - e x p.1 {j} s (x p))|
          ≤ ℓ / √((K : ℝ) * b)) →
      -- the rule stops far from the preset checkpoint with probability at most `ε₁`
      (∀ k : Fin K, (Measure.pi fun _ : Fin K × Fin b => P).real {x | ω * T < |(stop x k : ℝ) - s₀ k|} ≤ ε₁) →
    -- the cross-validation estimate, its target, the frozen table, its centring, the variance estimate
    ∀ (Rhat Rbar V : (Fin K × Fin b → Z) → ℝ) (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ),
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, e x p.1 ∅ (stop x p.1) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, e x k ∅ (stop x k) ζ ∂P) / K) →
      (∀ x p q, d x p q = if p.1 = q.1 then 0 else e x p.1 ∅ (stop x p.1) (x p) - e x p.1 {q} (stop x p.1) (x p)) →
      (∀ x p q, dc x p q = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (e x k ∅ (stop x k) (x (k, i))
              - (∑ u : Fin b, e x k ∅ (stop x k) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K
          + (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)) →
      -- the true variance is bounded below
      2 * c₀ ≤ ((K : ℝ) * b) * ∫ x, (Rhat x - Rbar x) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => P) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real {x | Rbar x ∈ Set.Icc
          (Rhat x - z * √(max (V x) 0 / ((K : ℝ) * b))) (Rhat x + z * √(max (V x) 0 / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 3 * ω + ε₁) :=
  Freeze.any_stopping_time K hK A₀ c₀ Cω hc

end Freeze
end

/-! ## One more fit planned in advance is never too short on average -/

section
namespace Reciprocity

/-- **A second split never gives too short an error bar on average.** The learner `loss u S z` is
symmetric in its training rows `S`, uses one seed `u` for all fits, and is square integrable at
training size `L = (K - 1) b`. After `K`-fold cross-validation the rows are split once more,
independently of the data and of the seed: `N v` is a new held-out set that takes `b / K` rows
from every old fold. One more model is trained on the other `L` rows. `e ω p` is the usual
held-out loss at the row `p`, `e' ω p` the loss of the new model. `Dhat` is the usual variance
estimate, the average within-fold sample variance of `e`. `Shat` is `L / (2 h)`, with
`h = b - b / K`, times the average over the folds of the sample variance of `e - e'` on the rows
that both models have not seen. Then `Dhat + Shat` is integrable. Let `R c` be the covariance at
a new row of the centred losses of two models that share `c` training rows. The mean of `Dhat` is
`R L`, the mean of `Shat` is `L / h` times the drop of `R` over its last `h` steps, and the mean
of the sum is at least the variance of `√n (Rhat - Rbar)`. No stability is assumed and the law of
the second split is arbitrary.

In the library: `Reciprocity.swap_never_short` in `Reciprocity.HeadlineSwap`. -/
theorem _root_.Headline.swap_never_short {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b) (hh : h = b - b / K)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ ω, Shat ω = L / (2 * h) * ((∑ k, (∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω p - e' ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω q - e' ω q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1)) / K)) :
    Integrable (fun ω => Dhat ω + Shat ω) ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = R L ∧
    ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = L / h * (R L - R (L - h)) ∧
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod (ν.prod ρ)]
      ≤ ∫ ω, (Dhat ω + Shat ω) ∂(Measure.pi fun _ => P).prod (ν.prod ρ) :=
  Reciprocity.swap_never_short P ν ρ K b L h hK hKb hb hL hh loss hmeas hsq g hg R hR N hNm hN e e' he he' Rhat Rbar Dhat Shat hRhat hRbar hDhat hShat

end Reciprocity
end

section
namespace Reciprocity

/-- **Any second split of the rows.** As in `Headline.slope_times_reciprocity_own_seeds`, the
model may depend on the order of its training rows, `u` is shared by all fits, every fit draws
its own `w`, and only the loss averaged over `w` is assumed not to depend on the order (`hsym`).
(`w` with a single value gives one common seed and a symmetric learner.) The number of folds need
not divide the fold size and the second split need not be balanced over the first: `N v` is any
new held-out set of `b` rows, drawn independently of the data and of the seeds, for instance one
fold of an ordinary second round of `K`-fold cross-validation. It has `β (N v) k` rows in the old
fold `k`, and the new model shares all but `b - β (N v) k` training rows with the model of this
fold. As in `Headline.swap_never_short`, `e` is the usual held-out loss, `e'` the loss of the new
model and `Dhat` the usual variance estimate. `Shat` is a weighted average over the old folds of
`L / (2 (b - β))` times the sample variance of `e - e'` on the `β` rows that both models have not
seen. The weights `r` are nonnegative, sum to one, may depend on the split, and vanish for folds
with `β < 2` or `β = b`. Then `Dhat + Shat` is integrable and its mean is at least the variance
of `√n (Rhat - Rbar)`. No stability is assumed.

In the library: `Reciprocity.any_second_split_never_short_own_seeds` in `Reciprocity.HeadlineOwnAnySplit`. -/
theorem _root_.Headline.any_second_split_never_short_own_seeds {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒱] (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (κ : Measure 𝒲) [IsProbabilityMeasure κ] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hN : ∀ v, (N v).card = b)
    (β : Finset (Fin K × Fin b) → Fin K → ℕ) (hβ : ∀ s k, β s k = (s.filter fun q => q.1 = k).card)
    (r : Finset (Fin K × Fin b) → Fin K → ℝ) (hr0 : ∀ v k, 0 ≤ r (N v) k) (hr1 : ∀ v, ∑ k, r (N v) k = 1)
    (hr : ∀ v k, r (N v) k ≠ 0 → 2 ≤ β (N v) k ∧ β (N v) k < b)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱))
    (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod κ)).prod ρ))
    (e e' : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u w w' v p, e (x, (u, w, w'), v) p = loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (he' : ∀ x u w w' v p, e' (x, (u, w, w'), v) p = loss (u, w') ((ord (univ \ N v)).map x) (x p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u w w' v, Rbar (x, (u, w, w'), v)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ x s v, Shat (x, s, v) = ∑ k, r (N v) k * (L / (2 * ((b : ℝ) - β (N v) k))
        * ((∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) p - e' (x, s, v) p
          - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) q - e' (x, s, v) q)) / β (N v) k) ^ 2) / ((β (N v) k : ℝ) - 1)))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ :=
  Reciprocity.any_second_split_never_short_own_seeds P ν κ ρ K b L hK hb hL loss hsym hmeas hsq ord hord N hNm hN β hβ r hr0 hr1 hr μ hμ e e' he he' Rhat Rbar Dhat Shat hRhat hRbar hDhat hShat

end Reciprocity
end

section
namespace Reciprocity

/-- **One more fit when every fit draws the same places of its training list.** The random state
has two parts, and both are shared by all fits: `t` is a list of `B` places between `1` and `L`,
and `s` is any further randomness, such as initial weights. The model is `fit s d`, where `d` is
the list of rows that stand at the places `t` of the training list; `ord S` lists the training
rows `S`. This is a bagged ensemble, a forest or a network trained by minibatches with a fixed
random state. The one symmetry that is assumed is `hτ`: the law of `t` does not change when the
places are renamed. It holds for draws with replacement (`Reciprocity.renamed_draws`), for
subsamples and for shuffles. `N v` is any new held-out set of `b` rows, drawn independently of
the data and of the random state, with `β (N v) k` rows in the old fold `k`. `e` is the usual
held-out loss, `e'` the loss of the new model, `Dhat` the average within-fold sample variance of
`e`, and `Shat` a weighted average over the old folds of `L / (2 (b - β))` times the sample
variance of `e - e'` on the `β` rows that both models have not seen, with weights `r` that vanish
for folds with `β < 2` or `β = b`. Then `Dhat + Shat` is integrable and its mean is at least the
variance of `√n (Rhat - Rbar)`. No stability is assumed.

In the library: `Reciprocity.any_second_split_never_short_same_draws` in `Reciprocity.HeadlineSameDraws`. -/
theorem _root_.Headline.any_second_split_never_short_same_draws {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L B : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b)
    (τ : Measure (Fin B → Fin L)) [IsProbabilityMeasure τ]
    (hτ : ∀ σ : Equiv.Perm (Fin L), MeasurePreserving (fun (t : Fin B → Fin L) j => σ (t j)) τ τ)
    (fit : 𝒰 → (Fin B → Z) → Z → ℝ) (hmeas : Measurable fun q : 𝒰 × (Fin B → Z) × Z => fit q.1 q.2.1 q.2.2)
    (hsq : MemLp (fun q : (𝒰 × (Fin B → Fin L)) × (Fin L → Z) × Z => fit q.1.1 (fun j => q.2.1 (q.1.2 j)) q.2.2) 2
      ((ν.prod τ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ord : Finset (Fin K × Fin b) → Fin L → Fin K × Fin b) (hord : ∀ S, S.card = L → univ.image (ord S) = S)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hN : ∀ v, (N v).card = b)
    (β : Finset (Fin K × Fin b) → Fin K → ℕ) (hβ : ∀ s k, β s k = (s.filter fun q => q.1 = k).card)
    (r : Finset (Fin K × Fin b) → Fin K → ℝ) (hr0 : ∀ v k, 0 ≤ r (N v) k) (hr1 : ∀ v, ∑ k, r (N v) k = 1)
    (hr : ∀ v k, r (N v) k ≠ 0 → 2 ≤ β (N v) k ∧ β (N v) k < b)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin B → Fin L)) × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod τ).prod ρ))
    (e e' : (Fin K × Fin b → Z) × (𝒰 × (Fin B → Fin L)) × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x s t v p, e (x, (s, t), v) p = fit s (fun j => x (ord (univ.filter fun q => q.1 ≠ p.1) (t j))) (x p))
    (he' : ∀ x s t v p, e' (x, (s, t), v) p = fit s (fun j => x (ord (univ \ N v) (t j))) (x p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × (𝒰 × (Fin B → Fin L)) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x s t v, Rbar (x, (s, t), v)
      = (∑ k, ∫ ζ, fit s (fun j => x (ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) (t j))) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ x u v, Shat (x, u, v) = ∑ k, r (N v) k * (L / (2 * ((b : ℝ) - β (N v) k))
        * ((∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) p - e' (x, u, v) p
          - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) q - e' (x, u, v) q)) / β (N v) k) ^ 2) / ((β (N v) k : ℝ) - 1)))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ :=
  Reciprocity.any_second_split_never_short_same_draws P ν ρ K b L B hK hb hL τ hτ fit hmeas hsq ord hord N hNm hN β hβ r hr0 hr1 hr μ hμ e e' he he' Rhat Rbar Dhat Shat hRhat hRbar hDhat hShat

end Reciprocity
end

section
namespace Reciprocity

/-- **One planned refit never gives too short an error bar on average.** The learner `loss u S z`
is symmetric in its training rows `S`, uses one seed `u` for all fits, and is square integrable
at the training sizes `L = (K - 1) b` and `L - h`. Before the data are seen, a fold `k v` and
`h ≤ b` rows `G v` outside this fold are chosen, by any rule that is independent of the data and
of the seed. After `K`-fold cross-validation the model of fold `k v` is trained once more without
the rows `G v`, and `y ω i` is the change of the loss at the `i`-th held-out row of this fold.
`Dhat` is the usual variance estimate, the average within-fold sample variance of the held-out
losses `e`; `Shat` is `L / h` times the sample variance of `y`. Then `Dhat + Shat` is integrable
and its mean is at least the variance of `√n (Rhat - Rbar)`, where `Rhat` is the cross-validation
average and `Rbar` the mean risk of the `K` fold models. With `R c` the covariance at a new row
of the centred losses of two models that share `c` of their `L` training rows, the mean of `Dhat`
is `R L`, and the mean of `Shat` is at least `L / h` times `R L - R (L - h)`, which is what one
more fit from a second split reads in `Headline.swap_never_short`. No stability is assumed and
neither `h` nor `b` has to grow.

In the library: `Reciprocity.planned_refit_never_short` in `Reciprocity.HeadlineRefit`. -/
theorem _root_.Headline.planned_refit_never_short {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (hh : 1 ≤ h) (hhb : h ≤ b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (hmeas' : Measurable fun q : 𝒰 × (Fin (L - h) → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq' : MemLp (fun q : 𝒰 × (Fin (L - h) → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin (L - h) => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (k : 𝒱 → Fin K) (G : 𝒱 → Finset (Fin K × Fin b)) (hkG : ∀ l s, MeasurableSet {v | k v = l ∧ G v = s})
    (hG : ∀ v, (G v).card = h) (hGk : ∀ v, ∀ q ∈ G v, q.1 ≠ k v)
    (e : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (y : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin b → ℝ)
    (hy : ∀ ω i, y ω i = e ω (k ω.2.2, i)
      - loss ω.2.1 ((univ.filter fun q => q.1 ≠ k ω.2.2 ∧ q ∉ G ω.2.2).val.map ω.1) (ω.1 (k ω.2.2, i)))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ ω, Shat ω = L / h * ((∑ i, (y ω i - (∑ j, y ω j) / b) ^ 2) / (b - 1))) :
    Integrable (fun ω => Dhat ω + Shat ω) ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = R L ∧
    L / h * (R L - R (L - h)) ≤ ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) ∧
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod (ν.prod ρ)]
      ≤ ∫ ω, (Dhat ω + Shat ω) ∂(Measure.pi fun _ => P).prod (ν.prod ρ) :=
  Reciprocity.planned_refit_never_short P ν ρ K b L h hK hb hL hh hhb loss hmeas hsq hmeas' hsq' g hg R hR k G hkG hG hGk e he y hy Rhat Rbar Dhat Shat hRhat hRbar hDhat hShat

end Reciprocity
end

section
namespace Reciprocity

/-- **The reading of one more fit, for the difference of two learners.** Two learners `lossA` and
`lossB` are run on the same `K` folds, each symmetric in its training rows and square integrable
at training size `L = (K - 1) b`. They read one random element `u`, whose law is arbitrary, so
the two learners may use the same seed, independent seeds or dependent ones. After the
cross-validation the rows are split once more, independently of the data and of the seeds: `N v`
is a new held-out set that takes `b / K` rows from every old fold, and each learner is trained
once more on the other `L` rows. `e` is the difference of the two held-out losses at a row, `e'`
the difference of the losses of the two new models. `Δhat` is the average of `e`, and `Δbar` the
difference of the mean true risks of the `K` models of each learner. `Dhat` is the average
within-fold sample variance of `e`, and `Ghat` the average over the folds of half the sample
variance of `e - e'` on the `b / K` rows that no model involved has seen. Then `Δhat - Δbar` is
square integrable, `Dhat + K * Ghat` is integrable, and the mean of `Dhat + K * Ghat` is at least
the variance of `√n (Δhat - Δbar)`: on average the reading for the difference is not below the
true variance of the difference. No stability is assumed.

In the library: `Reciprocity.swap_never_short_difference` in `Reciprocity.HeadlineDifference`. -/
theorem _root_.Headline.swap_never_short_difference {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b)
    (lossA lossB : 𝒰 → Multiset Z → Z → ℝ)
    (hmeasA : Measurable fun q : 𝒰 × (Fin L → Z) × Z => lossA q.1 (univ.val.map q.2.1) q.2.2)
    (hmeasB : Measurable fun q : 𝒰 × (Fin L → Z) × Z => lossB q.1 (univ.val.map q.2.1) q.2.2)
    (hsqA : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => lossA q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (hsqB : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => lossB q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = lossA ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)
      - lossB ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = lossA ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p) - lossB ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Δhat Δbar Dhat Ghat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hΔhat : ∀ ω, Δhat ω = (∑ p, e ω p) / (K * b))
    (hΔbar : ∀ ω, Δbar ω = (∑ k, ∫ ζ, lossA ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K
      - (∑ k, ∫ ζ, lossB ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hGhat : ∀ ω, Ghat ω = (∑ k, (∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω p - e' ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω q - e' ω q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1) / 2) / K) :
    MemLp (fun ω => Δhat ω - Δbar ω) 2 ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    Integrable (fun ω => Dhat ω + K * Ghat ω) ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    Var[fun ω => √((K : ℝ) * b) * (Δhat ω - Δbar ω); (Measure.pi fun _ => P).prod (ν.prod ρ)]
      ≤ ∫ ω, (Dhat ω + K * Ghat ω) ∂(Measure.pi fun _ => P).prod (ν.prod ρ) :=
  Reciprocity.swap_never_short_difference P ν ρ K b L hK hKb hb hL lossA lossB hmeasA hmeasB hsqA hsqB N hNm hN e e' he he' Δhat Δbar Dhat Ghat hΔhat hΔbar hDhat hGhat

end Reciprocity
end

section
namespace Reciprocity

/-- **One more fit, with training-only rows, any second split, single shared rows and any
dependence between the seeds.** The rows are independent with law `P`. There are `K b + r` of
them: the design `v` gives `K` disjoint old folds `I v k` of `b` rows each, a new held-out set
`N v` of any `b` rows, and weights `w v k`; the old fits only train on the `r` rows outside the
old folds. `a v k` is the number of rows of the old fold `k` that the new held-out set contains.
The weights are nonnegative, vanish when `a v k` is `0` or `b`, and satisfy
`∑ k, w v k * (b - a v k) ≥ K b - b`. There are `K + 1` fits, the old ones `some k` and the new
one `none`, each on `m = (K - 1) b + r` rows. `fit t u y z` is the loss at the row `z` of the
`t`-th fit when its randomness is `u` and the rows `y 0, …, y (m - 1)` stand at the `m` places of
its training list; `ord S` lists the training rows `S`. One random element `u` carries the
randomness of all `K + 1` fits, so seeds, orders of presentation and minibatches of different
fits may be equal, independent or dependent in any way. Given the design `v` the law of `u` is
`κ v`; design and randomness together are independent of the data. The one assumption on the
randomness is `hlaw`: given the design, the random maps `(y, z) ↦ fit t u y z` of all fits have
the same law, and this law does not change when the training places are permuted
(`Headline.same_law_of_seed` gives the usual case). `e` is the held-out loss of the old models
and `e'` the loss of the new model. `Rhat` is the average of `e` over the `K b` scored rows,
`Rbar` the average true risk of the `K` old models, and `Dhat` the average within-fold sample
variance of `e`. `V k` is half the sample variance of `e - e'` on the rows that the old fold `k`
shares with the new held-out set; if there is one such row, it is half the square of `e - e'`.
Then for every design `(Rhat - Rbar) ^ 2` and `Dhat + ∑ k, w k * V k` are integrable given the
design, and `K b` times the mean of the first is at most the mean of the second. The same
inequality holds for the means over the design as well; both sides are nonnegative, and these
means are taken in `[0, ∞]`. No stability is assumed.

In the library: `Reciprocity.coupled_fits_never_short` in `Reciprocity.HeadlineCoupled`. -/
theorem _root_.Headline.coupled_fits_never_short {ι Z Ω 𝒱 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (κ : Kernel 𝒱 Ω) [IsMarkovKernel κ]
    (K b r m : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hι : Fintype.card ι = K * b + r) (hm : m = (K - 1) * b + r)
    -- the design
    (I : 𝒱 → Fin K → Finset ι) (N : 𝒱 → Finset ι) (w : 𝒱 → Fin K → ℝ)
    (hIm : ∀ k s, MeasurableSet {v | I v k = s}) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hwm : ∀ k, Measurable fun v => w v k)
    (hI : ∀ v k, (I v k).card = b) (hId : ∀ v k l, k ≠ l → Disjoint (I v k) (I v l))
    (hN : ∀ v, (N v).card = b)
    (a : 𝒱 → Fin K → ℕ) (ha : ∀ v k, a v k = (I v k ∩ N v).card)
    (hw0 : ∀ v k, 0 ≤ w v k) (hwz : ∀ v k, a v k = 0 ∨ a v k = b → w v k = 0)
    (hw : ∀ v, (K : ℝ) * b - b ≤ ∑ k, w v k * ((b : ℝ) - a v k))
    -- the fits
    (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ)
    (hmeas : ∀ t, Measurable fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2)
    (hsq : ∀ v t, MemLp (fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2) 2 ((κ v).prod ((Measure.pi fun _ : Fin m => P).prod P)))
    (hlaw : ∀ v t t' (σ : Equiv.Perm (Fin m)), IdentDistrib (fun u (q : (Fin m → Z) × Z) => fit t u (q.1 ∘ σ) q.2)
      (fun u (q : (Fin m → Z) × Z) => fit t' u q.1 q.2) (κ v) (κ v))
    (ord : Finset ι → Fin m → ι) (hord : ∀ S, S.card = m → univ.image (ord S) = S)
    -- what is computed from the data `x`, the design `v` and the randomness `u`
    (e : (ι → Z) × 𝒱 × Ω → Fin K → ι → ℝ) (e' : (ι → Z) × 𝒱 × Ω → ι → ℝ)
    (he : ∀ x v u k p, e (x, v, u) k p = fit (some k) u (x ∘ ord (univ \ I v k)) (x p))
    (he' : ∀ x v u p, e' (x, v, u) p = fit none u (x ∘ ord (univ \ N v)) (x p))
    (Rhat Rbar Dhat Shat : (ι → Z) × 𝒱 × Ω → ℝ) (V : (ι → Z) × 𝒱 × Ω → Fin K → ℝ)
    (hRhat : ∀ x v u, Rhat (x, v, u) = (∑ k, ∑ p ∈ I v k, e (x, v, u) k p) / (K * b))
    (hRbar : ∀ x v u, Rbar (x, v, u) = (∑ k, ∫ ζ, fit (some k) u (x ∘ ord (univ \ I v k)) ζ ∂P) / K)
    (hDhat : ∀ x v u, Dhat (x, v, u) = (∑ k, (∑ p ∈ I v k, (e (x, v, u) k p - (∑ q ∈ I v k, e (x, v, u) k q) / b) ^ 2) / (b - 1)) / K)
    (hV1 : ∀ x v u k, a v k = 1 → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p) ^ 2) / 2)
    (hV2 : ∀ x v u k, 2 ≤ a v k → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p
      - (∑ q ∈ I v k ∩ N v, (e (x, v, u) k q - e' (x, v, u) q)) / a v k) ^ 2) / (a v k - 1) / 2)
    (hShat : ∀ x v u, Shat (x, v, u) = ∑ k, w v k * V (x, v, u) k) :
    (∀ v, Integrable (fun q : (ι → Z) × Ω => (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2) ((Measure.pi fun _ => P).prod (κ v)) ∧
      Integrable (fun q : (ι → Z) × Ω => Dhat (q.1, v, q.2) + Shat (q.1, v, q.2)) ((Measure.pi fun _ => P).prod (κ v)) ∧
      K * b * ∫ q : (ι → Z) × Ω, (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2 ∂(Measure.pi fun _ => P).prod (κ v)
        ≤ ∫ q : (ι → Z) × Ω, (Dhat (q.1, v, q.2) + Shat (q.1, v, q.2)) ∂(Measure.pi fun _ => P).prod (κ v)) ∧
    ∫⁻ ω, ENNReal.ofReal (K * b * (Rhat ω - Rbar ω) ^ 2) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ)
      ≤ ∫⁻ ω, ENNReal.ofReal (Dhat ω + Shat ω) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ) :=
  Reciprocity.coupled_fits_never_short P ρ κ K b r m hK hb hι hm I N w hIm hNm hwm hI hId hN a ha hw0 hwz hw fit hmeas hsq hlaw ord hord e e' he he' Rhat Rbar Dhat Shat V hRhat hRbar hDhat hV1 hV2 hShat

end Reciprocity
end

section
namespace Reciprocity

/-- **The same with equal weights.** If the new held-out set meets every old fold, the weights
may all be one, and the reading is `Dhat + K * Ghat`, where `Ghat` is the average over the old
folds of `V k`. The setting is that of `Headline.coupled_fits_never_short`.

In the library: `Reciprocity.coupled_fits_never_short_equal_weights` in `Reciprocity.HeadlineCoupled`. -/
theorem _root_.Headline.coupled_fits_never_short_equal_weights {ι Z Ω 𝒱 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω]
    [MeasurableSpace 𝒱] (P : Measure Z) [IsProbabilityMeasure P] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (κ : Kernel 𝒱 Ω)
    [IsMarkovKernel κ] (K b r m : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hι : Fintype.card ι = K * b + r) (hm : m = (K - 1) * b + r)
    -- the design
    (I : 𝒱 → Fin K → Finset ι) (N : 𝒱 → Finset ι)
    (hIm : ∀ k s, MeasurableSet {v | I v k = s}) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hI : ∀ v k, (I v k).card = b) (hId : ∀ v k l, k ≠ l → Disjoint (I v k) (I v l))
    (hN : ∀ v, (N v).card = b)
    (a : 𝒱 → Fin K → ℕ) (ha : ∀ v k, a v k = (I v k ∩ N v).card) (ha1 : ∀ v k, 1 ≤ a v k)
    -- the fits
    (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ)
    (hmeas : ∀ t, Measurable fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2)
    (hsq : ∀ v t, MemLp (fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2) 2 ((κ v).prod ((Measure.pi fun _ : Fin m => P).prod P)))
    (hlaw : ∀ v t t' (σ : Equiv.Perm (Fin m)), IdentDistrib (fun u (q : (Fin m → Z) × Z) => fit t u (q.1 ∘ σ) q.2)
      (fun u (q : (Fin m → Z) × Z) => fit t' u q.1 q.2) (κ v) (κ v))
    (ord : Finset ι → Fin m → ι) (hord : ∀ S, S.card = m → univ.image (ord S) = S)
    -- what is computed from the data `x`, the design `v` and the randomness `u`
    (e : (ι → Z) × 𝒱 × Ω → Fin K → ι → ℝ) (e' : (ι → Z) × 𝒱 × Ω → ι → ℝ)
    (he : ∀ x v u k p, e (x, v, u) k p = fit (some k) u (x ∘ ord (univ \ I v k)) (x p))
    (he' : ∀ x v u p, e' (x, v, u) p = fit none u (x ∘ ord (univ \ N v)) (x p))
    (Rhat Rbar Dhat Ghat : (ι → Z) × 𝒱 × Ω → ℝ) (V : (ι → Z) × 𝒱 × Ω → Fin K → ℝ)
    (hRhat : ∀ x v u, Rhat (x, v, u) = (∑ k, ∑ p ∈ I v k, e (x, v, u) k p) / (K * b))
    (hRbar : ∀ x v u, Rbar (x, v, u) = (∑ k, ∫ ζ, fit (some k) u (x ∘ ord (univ \ I v k)) ζ ∂P) / K)
    (hDhat : ∀ x v u, Dhat (x, v, u) = (∑ k, (∑ p ∈ I v k, (e (x, v, u) k p - (∑ q ∈ I v k, e (x, v, u) k q) / b) ^ 2) / (b - 1)) / K)
    (hV1 : ∀ x v u k, a v k = 1 → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p) ^ 2) / 2)
    (hV2 : ∀ x v u k, 2 ≤ a v k → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p
      - (∑ q ∈ I v k ∩ N v, (e (x, v, u) k q - e' (x, v, u) q)) / a v k) ^ 2) / (a v k - 1) / 2)
    (hGhat : ∀ x v u, Ghat (x, v, u) = (∑ k, V (x, v, u) k) / K) :
    (∀ v, Integrable (fun q : (ι → Z) × Ω => (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2) ((Measure.pi fun _ => P).prod (κ v)) ∧
      Integrable (fun q : (ι → Z) × Ω => Dhat (q.1, v, q.2) + K * Ghat (q.1, v, q.2)) ((Measure.pi fun _ => P).prod (κ v)) ∧
      K * b * ∫ q : (ι → Z) × Ω, (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2 ∂(Measure.pi fun _ => P).prod (κ v)
        ≤ ∫ q : (ι → Z) × Ω, (Dhat (q.1, v, q.2) + K * Ghat (q.1, v, q.2)) ∂(Measure.pi fun _ => P).prod (κ v)) ∧
    ∫⁻ ω, ENNReal.ofReal (K * b * (Rhat ω - Rbar ω) ^ 2) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ)
      ≤ ∫⁻ ω, ENNReal.ofReal (Dhat ω + K * Ghat ω) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ) :=
  Reciprocity.coupled_fits_never_short_equal_weights P ρ κ K b r m hK hb hι hm I N hIm hNm hI hId hN a ha ha1 fit hmeas hsq hlaw ord hord e e' he he' Rhat Rbar Dhat Ghat V hRhat hRbar hDhat hV1 hV2 hGhat

end Reciprocity
end

section
namespace Reciprocity

/-- **When the condition on the randomness holds.** Let every fit `t` run one learner `T` with a
seed `seed t` of law `μ`; the seeds of different fits may be equal, independent or dependent in
any way. Suppose that for every permutation `σ` of the training places a map `g σ` of the seeds
preserves `μ` and `T s (y ∘ σ) z = T (g σ s) y z`. Then the random maps of all fits have the same
law, and this law does not change when the training places are permuted, which is `hlaw` in
`Headline.coupled_fits_never_short`. If the learner does not see the order of the rows, `g σ` is
the identity; if the seed contains a uniform permutation by which the learner orders its rows,
`g σ` multiplies this permutation by `σ`.

In the library: `Reciprocity.same_law_of_seed` in `Reciprocity.HeadlineCoupled`. -/
theorem _root_.Headline.same_law_of_seed {Z Ω 𝒮 τ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] {m : ℕ} (ν : Measure Ω) (μ : Measure 𝒮)
    (T : 𝒮 → (Fin m → Z) → Z → ℝ) (hT : ∀ y z, Measurable fun s => T s y z)
    (seed : τ → Ω → 𝒮) (hseed : ∀ t, MeasurePreserving (seed t) ν μ)
    (g : Equiv.Perm (Fin m) → 𝒮 → 𝒮) (hg : ∀ σ, MeasurePreserving (g σ) μ μ) (hTg : ∀ (σ : Equiv.Perm (Fin m)) s y z, T s (y ∘ σ) z = T (g σ s) y z)
    (t t' : τ) (σ : Equiv.Perm (Fin m)) :
    IdentDistrib (fun u (q : (Fin m → Z) × Z) => T (seed t u) (q.1 ∘ σ) q.2) (fun u (q : (Fin m → Z) × Z) => T (seed t' u) q.1 q.2) ν ν :=
  Reciprocity.same_law_of_seed ν μ T hT seed hseed g hg hTg t t' σ

end Reciprocity
end

/-! ## How often the interval with one more fit misses, and how much it reads in excess -/

section
namespace Reciprocity

/-- **A reading that is seldom too small gives an interval that seldom misses.** `E` is an error,
`σ` a positive scale for it, and `V` is any reading of `N σ²`; `E` and `V` may depend on each
other in any way. Suppose that the distribution function of `E / σ` is within `ε` of the standard
normal one, and that `V` falls below `(1 - δ) N σ²` with probability at most `η`. Then the
interval of half width `z √(V / N)` misses with probability at most
`2 (1 - Φ(z √(1 - δ))) + 2 ε + η`.

In the library: `Reciprocity.reading_covers` in `Reciprocity.HeadlineReadingCovers`. -/
theorem _root_.Headline.reading_covers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E V : Ω → ℝ) (hE : AEMeasurable E μ)
    (σ N z δ ε η : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hz : 0 ≤ z)
    (hnormal : ∀ x, |μ.real {ω | E ω / σ ≤ x} - (gaussianReal 0 1).real (Set.Iic x)| ≤ ε)
    (hread : μ.real {ω | V ω < (1 - δ) * (N * σ ^ 2)} ≤ η) :
    μ.real {ω | z * √(V ω / N) < |E ω|} ≤ 2 * (1 - (gaussianReal 0 1).real (Set.Iic (z * √(1 - δ)))) + 2 * ε + η :=
  Reciprocity.reading_covers μ E V hE σ N z δ ε η hσ hN hz hnormal hread

end Reciprocity
end

section
namespace Reciprocity

/-- **A reading that is large enough on average and does not spread much gives an interval that
seldom misses.** As in `Headline.reading_covers`, but the condition on `V` is that its mean is at
least `(1 + γ) N σ²` and that its standard deviation is at most `c` times its mean. For every `β`
in `(0, 1)` and `δ = 1 - (1 + γ) (1 - β)`, the reading falls below `(1 - δ) N σ²` with
probability at most `c² / (c² + β²)`.

In the library: `Reciprocity.reading_covers_of_spread` in `Reciprocity.HeadlineReadingCovers`. -/
theorem _root_.Headline.reading_covers_of_spread {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E V : Ω → ℝ)
    (hE : AEMeasurable E μ) (hV : MemLp V 2 μ)
    (σ N z δ ε γ c β : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hz : 0 ≤ z) (hγ : 0 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ : δ = 1 - (1 + γ) * (1 - β))
    (hnormal : ∀ x, |μ.real {ω | E ω / σ ≤ x} - (gaussianReal 0 1).real (Set.Iic x)| ≤ ε)
    (hmean : (1 + γ) * (N * σ ^ 2) ≤ ∫ ω, V ω ∂μ) (hspread : √(Var[V; μ]) ≤ c * ∫ ω, V ω ∂μ) :
    μ.real {ω | V ω < (1 - δ) * (N * σ ^ 2)} ≤ c ^ 2 / (c ^ 2 + β ^ 2) ∧
    μ.real {ω | z * √(V ω / N) < |E ω|}
      ≤ 2 * (1 - (gaussianReal 0 1).real (Set.Iic (z * √(1 - δ)))) + 2 * ε + c ^ 2 / (c ^ 2 + β ^ 2) :=
  Reciprocity.reading_covers_of_spread μ E V hE hV σ N z δ ε γ c β hσ hN hz hγ hβ0 hβ1 hδ hnormal hmean hspread

end Reciprocity
end

section
namespace Reciprocity

/-- **The error bar with one more fit seldom misses.** The setting is that of
`Headline.swap_never_short`: a learner that is symmetric in its training rows, `K`-fold
cross-validation, and one more model trained on the rows outside a new held-out set `N v` that
takes `b / K` rows from every old fold and is drawn independently of the data and of the seed.
`Rhat` is the cross-validation average and `Rbar` the mean risk of the `K` fold models. `Dhat` is
the average within-fold sample variance of the losses `e`; `Ghat` is the average over the folds
of half the sample variance of `e - e'` on the rows that the old and the new model have both not
seen; the reading is `V = Dhat + K Ghat` and the interval is `Rhat ± z √(V / n)` with `n = K b`.
Let `σ > 0` be the standard deviation of `Rhat - Rbar`. No lower bound on the reading is assumed:
`Headline.swap_never_short` gives that its mean is at least `n σ²`. If `(Rhat - Rbar) / σ` is
within `ε` of the standard normal law and the standard deviation of `V` is at most `c` times its
mean, then for every `β` in `(0, 1)` the interval misses `Rbar` with probability at most
`2 (1 - Φ(z √(1 - β))) + 2 ε + c² / (c² + β²)`.

In the library: `Reciprocity.swap_interval_covers` in `Reciprocity.HeadlineReadingCovers`. -/
theorem _root_.Headline.swap_interval_covers {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat Ghat V : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hGhat : ∀ ω, Ghat ω = (∑ k, (∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω p - e' ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω q - e' ω q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1) / 2) / K)
    (hV : ∀ ω, V ω = Dhat ω + K * Ghat ω)
    (σ z ε c β : ℝ) (hσ : σ = √(Var[fun ω => Rhat ω - Rbar ω; μ])) (hσ0 : 0 < σ) (hz : 0 ≤ z) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hnormal : ∀ x, |μ.real {ω | (Rhat ω - Rbar ω) / σ ≤ x} - (gaussianReal 0 1).real (Set.Iic x)| ≤ ε)
    (hV2 : MemLp V 2 μ) (hspread : √(Var[V; μ]) ≤ c * ∫ ω, V ω ∂μ) :
    μ.real {ω | z * √(V ω / (K * b)) < |Rhat ω - Rbar ω|}
      ≤ 2 * (1 - (gaussianReal 0 1).real (Set.Iic (z * √(1 - β)))) + 2 * ε + c ^ 2 / (c ^ 2 + β ^ 2) :=
  Reciprocity.swap_interval_covers P ν ρ K b L hK hKb hb hL loss hmeas hsq N hNm hN μ hμ e e' he he' Rhat Rbar Dhat Ghat V hRhat hRbar hDhat hGhat hV σ z ε c β hσ hσ0 hz hβ0 hβ1 hnormal hV2 hspread

end Reciprocity
end

section
namespace Reciprocity

/-- **The centred loss splits into parts that involve exactly `j` training rows each.**
`loss (u, w) l z` is the loss at the row `z` of the model trained on the list of rows `l`; the
seed `u` is shared by all fits, `w` is drawn afresh for each fit, and the loss averaged over `w`
does not depend on the order of the training rows. `J` is the loss minus the risk of the same
model. `M u l z` is the mean of `J` at `z` when the training rows `l` are given and the other
`L - |l|` rows and `w` are averaged out. `H j u t z`, the alternating sum of `M` over the subsets
of the `j` rows `t`, is the part of `J` that involves exactly these rows and not `w`. For `j ≤ L`
it has mean zero over each of its rows and over the scored row. The mean of `J` over `w` is the
sum of these parts over all sets `A` of training rows. The second moment of `J` is `τsq`, the
mean variance over `w`, plus the sum over `j` of `C(L, j)` times the second moment `σsq j` of one
part.

In the library: `Reciprocity.row_components` in `Reciprocity.HeadlineSurplus`. -/
theorem _root_.Headline.row_components {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (θ : Measure 𝒲) [IsProbabilityMeasure θ] (L : ℕ)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂θ = ∫ w, loss (u, w) l' z ∂θ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod θ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (J : 𝒰 × 𝒲 → List Z → Z → ℝ) (hJ : ∀ s l z, J s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (M : 𝒰 → List Z → Z → ℝ)
    (hM : ∀ u l z, M u l z
      = ∫ q : (Fin (L - l.length) → Z) × 𝒲, J (u, q.2) (l ++ List.ofFn q.1) z ∂(Measure.pi fun _ => P).prod θ)
    (H : (j : ℕ) → 𝒰 → (Fin j → Z) → Z → ℝ)
    (hH : ∀ j u t z, H j u t z = ∑ A : Finset (Fin j), (-1) ^ (j - A.card) * M u (A.sort.map t) z)
    (σsq : ℕ → ℝ) (τsq : ℝ)
    (hσ : ∀ j, σsq j = ∫ q : 𝒰 × (Fin j → Z) × Z, H j q.1 q.2.1 q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ => P).prod P))
    (hτ : τsq = ∫ q : 𝒰 × (Fin L → Z) × Z, Var[fun w => J (q.1, w) (List.ofFn q.2.1) q.2.2; θ] ∂ν.prod ((Measure.pi fun _ => P).prod P)) :
    (∀ j ≤ L, ∀ i : Fin j, ∀ᵐ q : 𝒰 × (Fin j → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      ∫ y, H j q.1 (Function.update q.2.1 i y) q.2.2 ∂P = 0) ∧
    (∀ j ≤ L, ∀ᵐ q : 𝒰 × (Fin j → Z) ∂ν.prod (Measure.pi fun _ => P), ∫ z, H j q.1 q.2 z ∂P = 0) ∧
    (∀ᵐ q : 𝒰 × (Fin L → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      ∫ w, J (q.1, w) (List.ofFn q.2.1) q.2.2 ∂θ = ∑ A : Finset (Fin L), H A.card q.1 (q.2.1 ∘ A.orderEmbOfFin rfl) q.2.2) ∧
    ∫ q : (𝒰 × 𝒲) × (Fin L → Z) × Z, J q.1 (List.ofFn q.2.1) q.2.2 ^ 2 ∂(ν.prod θ).prod ((Measure.pi fun _ => P).prod P)
      = τsq + ∑ j ∈ range (L + 1), (L.choose j : ℝ) * σsq j :=
  Reciprocity.row_components P ν θ L loss hsym hmeas hsq J hJ M hM H hH σsq τsq hσ hτ

end Reciprocity
end

section
namespace Reciprocity

/-- **What the error bar with one more fit reads in excess, exactly.** The setting is that of
`Reciprocity.swap_never_short_own_seeds`: `K`-fold cross-validation of a learner that is
symmetric in its training rows on average over its fresh randomness, and one more model trained
on the rows outside a new held-out set `N v` that takes `b / K` rows from every old fold. The
seed `u` is shared by all fits and `w` is drawn afresh for each fit; if `𝒰` has one point, the
fits have independent seeds, and if `𝒲` has one point, there is no fresh randomness. The parts
`H j` of the centred loss are those of `Headline.row_components`. `σsq j` is the second moment of
the part that involves exactly `j` training rows, `κ j` is its mean product with itself after one
of these rows and the scored row have changed places, and `τsq` is the mean variance over the
fresh randomness. Then the mean of the reading `Dhat + K Ghat` exceeds the variance of
`√n (Rhat - Rbar)` by the sum of three terms. None of them is negative: `|κ j| ≤ σsq j`,
`c 1 = 0`, and `c j > 0` for `2 ≤ j ≤ L`. Two old models share `L - b` training rows; the new
model and an old one share `L - b + b / K`. The excess is zero exactly if the fresh randomness
does not matter, no part involves more than one training row, and the part with one training row
is unchanged when this row and the scored row change places.

In the library: `Reciprocity.swap_surplus` in `Reciprocity.HeadlineSurplus`. -/
theorem _root_.Headline.swap_surplus {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (θ : Measure 𝒲) [IsProbabilityMeasure θ]
    (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂θ = ∫ w, loss (u, w) l' z ∂θ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod θ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (J : 𝒰 × 𝒲 → List Z → Z → ℝ) (hJ : ∀ s l z, J s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (M : 𝒰 → List Z → Z → ℝ)
    (hM : ∀ u l z, M u l z
      = ∫ q : (Fin (L - l.length) → Z) × 𝒲, J (u, q.2) (l ++ List.ofFn q.1) z ∂(Measure.pi fun _ => P).prod θ)
    (H : (j : ℕ) → 𝒰 → (Fin j → Z) → Z → ℝ)
    (hH : ∀ j u t z, H j u t z = ∑ A : Finset (Fin j), (-1) ^ (j - A.card) * M u (A.sort.map t) z)
    (σsq κ : ℕ → ℝ) (τsq : ℝ)
    (hσ : ∀ j, σsq j = ∫ q : 𝒰 × (Fin j → Z) × Z, H j q.1 q.2.1 q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ => P).prod P))
    (hκ : ∀ i, κ (i + 1) = ∫ q : 𝒰 × (Fin i → Z) × (Z × Z),
        H (i + 1) q.1 (Fin.snoc q.2.1 q.2.2.1) q.2.2.2 * H (i + 1) q.1 (Fin.snoc q.2.1 q.2.2.2) q.2.2.1
          ∂ν.prod ((Measure.pi fun _ => P).prod (P.prod P)))
    (hτ : τsq = ∫ q : 𝒰 × (Fin L → Z) × Z, Var[fun w => J (q.1, w) (List.ofFn q.2.1) q.2.2; θ] ∂ν.prod ((Measure.pi fun _ => P).prod P))
    (c : ℕ → ℝ) (hc : ∀ j, c j = K * ((L.choose j : ℝ) - (L - b + b / K).choose j) - L * (L - b).choose (j - 1))
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱))
    (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => θ).prod θ)).prod ρ))
    (e e' : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u w w' v p, e (x, (u, w, w'), v) p = loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (he' : ∀ x u w w' v p, e' (x, (u, w, w'), v) p = loss (u, w') ((ord (univ \ N v)).map x) (x p))
    (Rhat Rbar Dhat Ghat : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u w w' v, Rbar (x, (u, w, w'), v)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hGhat : ∀ x s v, Ghat (x, s, v) = (∑ k, (∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) p - e' (x, s, v) p
        - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) q - e' (x, s, v) q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1) / 2) / K) :
    Integrable (fun ω => Dhat ω + K * Ghat ω) μ ∧
    ∫ ω, (Dhat ω + K * Ghat ω) ∂μ - Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ]
      = K * τsq + L * ∑ j ∈ Icc 1 L, ((L - b).choose (j - 1) : ℝ) * (σsq j - κ j) + ∑ j ∈ Icc 2 L, c j * σsq j ∧
    0 ≤ τsq ∧ (∀ j ∈ Icc 1 L, |κ j| ≤ σsq j) ∧ c 1 = 0 ∧ (∀ j ∈ Icc 2 L, 0 < c j) ∧
    (∫ ω, (Dhat ω + K * Ghat ω) ∂μ = Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ↔
      τsq = 0 ∧ (∀ j ∈ Icc 2 L, σsq j = 0) ∧ κ 1 = σsq 1) :=
  Reciprocity.swap_surplus P ν θ ρ K b L hK hKb hb hL loss hsym hmeas hsq J hJ M hM H hH σsq κ τsq hσ hκ hτ c hc ord hord N hNm hN μ hμ e e' he he' Rhat Rbar Dhat Ghat hRhat hRbar hDhat hGhat

end Reciprocity
end

/-! ## Another variance estimate from one more fit: the envelope reading -/

section
namespace Reciprocity

/-- **How short the envelope reading of one more fit can be, sample by sample and in the mean.**
The learner `loss u S z` is symmetric in its training rows `S`, uses one seed `u` for all fits,
and is square integrable at training size `L = (K - 1) b`; a single point as seed space gives a
fixed seed or no seed. After `K`-fold cross-validation the rows are split once more,
independently of the data and of the seed: `N v` is a new held-out set that takes `b / K` rows
from every old fold, and one more model is trained on the other `L` rows. `e ω p` is the usual
held-out loss at the row `p` and `e' ω p` the loss of the new model there. `Dhat` is the pooled
within-fold sample variance of `e`, with `K b - K` degrees of freedom; `Ghat` is half the pooled
sample variance of `e' - e` over the `K` cells `N v ∩ fold k`, with `b - K` degrees of freedom.

The new model shares `c = m + b / K` training rows with each old one, `m = (K - 2) b`. `A` is the
least concave majorant on `[0,1]` of the points `(x j, Γ j)`, `Abar u` its supremum over `[u,1]`,
`mu` the top value, `lam = mu / (1 + mu)`. The variance reading is
`V = Dhat (1 + ψ (Ghat / Dhat))` with `ψ t = Abar (1 - t)` for `t ≤ 1` and `ψ t = mu` for
`t > 1`; it is `0` when `Dhat = 0`.

Let `D`, `G` be the means of `Dhat`, `Ghat` and `s2` the variance of `√n (Rhat - Rbar)`, where
`Rhat` is the cross-validation average, `Rbar` the mean risk of the `K` old models and `n = K b`.
Then all three readings are integrable and `s2 ≤ D (1 + ψ (G / D))`. If `s2` and `G` are
positive, then for every sample, seed and split `V / s2 ≥ Y - lam (Y - X)₊ ≥ min (X, Y)`, with
`X = Ghat / G` and `Y = Dhat / D`. In the mean, `E V ≥ s2 (1 - lam E (Y - X)₊)`, and
`E (Y - X)₊ = E |Y - X| / 2` when `D` and `G` are positive; if `G = 0` then `E V ≥ s2`. No
normality, no stability and no large sample is assumed.

In the library: `Reciprocity.envelope_reading_mean` in `Reciprocity.HeadlineEnvelopeReading`. -/
theorem _root_.Headline.envelope_reading_mean {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L m c : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b) (hc : c = m + b / K)
    -- the learner
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    -- the second split
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    -- the envelope
    (x Γ : ℕ → ℝ) (hx : ∀ j, x j = (c.choose j : ℝ) / L.choose j)
    (hΓ : ∀ j, Γ j = L * (((m + 1).choose j : ℝ) / L.choose j - (m.choose j : ℝ) / L.choose j))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ j ≤ L, Γ j ≤ A (x j))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ j ≤ L, Γ j ≤ A' (x j)) → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (Abar ψ : ℝ → ℝ) (hAbar : ∀ u ∈ Set.Icc (0 : ℝ) 1, Abar u = sSup (A '' Set.Icc u 1))
    (mu lam : ℝ) (hmu : mu = (K - 1) * (((K - 2) * b).choose (K - 2) : ℝ) / (((K - 1) * b - 1).choose (K - 2) : ℝ))
    (hlam : lam = mu / (1 + mu)) (hψ : ∀ t, ψ t = if t ≤ 1 then Abar (1 - t) else mu)
    -- what is computed from the data, the seed and the second split
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat Ghat V : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, ∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (K * b - K))
    (hGhat : ∀ ω, Ghat ω = (∑ k, ∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω p - e ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω q - e ω q)) / (b / K : ℕ)) ^ 2) / (2 * (b - K)))
    (hV : ∀ ω, V ω = Dhat ω * (1 + ψ (Ghat ω / Dhat ω)))
    -- the population quantities
    (Q : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hQ : Q = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (D G s2 : ℝ) (hD : D = ∫ ω, Dhat ω ∂Q) (hG : G = ∫ ω, Ghat ω ∂Q)
    (hs2 : s2 = Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); Q]) :
    -- the population bound
    (Integrable Dhat Q ∧ Integrable Ghat Q ∧ Integrable V Q ∧ s2 ≤ D * (1 + ψ (G / D))) ∧
    -- every sample
    (0 < s2 → 0 < G → ∀ ω, Dhat ω / D - lam * max (Dhat ω / D - Ghat ω / G) 0 ≤ V ω / s2 ∧
      min (Ghat ω / G) (Dhat ω / D) ≤ Dhat ω / D - lam * max (Dhat ω / D - Ghat ω / G) 0) ∧
    -- the mean
    s2 * (1 - lam * ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q) ≤ ∫ ω, V ω ∂Q ∧
    (G = 0 → s2 ≤ ∫ ω, V ω ∂Q) ∧
    (0 < D → 0 < G → ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q = (∫ ω, |Dhat ω / D - Ghat ω / G| ∂Q) / 2) :=
  Reciprocity.envelope_reading_mean P ν ρ K b L m c hK hKb hb hL hm hc loss hmeas hsq N hNm hN x Γ hx hΓ A hA hA1 hA2 Abar ψ hAbar mu lam hmu hlam hψ e e' he he' Rhat Rbar Dhat Ghat V hRhat hRbar hDhat hGhat hV Q hQ D G s2 hD hG hs2

end Reciprocity
end

section
namespace Reciprocity

/-- **Without a condition on the spread of the readings the envelope reading can be too short.**
Two folds of four rows; the rows are independent fair signs. The loss of the model trained on `S`
at the row `z` is `y z` times the sum of the training signs, divided by `√L`, `L = 4`; it is
symmetric in the training rows, has no seed, and its risk is `0`. The new held-out set takes the
first two rows of each fold. `Dhat`, `Ghat`, the envelope and the reading `V` are those of
`Headline.envelope_reading_mean` with `K = 2`, `b = 4`, so `L = 4`, `m = 0`, `c = 2` and
`mu = 1`. Then the variance of `√n (Rhat - Rbar)` is `2`, the means of `Dhat` and `Ghat` are `1`
and `1 / 2`, and the linear reading `Dhat + K Ghat` has mean exactly `2`. The mean of `V` is
`23 / 16`, which is `0.71875` times the variance, and it stays below the variance after
multiplication by `(2.05 / 1.96) ^ 2`. The lower bound of `Headline.envelope_reading_mean` is
attained here: `E V = s2 (1 - lam E (Y - X)₊)`.

In the library: `Reciprocity.envelope_reading_short_example` in `Reciprocity.HeadlineEnvelopeShort`. -/
theorem _root_.Headline.envelope_reading_short_example (P : Measure Bool) [IsProbabilityMeasure P] (hP : P.real {true} = 1 / 2)
    (y : Bool → ℝ) (hy : ∀ z, y z = if z then 1 else -1)
    (loss : Multiset Bool → Bool → ℝ) (hloss : ∀ S z, loss S z = y z * (S.map y).sum / √4)
    (N : Finset (Fin 2 × Fin 4)) (hN : N = univ.filter fun q => q.2.val < 2)
    -- the envelope of `K = 2`, `b = 4`: `L = 4`, `m = 0`, `c = 2`
    (x Γ : ℕ → ℝ) (hx : ∀ j, x j = (Nat.choose 2 j : ℝ) / Nat.choose 4 j)
    (hΓ : ∀ j, Γ j = 4 * ((Nat.choose (0 + 1) j : ℝ) / Nat.choose 4 j - (Nat.choose 0 j : ℝ) / Nat.choose 4 j))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ j ≤ 4, Γ j ≤ A (x j))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ j ≤ 4, Γ j ≤ A' (x j)) → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (Abar ψ : ℝ → ℝ) (hAbar : ∀ u ∈ Set.Icc (0 : ℝ) 1, Abar u = sSup (A '' Set.Icc u 1))
    (hψ : ∀ t, ψ t = if t ≤ 1 then Abar (1 - t) else 1)
    (e e' : (Fin 2 × Fin 4 → Bool) → Fin 2 × Fin 4 → ℝ)
    (he : ∀ ω p, e ω p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map ω) (ω p))
    (he' : ∀ ω p, e' ω p = loss ((univ \ N).val.map ω) (ω p))
    (Rhat Rbar Dhat Ghat V : (Fin 2 × Fin 4 → Bool) → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (2 * 4))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ((univ.filter fun q : Fin 2 × Fin 4 => q.1 ≠ k).val.map ω) ζ ∂P) / 2)
    (hDhat : ∀ ω, Dhat ω = (∑ k, ∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / 4) ^ 2) / (2 * 4 - 2))
    (hGhat : ∀ ω, Ghat ω = (∑ k, ∑ p ∈ N.filter (fun q => q.1 = k), (e' ω p - e ω p
        - (∑ q ∈ N.filter (fun q => q.1 = k), (e' ω q - e ω q)) / 2) ^ 2) / (2 * (4 - 2)))
    (hV : ∀ ω, V ω = Dhat ω * (1 + ψ (Ghat ω / Dhat ω))) :
    Var[fun ω => √(2 * 4) * (Rhat ω - Rbar ω); Measure.pi fun _ => P] = 2 ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P) = 1 ∧ ∫ ω, Ghat ω ∂(Measure.pi fun _ => P) = 1 / 2 ∧
    ∫ ω, (Dhat ω + 2 * Ghat ω) ∂(Measure.pi fun _ => P) = 2 ∧
    ∫ ω, V ω ∂(Measure.pi fun _ => P) = 23 / 16 ∧
    ∫ ω, V ω ∂(Measure.pi fun _ => P) = 2 * (1 - 1 / 2 * ∫ ω, max (Dhat ω / 1 - Ghat ω / (1 / 2)) 0 ∂(Measure.pi fun _ => P)) ∧
    (2.05 / 1.96) ^ 2 * ∫ ω, V ω ∂(Measure.pi fun _ => P) < Var[fun ω => √(2 * 4) * (Rhat ω - Rbar ω); Measure.pi fun _ => P] :=
  Reciprocity.envelope_reading_short_example P hP y hy loss hloss N hN x Γ hx hΓ A hA hA1 hA2 Abar ψ hAbar hψ e e' he he' Rhat Rbar Dhat Ghat V hRhat hRbar hDhat hGhat hV

end Reciprocity
end

/-! ## How large the missing covariance can be for one or two readings, in the limit of many rows -/

section
namespace WorstCase

/-- **One reading.** The setting of this theorem and the next two: split the loss of a learner
into parts that involve `s = 0, 1, 2, …` training rows, and let `p s ≥ 0` be the share of the
variance `D` within a fold that sits in the part of order `s`. The shares may add up to less than
one; the rest, the jump, sits at unbounded order. For `K` folds let `q = (K - 2) / (K - 1)`. In
the limit of many rows, the number of rows times the variance of the cross-validation error is at
most `D (1 + y)`, where `y = ∑ p s (s q^(s-1))` is called the target. An extra fit that shares
the fraction `x` of its training rows with an old model shows `1 - v`, up to noise, where
`v = ∑ p s x^s` is called the reading at `x`. The theorems give the largest target that the
readings allow, and they say that it is attained. They are about these limits, not about finitely
many rows, and the readings are taken as known. The connection of `p`, `x` and `q` with
cross-validation is explained here and is not part of the statements.

Let `j` be an order with the largest ratio of the target `j q^(j-1)` to the reading `x^j`. For a
reading `v ≤ x^j` the largest target is `v` times this ratio. A reading `v ≥ x^j` lies between
`x^(r+1)` and `x^r` for some `r < j`, and the largest target is the value at `v` of the line
through the orders `r` and `r + 1`.

In the library: `WorstCase.one_reading` in `WorstCase.HeadlineWorstCase`. -/
theorem _root_.Headline.one_reading {q x : ℝ} (hq : 0 < q) (hqx : q < x) (hx : x < 1) :
    ∃ j : ℕ, 1 ≤ j ∧ (∀ s : ℕ, s * q ^ (s - 1) / x ^ s ≤ j * q ^ (j - 1) / x ^ j) ∧
      (∀ v, 0 ≤ v → v ≤ x ^ j → IsGreatest
        {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
          HasSum (fun s => p s * (s * q ^ (s - 1))) y}
        (v * (j * q ^ (j - 1)) / x ^ j)) ∧
      ∀ v, x ^ j ≤ v → v ≤ 1 → ∃ r < j, x ^ (r + 1) ≤ v ∧ v ≤ x ^ r ∧ IsGreatest
        {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
          HasSum (fun s => p s * (s * q ^ (s - 1))) y}
        ((v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1)) * (r * q ^ (r - 1))
          + (x ^ r - v) / (x ^ r - x ^ (r + 1)) * ((r + 1) * q ^ r)) :=
  WorstCase.one_reading hq hqx hx

end WorstCase
end

section
namespace WorstCase

/-- **Two readings.** Shares, readings and the target are those of `Headline.one_reading`. Let
`v₁ > 0` and `v₂` be readings at `x₁ < x₂` that some shares give, and let `r` be the integer part
of `log (v₂ / v₁) / log (x₂ / x₁)`, the slope of the line through the two readings on a doubly
logarithmic scale; it is never negative. If `r < q / (x₁ - q)`, the largest target is
`A r q^(r-1) + B (r+1) q^r`, with the shares `A` of order `r` and `B` of order `r + 1` that give
both readings. Both are nonnegative and they add up to at most one; the rest is the jump.

In the library: `WorstCase.two_readings_log` in `WorstCase.HeadlineWorstCase`. -/
theorem _root_.Headline.two_readings_log {q x₁ x₂ v₁ v₂ : ℝ} (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁)
    (hfeas : ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
      HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂)
    (r : ℕ) (hr : r = ⌊Real.log (v₂ / v₁) / Real.log (x₂ / x₁)⌋₊) (hrq : r < q / (x₁ - q)) (A B : ℝ)
    (hA : A = (v₁ * x₂ ^ (r + 1) - v₂ * x₁ ^ (r + 1)) / ((x₁ * x₂) ^ r * (x₂ - x₁)))
    (hB : B = (v₂ * x₁ ^ r - v₁ * x₂ ^ r) / ((x₁ * x₂) ^ r * (x₂ - x₁))) :
    0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂ ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      (A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r)) :=
  WorstCase.two_readings_log hq hqx hx hx₂ hv₁ hfeas r hr hrq A B hA hB

end WorstCase
end

section
namespace WorstCase

/-- **A lower limit for one reading and an upper limit for another.** Shares, readings and the
target are those of `Headline.one_reading`. Let `v₁` be a lower limit for the reading at `x₁` and
`v₂` an upper limit for the reading at `x₂`, with `v₁ ≤ 1`, `0 ≤ v₂` and `v₁ ≤ v₂`; otherwise no
shares respect them. The largest target is always attained by two neighbouring orders `r`,
`r + 1` with shares `A`, `B`, and the jump. It is enough to find `r`, `A`, `B` that respect the
limits in one of five cases: both limits bind and `r (x₂ - q) ≤ q`; only the lower limit is known
to bind, there is no jump, and `r ≤ K - 2`; only the upper limit is known to bind, there is no
jump, and `r ≥ K - 2`, `r (x₂ - q) ≤ q`; only the upper limit is known to bind, there are only
the order `r` and the jump, and `(r - 1) (x₂ - q) ≤ q ≤ r (x₂ - q)`; or the order `K - 1` alone
respects both limits.

In the library: `WorstCase.two_limits_solved` in `WorstCase.HeadlineWorstCase`. -/
theorem _root_.Headline.two_limits_solved {K : ℕ} (hK : 3 ≤ K) {q x₁ x₂ v₁ v₂ : ℝ} (hq : q = (K - 2) / (K - 1)) (hqx : q < x₁) (hx : x₁ < x₂)
    (hx₂ : x₂ < 1) (hv₁ : v₁ ≤ 1) (hv₂ : 0 ≤ v₂) (hv : v₁ ≤ v₂) (Case : ℕ → ℝ → ℝ → Prop)
    (hCase : ∀ r A B, Case r A B ↔ 0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧
      v₁ ≤ A * x₁ ^ r + B * x₁ ^ (r + 1) ∧ A * x₂ ^ r + B * x₂ ^ (r + 1) ≤ v₂ ∧
      (A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁ ∧ A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂ ∧ r * (x₂ - q) ≤ q ∨
        A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁ ∧ A + B = 1 ∧ r + 2 ≤ K ∨
        A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂ ∧ A + B = 1 ∧ K ≤ r + 2 ∧ r * (x₂ - q) ≤ q ∨
        A * x₂ ^ r = v₂ ∧ B = 0 ∧ (r - 1) * (x₂ - q) ≤ q ∧ q ≤ r * (x₂ - q) ∨
        A = 0 ∧ B = 1 ∧ r + 2 = K)) :
    (∃ r A B, Case r A B) ∧ ∀ r A B, Case r A B → IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        (∃ w₁, v₁ ≤ w₁ ∧ HasSum (fun s => p s * x₁ ^ s) w₁) ∧ (∃ w₂, w₂ ≤ v₂ ∧ HasSum (fun s => p s * x₂ ^ s) w₂) ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      (A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r)) :=
  WorstCase.two_limits_solved hK hq hqx hx hx₂ hv₁ hv₂ hv Case hCase

end WorstCase
end

/-! ## A lower bound on the mean length, from conditions on two covariance matrices -/

section
namespace LengthBound

/-- **From a miss probability under one member to a mean length under another.** `P₀` and `P₁`
are the laws of the observation under two members of a class, and `exp T` is the density of `P₁`
with respect to `P₀`. Under `P₁`, given the observation `o`, the error has the normal law `κ o`,
with any mean and with variance at least `s ^ 2`. The error bar has half width `z X`, where
`X ≥ 0` may depend on the observation and on a random number with law `ν` that is independent of
the observation and of the error. If under `P₁` the bar misses with probability at most `α`, then
for every multiplier `lam ≥ 0` the mean of `X` under `P₀` is at least the mean of `M (T)` minus
`lam * α`, where `M t` is the least value over `x ≥ 0` of `x + lam e^t 2 (1 - Φ(z x / s))`. The
mean of `M (T)` is finite; the mean of `X` may be infinite, so it is an extended real number.

In the library: `LengthBound.half_width_ge` in `LengthBound.HeadlineReduction`. -/
theorem _root_.Headline.half_width_ge {𝒪 𝒰 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (P₀ P₁ : Measure 𝒪) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (T : 𝒪 → ℝ) (hT : Measurable T) (hP : P₁ = P₀.withDensity fun o => ENNReal.ofReal (Real.exp (T o)))
    (s z lam α : ℝ) (hs : 0 < s) (hz : 0 < z) (hlam : 0 ≤ lam)
    (κ : Kernel 𝒪 ℝ) [IsMarkovKernel κ]
    (hκ : ∀ᵐ o ∂P₁, ∃ (m : ℝ) (v : ℝ≥0), s ^ 2 ≤ v ∧ κ o = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : 𝒪 × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : ((P₁ ⊗ₘ κ).prod ν).real {q | z * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (φ : ℝ → ℝ) (hφ : ∀ x, φ x = 2 * (1 - cdf (gaussianReal 0 1) (z * x)))
    (M : ℝ → ℝ) (hM : ∀ t, M t = ⨅ x : ℝ≥0, ((x : ℝ) + lam * Real.exp t * φ (x / s))) :
    Integrable (fun o => M (T o)) P₀ ∧
    ENNReal.ofReal (∫ o, M (T o) ∂P₀ - lam * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂(P₀.prod ν) :=
  LengthBound.half_width_ge P₀ P₁ T hT hP s z lam α hs hz hlam κ hκ ν X hX hX0 hmiss φ hφ M hM

end LengthBound
end

section
namespace LengthBound

/-- **Random placements and four moments.** The rows of the extra fit are placed at random, with
a law `π` that is fixed before the data are seen; one fixed placement is a point mass. Under
placement `a` the observation has the laws `P₀ a` and `P₁ a`, the density is `exp (T (a, ·))`,
and given the observation the error is normal with standard deviation at least `σ a ≥ s`. The
half width `z X` may depend on the placement. The miss probability is bounded once, for the one
member `P₁` and averaged over the placements: no placement has to meet the bound on its own.
Suppose that the quartic `A + B t - C t² + D t³ - E t⁴`, with `B, C, D, E ≥ 0`, is below `M`
everywhere, and that for every placement the first four moments of `T (a, ·)` under `P₀ a` are
bounded as stated. Then the mean of `X` under `P₀` is at least
`A - B k - C m₂ - D m₃ - E m₄ - lam α`.

In the library: `LengthBound.half_width_ge_any_placement` in `LengthBound.HeadlineReduction`. -/
theorem _root_.Headline.half_width_ge_any_placement {𝒜 𝒪 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (P₀ P₁ : Kernel 𝒜 𝒪) [IsMarkovKernel P₀] [IsMarkovKernel P₁]
    (T : 𝒜 × 𝒪 → ℝ) (hT : Measurable T)
    (hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))))
    (s z lam α : ℝ) (hs : 0 < s) (hz : 0 < z) (hlam : 0 ≤ lam)
    (σ : 𝒜 → ℝ) (hσ : ∀ a, s ≤ σ a) (κ : Kernel (𝒜 × 𝒪) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), σ a ^ 2 ≤ v ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : (𝒜 × 𝒪) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | z * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (φ : ℝ → ℝ) (hφ : ∀ x, φ x = 2 * (1 - cdf (gaussianReal 0 1) (z * x)))
    (M : ℝ → ℝ) (hM : ∀ t, M t = ⨅ x : ℝ≥0, ((x : ℝ) + lam * Real.exp t * φ (x / s)))
    (A B C D E k m₂ m₃ m₄ : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hM4 : ∀ t, A + B * t - C * t ^ 2 + D * t ^ 3 - E * t ^ 4 ≤ M t)
    (h4i : ∀ a, Integrable (fun o => T (a, o) ^ 4) (P₀ a))
    (h1 : ∀ a, -k ≤ ∫ o, T (a, o) ∂P₀ a) (h2 : ∀ a, ∫ o, T (a, o) ^ 2 ∂P₀ a ≤ m₂)
    (h3 : ∀ a, -m₃ ≤ ∫ o, T (a, o) ^ 3 ∂P₀ a) (h4 : ∀ a, ∫ o, T (a, o) ^ 4 ∂P₀ a ≤ m₄) :
    ENNReal.ofReal (A - B * k - C * m₂ - D * m₃ - E * m₄ - lam * α)
      ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) :=
  LengthBound.half_width_ge_any_placement π P₀ P₁ T hT hP s z lam α hs hz hlam σ hσ κ hκ ν X hX hX0 hmiss φ hφ M hM A B C D E k m₂ m₃ m₄ hB hC hD hE hM4 h4i h1 h2 h3 h4

end LengthBound
end

section
namespace LengthBound

/-- **A quartic below the least value**, for `z = 1.96`, `s = 1.5991` and the multiplier `7.26`.
It holds for every real `t`. Only two values of the normal distribution function are used, at
`7/4` and `9/4`.

In the library: `LengthBound.quartic_le_least` in `LengthBound.HeadlineReduction`. -/
theorem _root_.Headline.quartic_le_least (φ : ℝ → ℝ) (hφ : ∀ x, φ x = 2 * (1 - cdf (gaussianReal 0 1) (1.96 * x)))
    (M : ℝ → ℝ) (hM : ∀ t, M t = ⨅ x : ℝ≥0, ((x : ℝ) + 7.26 * Real.exp t * φ (x / 1.5991))) (t : ℝ) :
    1.9606 + 0.3449 * t - 0.0286 * t ^ 2 + 0.0099 * t ^ 3 - 0.0118 * t ^ 4 ≤ M t :=
  LengthBound.quartic_le_least φ hφ M hM t

end LengthBound
end

section
namespace LengthBound

/-- **Mean length at least 1.54 at miss probability 5%.** The setting is that of
`Headline.half_width_ge_any_placement` with `z = 1.96`, `s = 1.5991` and `α = 0.05`. `m a`,
`V a`, `W a` and `Q a` are the mean, the variance, the third central moment and the fourth
cumulant of the log density `T (a, ·)` under `P₀ a`. If for every placement they satisfy one of
the two rows of bounds, the mean of `X` under `P₀` is at least `1.54`; with a wider first row it
is at least `1.53`. The rows are hypotheses: nothing here derives them from a learner.

In the library: `LengthBound.half_width_ge_number` in `LengthBound.HeadlineReduction`. -/
theorem _root_.Headline.half_width_ge_number {𝒜 𝒪 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (P₀ P₁ : Kernel 𝒜 𝒪) [IsMarkovKernel P₀] [IsMarkovKernel P₁]
    (T : 𝒜 × 𝒪 → ℝ) (hT : Measurable T)
    (hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))))
    (σ : 𝒜 → ℝ) (hσ : ∀ a, 1.5991 ≤ σ a) (κ : Kernel (𝒜 × 𝒪) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), σ a ^ 2 ≤ v ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : (𝒜 × 𝒪) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | 1.96 * X (q.1.1, q.2) < |q.1.2|} ≤ 0.05)
    (h4i : ∀ a, Integrable (fun o => T (a, o) ^ 4) (P₀ a))
    (m V W Q : 𝒜 → ℝ) (hm : ∀ a, m a = ∫ o, T (a, o) ∂P₀ a) (hV : ∀ a, V a = ∫ o, (T (a, o) - m a) ^ 2 ∂P₀ a)
    (hW : ∀ a, W a = ∫ o, (T (a, o) - m a) ^ 3 ∂P₀ a)
    (hQ : ∀ a, Q a = ∫ o, (T (a, o) - m a) ^ 4 ∂P₀ a - 3 * V a ^ 2) :
    ((∀ a, (-0.129 ≤ m a ∧ V a ≤ 0.2588 ∧ |W a| ≤ 0.0255 ∧ Q a ≤ 0.0045) ∨
        (-0.125 ≤ m a ∧ V a ≤ 0.2482 ∧ |W a| ≤ 0.0436 ∧ Q a ≤ 0.0235)) →
      ENNReal.ofReal 1.54 ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) ∧
    ((∀ a, (-0.14 ≤ m a ∧ V a ≤ 0.277 ∧ |W a| ≤ 0.028 ∧ Q a ≤ 0.005) ∨
        (-0.125 ≤ m a ∧ V a ≤ 0.2482 ∧ |W a| ≤ 0.0436 ∧ Q a ≤ 0.0235)) →
      ENNReal.ofReal 1.53 ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) :=
  LengthBound.half_width_ge_number π P₀ P₁ T hT hP σ hσ κ hκ ν X hX hX0 hmiss h4i m V W Q hm hV hW hQ

end LengthBound
end

section
namespace LengthBound
open scoped Matrix

/-- **Mean length at least 1.54 at miss probability 5%, from covariance matrices.** The rows of
the extra fit are placed at random, with a law `π` that is fixed before the data are seen. Given
the placement `a`, the observation is a centred normal vector, with covariance matrix `S₀ a`
under a first learner and `S₁ a` under a second one. Under the second learner the observation and
the error are jointly normal and centred; `c a` holds the covariances of the error with the
observation, and `f a` is the variance of the error. The variance of the error given the
observation is then `f a - c a · (S₁ a)⁻¹ c a`, and it is assumed to be at least `1.5991 ^ 2`.
The error bar has half width `1.96 X`, where `X ≥ 0` may depend on the placement, the observation
and an independent random number with law `ν`. If under the second learner the bar misses the
error with probability at most `α`, on average over the placements, then under the first learner
the mean of `X` is at least `1.9038 - 7.26 α`. This is `1.5408` at `α = 0.05` and `1.4682` at
`α = 0.06`. In units where the uncorrected bar has `X = 1`, the correction of Nadeau and Bengio
for ten folds has `X = √(1 + 10/9) ≈ 1.453`, which is smaller than both. The condition is that
for every placement the matrix `H a = 1 - (S₁ a)⁻¹ S₀ a` satisfies one of two rows of bounds. The
four quantities in a row belong to the log density of the second law of the observation with
respect to the first: minus its mean, its variance, its third and its fourth cumulant, all under
the first law. The rows are hypotheses: nothing here derives them, or the two families of
matrices, from a learner.

In the library: `LengthBound.half_width_ge_of_covariances` in `LengthBound.HeadlineCovariance`. -/
theorem _root_.Headline.half_width_ge_of_covariances {𝒜 𝒰 ι : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (S₀ S₁ : 𝒜 → Matrix ι ι ℝ) (hS₀ : ∀ a, (S₀ a).PosDef) (hS₁ : ∀ a, (S₁ a).PosDef)
    (c : 𝒜 → ι → ℝ) (f : 𝒜 → ℝ) (hf : ∀ a, 1.5991 ^ 2 ≤ f a - c a ⬝ᵥ (S₁ a)⁻¹ *ᵥ c a)
    (P₀ : Kernel 𝒜 (EuclideanSpace ℝ ι)) (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S₀ a))
    (P₁ : Kernel 𝒜 (EuclideanSpace ℝ (ι ⊕ Unit))) (hP₁ : ∀ a, P₁ a = multivariateGaussian 0
      (Matrix.fromBlocks (S₁ a) (Matrix.of fun i _ => c a i) (Matrix.of fun _ i => c a i) (Matrix.of fun _ _ => f a)))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × EuclideanSpace ℝ ι) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : ((π ⊗ₘ P₁).prod ν).real
      {q | 1.96 * X ((q.1.1, WithLp.toLp 2 fun i => q.1.2 (Sum.inl i)), q.2) < |q.1.2 (Sum.inr ())|} ≤ α)
    (H : 𝒜 → Matrix ι ι ℝ) (hH : ∀ a, H a = 1 - (S₁ a)⁻¹ * S₀ a)
    (hrows : ∀ a, ((-(H a).trace - Real.log (1 - H a).det) / 2 ≤ 0.129 ∧ (H a ^ 2).trace / 2 ≤ 0.2588 ∧
        |(H a ^ 3).trace| ≤ 0.0255 ∧ 3 * (H a ^ 4).trace ≤ 0.0045) ∨
      ((-(H a).trace - Real.log (1 - H a).det) / 2 ≤ 0.125 ∧ (H a ^ 2).trace / 2 ≤ 0.2482 ∧
        |(H a ^ 3).trace| ≤ 0.0436 ∧ 3 * (H a ^ 4).trace ≤ 0.0235)) :
    ENNReal.ofReal (1.9038 - 7.26 * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) :=
  LengthBound.half_width_ge_of_covariances π S₀ S₁ hS₀ hS₁ c f hf P₀ hP₀ P₁ hP₁ ν α X hX hX0 hmiss H hH hrows

end LengthBound
end

/-! ## A lower bound on the mean length for two explicit covariance matrices -/

section
namespace LengthBound
open scoped Matrix

/-- **Mean length at least 2.06 at miss probability 5%, twenty rows from every fold.** There are
2,000 rows in ten folds of 200. Ten old models are each trained without one fold, and one new
model is trained without a new fold of 200 rows, twenty from every old fold: the rows `row a k j`
of fold `k`. Which rows are taken may be random, with a law `π` that is fixed before the data are
seen. The observation has 2,200 coordinates: `inl (k, i)` is the score of row `i` of fold `k` by
the old model trained without fold `k`, and `inr (l, j)` is the score of row `row a l j` of fold
`l` by the new model.

For a curve `ϱ` and a number `ρ` the observation is a centred normal vector with covariance
matrix `S ϱ ρ a`. Two scores by one model share an offset of variance `1000`, and every score has
variance `1` on top of it. The two scores of one row by two models have covariance `ϱ 1620`. Old
scores in two folds have covariance `ρ (ϱ 1601 - ϱ 1600)`. An old score and a new score in two
folds have covariance `ρ (ϱ 1621 - ϱ 1620)` if the old row is not in the new fold, and `0` if it
is; in one fold and at two rows they have covariance `0`.
* The first learner has the arccosine curve `ϱ₀` and `ρ = 0.45`; its observation has the law
  `P₀ a`.
* The second learner is the opponent. Its curve `ϱ₁` is a mixture of `C(c, 5) / C(1800, 5)` and
  `C(c, 6) / C(1800, 6)`, and `ρ = 1`. The law `P₁ a` is the joint law of its observation and of
  its error; the error has variance `f` and covariances `c` with the observation.

The error bar has half width `1.96 X`, where `X ≥ 0` may depend on the placement, the observation
and an independent random number with law `ν`; the uncorrected bar has `X = 1`. If the bar misses
the error of the second learner with probability `α`, on average over the placements, then the
mean of `X` under the first learner is at least `√4.29 / 1.5991 * (1.954 - 7.26 α)`. It is at
least `2.06` if `α ≤ 0.05`. Conversely, if the mean of `X` under the first learner is at most
`1.75`, then the bar misses the error of the second learner with probability above `8.3%`.

The bound is on the mean under the first learner only, at the price of the miss probability under
the second one; it is not a bound for every learner. That the two normal laws arise from
learners, and the passage from finitely many labels to normal scores, are not part of the
statement.

In the library: `LengthBound.half_width_ge_even_folds` in `LengthBound.HeadlineEven`. -/
theorem _root_.Headline.half_width_ge_even_folds {𝒜 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (row : 𝒜 → Fin 10 → Fin 20 → Fin 200) (hrow : ∀ a k, Function.Injective (row a k))
    (ϱ₀ ϱ₁ : ℕ → ℝ) (hϱ₀ : ∀ c : ℕ, ϱ₀ c = 0.724 - 1.24 * Real.arccos (c / 1800) / Real.pi)
    (hϱ₁ : ∀ c : ℕ, ϱ₁ c = 0.18 * ((c.choose 5 : ℝ) / (Nat.choose 1800 5 : ℝ)) + 0.82 * ((c.choose 6 : ℝ) / (Nat.choose 1800 6 : ℝ)))
    (S : (ℕ → ℝ) → ℝ → 𝒜 → Matrix ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20)) ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20)) ℝ)
    (hoo : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inl (k, i)) (.inl (l, j))
      = if k = l then 1000 + (if i = j then 1 else 0) else ρ * (ϱ 1601 - ϱ 1600))
    (hon : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inl (k, i)) (.inr (l, j)) = if k = l then (if i = row a l j then ϱ 1620 else 0)
      else if ∃ j', row a k j' = i then 0 else ρ * (ϱ 1621 - ϱ 1620))
    (hno : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inr (l, j)) (.inl (k, i)) = S ϱ ρ a (.inl (k, i)) (.inr (l, j)))
    (hnn : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inr (k, i)) (.inr (l, j)) = 1000 + (if (k, i) = (l, j) then 1 else 0))
    (f : ℝ) (hf : f = 1 + 1800 * (ϱ₁ 1601 - ϱ₁ 1600))
    (c : (Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20) → ℝ) (hco : ∀ p, c (.inl p) = (1 + 1800 * (ϱ₁ 1601 - ϱ₁ 1600)) / √2000)
    (hcn : ∀ p, c (.inr p) = (ϱ₁ 1620 + 1620 * (ϱ₁ 1621 - ϱ₁ 1620)) / √2000)
    (P₀ : Kernel 𝒜 (EuclideanSpace ℝ ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20))))
    (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S ϱ₀ 0.45 a))
    (P₁ : Kernel 𝒜 (EuclideanSpace ℝ (((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20)) ⊕ Unit)))
    (hP₁ : ∀ a, P₁ a = multivariateGaussian 0
      (Matrix.fromBlocks (S ϱ₁ 1 a) (Matrix.of fun i _ => c i) (Matrix.of fun _ i => c i) (Matrix.of fun _ _ => f)))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : (𝒜 × EuclideanSpace ℝ ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20))) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (α : ℝ) (hmiss : ((π ⊗ₘ P₁).prod ν).real
      {q | 1.96 * X ((q.1.1, WithLp.toLp 2 fun i => q.1.2 (Sum.inl i)), q.2) < |q.1.2 (Sum.inr ())|} = α) :
    ENNReal.ofReal (√4.29 / 1.5991 * (1.954 - 7.26 * α)) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) ∧
    (α ≤ 0.05 → ENNReal.ofReal 2.06 ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) ∧
    (∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) ≤ ENNReal.ofReal 1.75 → 0.083 < α) :=
  LengthBound.half_width_ge_even_folds π row hrow ϱ₀ ϱ₁ hϱ₀ hϱ₁ S hoo hon hno hnn f hf c hco hcn P₀ hP₀ P₁ hP₁ ν X hX hX0 α hmiss

end LengthBound
end

/-! ## Two more fits of a black box -/

section
namespace EchoFit

/-- **Two more fits are enough, every definition written out.** `K` folds with `b` points each,
`n = K b`. The learner may be any rule that does not look at the order of its training points.
`K` models have been trained; `D x` is the average of the sample variances of the held-out losses
inside the folds. Two more models are trained, one without a random group `G` of fold `q` and one
without a random group `H` of fold `k`, about `h` points each, where `30 log (e n) ≤ h ≤ a √n`.
The number `Ĉ` read from them estimates the part of the variance that `D` misses, with a mean
error of at most `C ℓ⁵ h^{-1/2}`. With the variance estimate `V = D + Ĉ`, or with this sum
restricted to the range from `0` to `κ₀ D` for a constant `κ₀ ≥ K`, the interval `m x ± z √(V /
n)` covers the average risk of the `K` models with the nominal probability, up to the stated
error, and `V` is close to the true variance `v = n E (m - T)²` in mean. The two tuning constants
`lam > 0` and `0 < θ < 1` of the second fit are `1/10` and `9/10` by default.

In the library: `EchoFit.two_more_fits_spelled` in `EchoFit.Spell`. -/
theorem _root_.Headline.two_more_fits (K : ℕ) (hK : 2 ≤ K) (lam θ : ℝ) (hlam : 0 < lam) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a A₀ c₀ Cω κ₀ : ℝ) (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T D : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, D x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the two more fits, for two different folds `k` and `q`. One outcome `s` consists of the data, a uniform number for each
    -- point of fold `q`, a fair coin, a uniform number for each point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (G H : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- first fit: every point of fold `q` is removed with probability `h / b`. `δ` is the change of the held-out losses of
      -- fold `k`, and `u` is `δ` minus its average
      (∀ s, G s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e s.1 ∅ (k, i) - e s.1 ({q} ×ˢ G s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second fit: a fair sign `ω`, weights `w`, and the point `i` of fold `k` is removed with probability `c w i`. `δ'` is
      -- the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = lam * √((h : ℝ) / b * D s.1)) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (θ / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e s.1 ∅ (q, j) - e s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `G` and over the other points of fold `q`
      (∀ s, Ĉ s = if G s = ∅ ∨ G s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ G s, δ' s j) / ((G s).card : ℝ) - (∑ j ∈ (G s)ᶜ, δ' s j) / ((G s)ᶜ.card : ℝ))) →
      -- the reading estimates the part of the true variance that the within-fold part `V₀` misses
      (Integrable (fun s => Ĉ s - (v - V₀)) μ ∧ ∫ s, |Ĉ s - (v - V₀)| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ)))) ∧
      -- two estimates of `v`: the sum `D + Ĉ`, and this sum restricted to the range from `0` to `κ₀ D`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ,
        ((∀ s, V s = D s.1 + Ĉ s) ∨ ∀ s, V s = min (max (D s.1 + Ĉ s) 0) (κ₀ * D s.1)) →
        -- coverage of the interval `m x ± z √(V / n)`, where `z` is the normal quantile; the root of a negative number is `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close to the true variance in mean
        Integrable (fun s => V s - v) μ ∧ ∫ s, |V s - v| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ))) :=
  EchoFit.two_more_fits_spelled K hK lam θ hlam hθ0 hθ1 a A₀ c₀ Cω κ₀ hc₀ hκ₀

end EchoFit
end

section
namespace EchoFit

/-- **The variance estimate with a floor and a cap, every definition written out.** The setting
is that of `Headline.two_more_fits`. The variance estimate is `V = D + min (max Ĉ 0) (κ D)`,
where `κ` is an explicit ratio of binomial coefficients. The interval `m x ± z √(V / n)` covers
at least with the nominal probability, up to the stated error, and exactly with this probability
if the missing part of the variance is not negative. In mean, `V` is close to the larger one of
the true variance `v` and its within-fold part `V₀`.

In the library: `EchoFit.two_more_fits_clipped_spelled` in `EchoFit.Spell`. -/
theorem _root_.Headline.two_more_fits_clipped (K : ℕ) (hK : 2 ≤ K) (lam θ : ℝ) (hlam : 0 < lam) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a A₀ c₀ Cω : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T D : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, D x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the two more fits, for two different folds `k` and `q`. One outcome `s` consists of the data, a uniform number for each
    -- point of fold `q`, a fair coin, a uniform number for each point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (G H : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- first fit: every point of fold `q` is removed with probability `h / b`. `δ` is the change of the held-out losses of
      -- fold `k`, and `u` is `δ` minus its average
      (∀ s, G s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e s.1 ∅ (k, i) - e s.1 ({q} ×ˢ G s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second fit: a fair sign `ω`, weights `w`, and the point `i` of fold `k` is removed with probability `c w i`. `δ'` is
      -- the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = lam * √((h : ℝ) / b * D s.1)) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (θ / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e s.1 ∅ (q, j) - e s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `G` and over the other points of fold `q`
      (∀ s, Ĉ s = if G s = ∅ ∨ G s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ G s, δ' s j) / ((G s).card : ℝ) - (∑ j ∈ (G s)ᶜ, δ' s j) / ((G s)ᶜ.card : ℝ))) →
      -- the constant `κ` is the largest possible ratio of the missing part `v - V₀` to the within-fold part `V₀`
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ s, V s = D s.1 + min (max (Ĉ s) 0) (κ * D s.1)) →
        -- the coverage of the interval `m x ± z √(V / n)` is at least nominal, up to the stated error
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b)))
            ≤ μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))}) ∧
        -- if the missing part is not negative, the coverage is nominal up to the same error
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close in mean to the larger one of the true variance and its within-fold part
        Integrable (fun s => V s - max v V₀) μ ∧ ∫ s, |V s - max v V₀| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ))) :=
  EchoFit.two_more_fits_clipped_spelled K hK lam θ hlam hθ0 hθ1 a A₀ c₀ Cω hc₀

end EchoFit
end

section
namespace EchoFit
open Function CVNet

/-- A few more fits are enough for a transformer fine-tuned with AdamW. Fixed: the architecture
`c`, the fine-tuning plan `f` (which entries are trained, and how), the numbers of folds and of
steps, the damping `ε`, the bounds `R, A, C₀` on frozen weights, hyperparameters and initial
values, the batch fraction `1/ρ`, the label noise `γ > 0` and a margin `μ > 0`. The constants do
not depend on the fold size `b`, the group size `h`, the law of the data, the frozen weights, the
hyperparameters, the initial values or the batches. If the expected cross-validated score is
below the chance level by at least `μ`, then `FewFits` holds: when the folds contribute equally,
two more fits for any one pair of folds give the nominal coverage and the right width, as in
`Headline.two_more_fits_clipped`; for folds with different initial values or batches, two more
fits for every pair of folds do. The errors are `ℓ⁵/√h` and `ℓ⁴/√n` with `ℓ` a constant times
`√(log (e n))`. BERT-Mini with all parameters trained is `EchoFit.bert_mini_few_fits` (and
`EchoFit.bert_mini_few_fits_instance`, where no hypothesis is left), Qwen3-0.6B with LoRA is
`EchoFit.qwen3_lora_few_fits`; logistic regression with a ridge penalty, solved exactly by any
solver, is `EchoFit.exact_ridge_logistic_few_fits`.

In the library: `EchoFit.transformer_adamw_few_fits` in `EchoFit.DFineTune`. -/
theorem _root_.Headline.few_fits_adamw (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) (a κ₀ A ρ C₀ : ℝ) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) : ∃ D C₁ C₂ : ℝ, 1 ≤ D ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (b h : ℕ), 2 ≤ b → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A)
        (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
          ∫ x, ((tfAdamW c f hR ce w₀ ε q init B).cv T (tfAdamW_regular c f hR ce w₀ hε hq init B)).Rhat x ∂sampleLaw K b P
            ≤ chance c.C ce - μ →
              FewFits ((tfAdamW c f hR ce w₀ ε q init B).cv T (tfAdamW_regular c f hR ce w₀ hε hq init B)) P h κ₀ C₁ C₂
                (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) :=
  EchoFit.transformer_adamw_few_fits c f hR ce K T hK hε a κ₀ A ρ C₀ hγ hμ

end EchoFit
end

section
namespace BlindFit

/-- **One look beats every schedule of refits, every definition written out.** `K` models have
been trained for cross-validation. The ratio `C / D` says by which factor the usual variance
estimate has to be corrected. Two more fits, the second chosen after the first, read this ratio
for every learner of the class. Any number `M` of more fits whose training sets are fixed before
a model is seen leaves an error of at least `1 / (5 (K + M))` with probability at least `39 /
100` for some learner of the same class, whatever the rule for the training sets and whatever the
estimator.

In the library: `BlindFit.adaptive_beats_every_schedule` in `BlindFit.Statements`. -/
theorem _root_.Headline.adaptive_beats_every_schedule (K : ℕ) (hK : 2 ≤ K) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M : ℕ,
    -- The data space is a set of `N` points with the uniform law `P`. The data `x` are `K` folds of `b` independent points; `n = K b`.
    -- A learner is a table `G` with `N × N` entries. The analyst does not know the table. `𝓛` is a class of learners
    ∃ (N : ℕ) (𝓛 : Set (Fin N → Fin N → ℝ)), 0 < N ∧
    ∀ (n ℓ : ℝ) (P : Measure (Fin N)) (PX : Measure (Fin K × Fin b → Fin N)),
      n = (K : ℝ) * b → ℓ = C₀ * √(Real.log (Real.exp 1 * n)) →
      P = (N : ℝ≥0∞)⁻¹ • Measure.count → (PX = Measure.pi fun _ => P) →
    -- `f G w`: the model returned by the learner `G` for the training set that contains the point `c` with multiplicity `w c`. It is
    -- a vector with `N` entries, and its loss at the point `a` is `sin (f G w a)`
    ∀ f : (Fin N → Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ, (∀ G w a, f G w a = (∑ c, w c * G a c) / √n) →
    -- `W x k B`: training set of fold `k`, all data outside fold `k` except the points `B`, as a list of multiplicities
    ∀ W : (Fin K × Fin b → Fin N) → Fin K → Finset (Fin K × Fin b) → Fin N → ℝ,
      (∀ x k B c, W x k B c = ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B ∧ x p = c).card : ℝ)) →
    -- `e G x B i`: loss at the held-out point `i` of the model of its fold, trained without the points `B`. `R G x k`: risk of the
    -- model of fold `k` at a new point
    ∀ (e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ)
      (R : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → ℝ),
      (∀ G x B i, e G x B i = Real.sin (f G (W x i.1 B) (x i))) → (∀ G x k, R G x k = (∑ a, Real.sin (f G (W x k ∅) a)) / N) →
    -- the two parts of the variance: `D G` is the average variance of the loss of a model at a new point, `C G` is the sum of the
    -- covariances of held-out losses from different folds, divided by `n`
    ∀ D C : (Fin N → Fin N → ℝ) → ℝ,
      (∀ G, D G = (∑ k, ∫ x, (∑ a, (Real.sin (f G (W x k ∅) a) - R G x k) ^ 2) / N ∂PX) / K) →
      (∀ G, C G = (∑ i, ∑ j, if i.1 = j.1 then 0 else ∫ x, (e G x ∅ i - R G x i.1) * (e G x ∅ j - R G x j.1) ∂PX) / n) →
    -- **Conditions.** For every learner of the class `D G + C G` is the variance of the cross-validation error, scaled by `n`, and it
    -- is at least `1 / 4`. With probability at least `1 - 1 / n⁸`, after any set `B` of at most `b` points has been removed, one more
    -- removal moves a held-out loss by at most `ℓ / √n`, and the tables of first-order and second-order changes have operator norm
    -- at most `ℓ`
    (∀ G ∈ 𝓛, D G + C G = n * ∫ x, ((∑ i, e G x ∅ i) / n - (∑ k, R G x k) / K) ^ 2 ∂PX ∧ 1 / 4 ≤ D G + C G ∧
      ∃ good : Set (Fin K × Fin b → Fin N), 1 - 1 / n ^ 8 ≤ PX.real good ∧ ∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ b →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e G x B i - e G x (insert j B) i| ≤ ℓ / √n) ∧
        ∀ (k : Fin K) (a : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              a j * (e G x B (k, i) - e G x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), a j' *
                (e G x B (k, i) - e G x (insert j B) (k, i) - e G x (insert j' B) (k, i)
                  + e G x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2) ∧
    -- **(a) Two more fits, the second chosen after the first, for every learner of the class.** One outcome `s` consists of the data, a
    -- uniform number for each point of fold `q`, a fair coin, a uniform number for each point of fold `k`; all are independent
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (μ : Measure ((Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (Dh : (Fin K × Fin b → Fin N) → ℝ) (S H : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ch : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      h = Nat.sqrt b →
      (μ = PX.prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- `Dh x`: average of the sample variances of the held-out losses inside the folds
      (∀ x, Dh x = (∑ k : Fin K, (∑ i : Fin b, (e G x ∅ (k, i) - (∑ j : Fin b, e G x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- first extra fit, the model of fold `k` without a random group `S` of fold `q`: every point is removed with probability `h / b`.
      -- `δ` is the change of the held-out losses of fold `k`, and `u` is `δ` minus its average
      (∀ s, S s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e G s.1 ∅ (k, i) - e G s.1 ({q} ×ˢ S s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second extra fit, the model of fold `q` without a random group `H` of fold `k`: a fair sign `ω`, weights `w`, and the point `i`
      -- is removed with probability `c w i`. `δ'` is the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = √((h : ℝ) / b * Dh s.1) / 10) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (9 / 10 / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e G s.1 ∅ (q, j) - e G s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `S` and over the other points of fold `q`
      (∀ s, Ch s = if S s = ∅ ∨ S s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ S s, δ' s j) / ((S s).card : ℝ) - (∑ j ∈ (S s)ᶜ, δ' s j) / ((S s)ᶜ.card : ℝ))) →
      -- the quotient `Ch / Dh` is close to `C G / D G`
      ∀ t : ℝ, 0 < t → μ.real {s | t < |Ch s / Dh s.1 - C G / D G|}
        ≤ C₀ * Real.log (Real.exp 1 * n) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    -- **(b) `M` more fits whose training sets are fixed before any model is seen.** `y = (x, coins)`. The rule `plan` chooses the
    -- training sets from the data and the coins, as arbitrary real multiplicities. The estimator `est` sees the data, the coins, the
    -- `K` models of the folds and the `M` further models. For some learner of the class it misses `C G / D G` by at least
    -- `1 / (5 (K + M))` with probability at least `39 / 100`
    ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (Fin K × Fin b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((Fin K × Fin b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ (PX.prod ν).real {y | 1 / (5 * ((K : ℝ) + M))
        ≤ |est (y, fun k => f G (W y.1 k ∅), fun s => f G (plan y s)) - C G / D G|} :=
  BlindFit.adaptive_beats_every_schedule K hK

end BlindFit
end

section
namespace OneFit

/-- **One more fit is enough, every definition written out.** `K` folds with `b` points each, `n
= K b`. The learner may be any rule that does not look at the order of its training points. `K`
models have been trained and their held-out losses are known; `W x` is the average of the sample
variances of the held-out losses inside the folds. One more model `f` is trained: the model of
fold `q` without a random list `D` of about `h` points of fold `k`, where points with a large
held-out loss are more likely to be on the list. The number `Ĉ` read from it estimates the part
of the variance that `W` misses, with a mean error of at most `C ρ`, where `ρ = n h^{-3/2} + ℓ³ h
/ n`; for `h` of the order `n^{4/5}` this is of the order `ℓ³ n^{-1/5}`. With the variance
estimate `V = W + Ĉ`, or with this sum restricted to the range from `0` to `κ₀ W` for a constant
`κ₀ ≥ K`, the interval `m x ± z √(V / n)` covers the average risk of the `K` models with the
nominal probability, up to the stated error, and `V` is close to the true variance `v = n E (m -
T)²` in mean. The number `A₀` is a known bound for the losses, and `0 < s < 1` is a tuning
constant.

In the library: `OneFit.one_more_fit_spelled` in `OneFit.ESpell`. -/
theorem _root_.Headline.one_more_fit (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀)
    (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- at most `h` points are removed on average; `ρ` is the error of the reading, with `n = K b`
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, W x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the additional fit, for two different folds `k` and `q`. One outcome `y` consists of the data and a uniform number for each
    -- point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ)
      (p : (Fin K × Fin b → Z) → Fin b → ℝ) (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b))
      (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ) (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * e x ∅ (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the only additional training run: the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, e y.1 ∅ (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - e y.1 ∅ (k, i)) / p y.1 i) / b)) →
      -- the reading estimates the part of the true variance that the within-fold part `V₀` misses
      (Integrable (fun y => Ĉ y - (v - V₀)) μ ∧ ∫ y, |Ĉ y - (v - V₀)| ∂μ ≤ C * ρ) ∧
      -- two estimates of `v`: the sum `W + Ĉ`, and this sum restricted to the range from `0` to `κ₀ W`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + Ĉ y) ∨ ∀ y, V y = min (max (W y.1 + Ĉ y) 0) (κ₀ * W y.1)) →
        -- coverage of the interval `m x ± z √(V / n)`, where `z` is the normal quantile; the root of a negative number is `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close to the true variance in mean
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ :=
  OneFit.one_more_fit_spelled K hK s A₀ c₀ Cω κ₀ hs0 hs1 hA hc₀ hκ₀

end OneFit
end

section
namespace OneFit

/-- **The variance estimate with a floor and a cap, every definition written out.** The setting
is that of `Headline.one_more_fit`. The variance estimate is `V = W + min (max Ĉ 0) (κ W)`, where
`κ` is an explicit ratio of binomial coefficients. The interval `m x ± z √(V / n)` covers at
least with the nominal probability, up to the stated error, and exactly with this probability if
the missing part of the variance is not negative. In mean, `V` is close to the larger one of the
true variance `v` and its within-fold part `V₀`.

In the library: `OneFit.one_more_fit_clipped_spelled` in `OneFit.ESpell`. -/
theorem _root_.Headline.one_more_fit_clipped (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀)
    (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- at most `h` points are removed on average; `ρ` is the error of the reading, with `n = K b`
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, W x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the additional fit, for two different folds `k` and `q`. One outcome `y` consists of the data and a uniform number for each
    -- point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ)
      (p : (Fin K × Fin b → Z) → Fin b → ℝ) (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b))
      (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ) (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * e x ∅ (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the only additional training run: the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, e y.1 ∅ (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - e y.1 ∅ (k, i)) / p y.1 i) / b)) →
      -- the constant `κ` is the largest possible ratio of the missing part `v - V₀` to the within-fold part `V₀`
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ y, V y = W y.1 + min (max (Ĉ y) 0) (κ * W y.1)) →
        -- the coverage of the interval `m x ± z √(V / n)` is at least nominal, up to the stated error
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ≤ μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))}) ∧
        -- if the missing part is not negative, the coverage is nominal up to the same error
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close in mean to the larger one of the true variance and its within-fold part
        Integrable (fun y => V y - max v V₀) μ ∧ ∫ y, |V y - max v V₀| ∂μ ≤ C * ρ :=
  OneFit.one_more_fit_clipped_spelled K hK s A₀ c₀ Cω hs0 hs1 hA hc₀

end OneFit
end

section
namespace OneFit

/-- **`K` training runs in total are enough, every definition written out.** `K` folds with `b`
points each, `n = K b`. The learner may be any rule that does not look at the order of its
training points. For every fold `a ≠ q` the ordinary model is trained and scored on fold `a`;
these are `K - 1` training runs, and their average held-out loss is the estimate `m`. The `K`-th
and last training run gives the model `f` of fold `q` without a random list `D` of about `h`
points of fold `k`, where points with a large held-out loss are more likely to be on the list.
The ordinary model of fold `q` is not trained, and the points of fold `q` do not enter `m`; they
are used only to read the missing part of the variance from `f`. With the variance estimate `V =
W + (K-2)/(K-1) Ĉ`, or with this sum restricted to the range from `0` to `κ₀ W` for a constant
`κ₀ ≥ K`, the interval `m x ± z √(V / ((K - 1) b))` covers the average risk `T` of the `K - 1`
ordinary models with the nominal probability, up to the stated error, and `V` is close to the
true variance `v = (K - 1) b E (m - T)²` in mean. The number `A₀` is a known bound for the
losses, and `0 < s < 1` is a tuning constant.

In the library: `OneFit.last_fit_spelled` in `OneFit.ELastSpell`. -/
theorem _root_.Headline.last_fit (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hc₀ : 0 < c₀)
    (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ ρ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- at most `h` points are removed on average; `ρ` is the error of the reading, with `n = K b`
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ρ = (K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    -- `e x B i`: loss at the held-out point `i` of a model trained on the other folds without the points `B`. This table is used
    -- to state the assumption on the learner; only the models listed further below are trained
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (good : Set (Fin K × Fin b → Z)),
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the first `K - 1` training runs: one ordinary model for every fold `a ≠ q`. `g x i` is its loss at the held-out point `i`, and
    -- `R x a` is its risk at a new point. Nothing is said about `g` and `R` for the fold `q`: its ordinary model is not trained
    ∀ (k q : Fin K), k ≠ q → ∀ (g : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ),
      (∀ x i, i.1 ≠ q → g x i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1).val.map x) (x i)) →
      (∀ x a, a ≠ q → R x a = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ ∂P) →
      -- the estimate, the target and the average within-fold sample variance, over the `K - 1` folds different from `q`
      (∀ x, m x = (∑ a ∈ univ.erase q, ∑ i : Fin b, g x (a, i)) / (((K : ℝ) - 1) * b)) →
      (∀ x, T x = (∑ a ∈ univ.erase q, R x a) / ((K : ℝ) - 1)) →
      (∀ x, W x = (∑ a ∈ univ.erase q, (∑ i : Fin b, (g x (a, i) - (∑ j : Fin b, g x (a, j)) / b) ^ 2) / ((b : ℝ) - 1))
        / ((K : ℝ) - 1)) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = ((K : ℝ) - 1) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ a ∈ univ.erase q, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ - R x a) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) - 1)) →
    -- the last training run. One outcome `y` consists of the data and a uniform number for each point of fold `k`; all are
    -- independent
    ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ) (p : (Fin K × Fin b → Z) → Fin b → ℝ)
      (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b)) (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ)
      (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * g x (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, g y.1 (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - g y.1 (k, i)) / p y.1 i) / b)) →
      -- two estimates of `v`: the sum `W + (K-2)/(K-1) Ĉ`, and this sum restricted to the range from `0` to `κ₀ W`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) ∨
          ∀ y, V y = min (max (W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) 0) (κ₀ * W y.1)) →
        -- coverage of the interval `m x ± z √(V / ((K - 1) b))`, where `z` is the normal quantile; the root of a negative number is
        -- `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))} - (1 - α)|
            ≤ C * √ρ + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close to the true variance in mean
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * ρ :=
  OneFit.last_fit_spelled K hK s A₀ c₀ Cω κ₀ hs0 hs1 hA hc₀ hκ₀

end OneFit
end

section
namespace OneFit

/-- **The dividing line, every definition written out.** One class of learners is chosen for a
bound `M₀`. (a) After a look at the held-out losses of fold `k`, one fit gives the ratio of the
two parts of the variance, for every learner of the class. The first statement of (a) uses the
model of fold `k` and this fit only, so two fits in total are enough. The second statement does
not use the model of fold `q`, so the last of `K` fits can take this place. (b) If all training
sets are fixed before a model has been seen, `K` fold models and up to `M₀` further models are
not enough.

In the library: `OneFit.one_fit_line_spelled` in `OneFit.FLineSpell`. -/
theorem _root_.Headline.one_fit_line (K : ℕ) (hK : 2 ≤ K) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M₀ : ℕ,
    -- The data space is a set of `N` points with the uniform law `P`. The data `x` are `K` folds of `b` independent points; `n = K b`.
    -- A learner is a table `G` with `N × N` entries. The analyst does not know the table. `𝓛` is a class of learners
    ∃ (N : ℕ) (𝓛 : Set (Fin N → Fin N → ℝ)), 0 < N ∧
    ∀ (n ℓ : ℝ) (P : Measure (Fin N)) (PX : Measure (Fin K × Fin b → Fin N)),
      n = (K : ℝ) * b → ℓ = C₀ * √(Real.log (Real.exp 1 * n)) →
      P = (N : ℝ≥0∞)⁻¹ • Measure.count → (PX = Measure.pi fun _ => P) →
    -- `f G w`: the model returned by the learner `G` for the training set that contains the point `c` with multiplicity `w c`. It is
    -- a vector with `N` entries, and its loss at the point `a` is `sin (f G w a)`
    ∀ f : (Fin N → Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ, (∀ G w a, f G w a = (∑ c, w c * G a c) / √n) →
    -- `W x k B`: training set of fold `k`, all data outside fold `k` except the points `B`, as a list of multiplicities
    ∀ W : (Fin K × Fin b → Fin N) → Fin K → Finset (Fin K × Fin b) → Fin N → ℝ,
      (∀ x k B c, W x k B c = ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B ∧ x p = c).card : ℝ)) →
    -- `e G x B i`: loss at the held-out point `i` of the model of its fold, trained without the points `B`. `R G x k`: risk of the
    -- model of fold `k` at a new point
    ∀ (e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ)
      (R : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → ℝ),
      (∀ G x B i, e G x B i = Real.sin (f G (W x i.1 B) (x i))) → (∀ G x k, R G x k = (∑ a, Real.sin (f G (W x k ∅) a)) / N) →
    -- the two parts of the variance: `D G` is the average variance of the loss of a model at a new point, `C G` is the sum of the
    -- covariances of held-out losses from different folds, divided by `n`
    ∀ D C : (Fin N → Fin N → ℝ) → ℝ,
      (∀ G, D G = (∑ k, ∫ x, (∑ a, (Real.sin (f G (W x k ∅) a) - R G x k) ^ 2) / N ∂PX) / K) →
      (∀ G, C G = (∑ i, ∑ j, if i.1 = j.1 then 0 else ∫ x, (e G x ∅ i - R G x i.1) * (e G x ∅ j - R G x j.1) ∂PX) / n) →
    -- **Conditions.** For every learner of the class `D G` is at least `1 / 4`, and `D G + C G` is the variance of the
    -- cross-validation error, scaled by `n`, and at least `1 / 4`. With probability at least `1 - 1 / n⁸`, after any set `B` of at
    -- most `b` points has been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and the tables of first-order
    -- and second-order changes have operator norm at most `ℓ`
    (∀ G ∈ 𝓛, 1 / 4 ≤ D G ∧ D G + C G = n * ∫ x, ((∑ i, e G x ∅ i) / n - (∑ k, R G x k) / K) ^ 2 ∂PX ∧ 1 / 4 ≤ D G + C G ∧
      ∃ good : Set (Fin K × Fin b → Fin N), 1 - 1 / n ^ 8 ≤ PX.real good ∧ ∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ b →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e G x B i - e G x (insert j B) i| ≤ ℓ / √n) ∧
        ∀ (k : Fin K) (a : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              a j * (e G x B (k, i) - e G x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), a j' *
                (e G x B (k, i) - e G x (insert j B) (k, i) - e G x (insert j' B) (k, i)
                  + e G x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2) ∧
    -- **(a) One fit chosen after a look, for every learner of the class.** One outcome `y` consists of the data and of an independent
    -- uniform number for each point of fold `k`
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (μ : Measure ((Fin K × Fin b → Fin N) × (Fin b → ℝ)))
      (p : (Fin K × Fin b → Fin N) → Fin b → ℝ) (S : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → Finset (Fin b))
      (g : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → Fin N → ℝ) (Ch : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → ℝ)
      (V : (Fin K × Fin b → Fin N) → Fin K → ℝ),
      h = ⌈n ^ (4 / 5 : ℝ)⌉₊ →
      (μ = PX.prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the look: the point `i` of fold `k` enters the group `S` with a probability that grows linearly with its held-out loss
      (∀ x i, p x i = h * (2 + e G x ∅ (k, i)) / (3 * b)) →
      (∀ y, S y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the one fit: the model `g y` is trained on the data outside fold `q` without the group `S`
      (∀ y, g y = f G (W y.1 q ({k} ×ˢ S y))) →
      -- the reading: the loss of `g` on fold `q` is compared with its loss on the group `S`, weighted by the inverse probabilities
      -- and corrected with the old losses of fold `k`. The model `f G (W y.1 q ∅)` is not used
      (∀ y, Ch y = 3 * ((K : ℝ) - 1) * b / h * ((∑ i, e G y.1 ∅ (k, i)) / b
        + (∑ i ∈ S y, (Real.sin (g y (y.1 (k, i))) - e G y.1 ∅ (k, i)) / p y.1 i) / b
        - (∑ j, Real.sin (g y (y.1 (q, j)))) / b)) →
      -- `V x l`: sample variance of the held-out losses of fold `l`
      (∀ x l, V x l = (∑ i, (e G x ∅ (l, i) - (∑ j, e G x ∅ (l, j)) / b) ^ 2) / ((b : ℝ) - 1)) →
      -- the quotient of `Ch` and a sample variance is close to `C G / D G`. The first statement uses the sample variance of fold `k`, so
      -- the only models are that of fold `k` and `g`: two models are trained in total. The second statement uses the average over the
      -- folds other than `q`: `K` models in total. The third one uses the average over all folds: `K + 1` models in total
      ∀ t : ℝ, 0 < t →
        μ.real {y | t < |Ch y / V y.1 k - C G / D G|}
          ≤ C₀ * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t) ∧
        μ.real {y | t < |Ch y / ((∑ l ∈ univ.erase q, V y.1 l) / ((K : ℝ) - 1)) - C G / D G|}
          ≤ C₀ * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t) ∧
        μ.real {y | t < |Ch y / ((∑ l, V y.1 l) / K) - C G / D G|}
          ≤ C₀ * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t)) ∧
    -- **(b) `K` fold models and `M` more fits, for any `M` up to `M₀`, whose training sets are fixed before any model is seen.**
    -- `y = (x, coins)`. The rule `plan` chooses the training sets from the data and the coins, as arbitrary real multiplicities. The
    -- estimator `est` sees the data, the coins, the `K` models of the folds and the `M` further models. For some learner of the class it
    -- misses `C G / D G` by at least `1 / (5 (K + M))` with probability at least `39 / 100`
    ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (Fin K × Fin b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((Fin K × Fin b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ (PX.prod ν).real {y | 1 / (5 * ((K : ℝ) + M))
        ≤ |est (y, fun k => f G (W y.1 k ∅), fun s => f G (plan y s)) - C G / D G|} :=
  OneFit.one_fit_line_spelled K hK

end OneFit
end

/-! ## Random forests: the deletions are already there -/

section
namespace CVNet

/-- Random forests: exact deletions without growing a tree, for any number of trees. Fold `k`
grows `B` trees; each tree draws `m` positions of the training set with replacement and is grown
by an arbitrary measurable `rule` from the drawn points, its own random number and the drawn
positions. `S` is the list of all drawn positions and random numbers; it is fixed, so it may have
any law independent of the data and may be shared by the folds. The model without the training
point `q` is the average of the trees that did not draw `q` (a fixed prediction if there is
none). If the losses of these models at a new point are square integrable (`SqInt`), then (1) the
within-fold sample variance is unbiased, `E D̂ = D`; (2) `s² = D + E Q(Δ)` with the table `Δ` of
these deletions; (3) the variance estimate `V̂ = D̂ + Q(P_b d)` satisfies `|E V̂ - s²| ≤
(2/√(b-1) + 1/(b-1)) n⁻¹ ∑ E d_{pq}²`. The score is any measurable function of the averaged
output, the zero-one loss of the majority vote included.

In the library: `CVNet.random_forest_exact` in `CVNet.Bagging.SquareIntegrable`. -/
theorem _root_.Headline.forest_deletions {Z : Type u} [MeasurableSpace Z] {K b B m : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰] {ι : Type v} (R : TreeSpec Z 𝒰 ι m ((K - 1) * b))
    (o : TrainOrder K b) (P : Measure Z) [IsProbabilityMeasure P] (S : Fin K → Fin B → (Fin m → Fin ((K - 1) * b)) × 𝒰)
    (h : ((bootstrapForest R o).run S).SqInt P) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, ((bootstrapForest R o).run S).Dhat x ∂sampleLaw K b P = ((bootstrapForest R o).run S).Dn P ∧
    ((bootstrapForest R o).run S).s2 P = ((bootstrapForest R o).run S).Dn P + ∫ x, Qform (((bootstrapForest R o).run S).Delta P x) ∂sampleLaw K b P ∧
    |∫ x, ((bootstrapForest R o).run S).Vhat x ∂sampleLaw K b P - ((bootstrapForest R o).run S).s2 P| ≤ looFactor b * ((bootstrapForest R o).run S).tableEnergy P :=
  CVNet.random_forest_exact R o P S h hK hb

end CVNet
end

section
namespace CVNet
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰] {m B : ℕ}

/-- Random forests with `B ≥ √n` trees: the bias of the variance estimate is at most `C/√n`. The
trees draw `m ≤ (K-1) b` positions with replacement; all trees of all folds are independent of
each other and of the data; their outputs lie in `[lo, hi]`; the score `ℓ z` has a first
derivative bounded by `G₁` and a second derivative bounded by `G₂` there (one-sided at the end
points). Then `|E V̂ - s²| ≤ 3√(2K) ((hi-lo)(2.48 G₁ + (hi-lo) G₂))² / √n`, with expectations
over the draws and the data, for every rule of growing trees and every law of the data. Folds
that reuse one random state draw the same positions and are not covered;
`Headline.forest_deletions` holds for them.

In the library: `CVNet.random_forest_scalar` in `CVNet.Bagging.ForestExamples`. -/
theorem _root_.Headline.forest_bias (R : TreeSpec Z 𝒰 Unit m ((K - 1) * b)) (o : TrainOrder K b) {ℓ ℓ' ℓ'' : Z → ℝ → ℝ} (hR : R.score = fun z v => ℓ z (v ())) {lo hi G₁ G₂ M : ℝ}
    (h1 : ∀ z, ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt (ℓ z) (ℓ' z t) (Set.Icc lo hi) t) (h2 : ∀ z, ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt (ℓ' z) (ℓ'' z t) (Set.Icc lo hi) t)
    (hd1 : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ' z t| ≤ G₁) (hd2 : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ'' z t| ≤ G₂) (hM : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ z t| ≤ M)
    (hrule : ∀ u D z ζ a, R.rule u D z ζ a ∈ Set.Icc lo hi) (hno : ∀ ζ a, R.noTree ζ a ∈ Set.Icc lo hi)
    (νU : Measure 𝒰) [IsProbabilityMeasure νU] (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : m ≤ (K - 1) * b) (hB : √((K : ℝ) * b) ≤ B) :
    |(bootstrapForest R o).meanVhat (treeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (treeLaw K b m νU) P B|
      ≤ 3 * √(2 * K) * ((hi - lo) * (2.48 * G₁ + (hi - lo) * G₂)) ^ 2 / √((K : ℝ) * b) :=
  CVNet.random_forest_scalar R o hR h1 h2 hd1 hd2 hM hrule hno νU P hK hb hm hB

end CVNet
end

/-! ## Reading the correction from a single training pass -/

section
namespace CVNet

/-- Reading the cross-fold covariance from a single training pass. `LInst κ` is the class of all
`K`-fold problems, of any sample size, dimension and law, whose training is a fixed number of
steps of a gradient method that is linear in the history (momentum, weight decay and step-size
schedules are special cases) with the constants `κ`. No model is retrained: tangents are carried
along the recorded training run of each fold. `Ĉ_h` reads `h` sources per fold; `Ĉ_h^ξ` attaches
one random sign to each source and then needs one forward and one backward pass per ordered pair
of folds. (1) For every `ε > 0` there is a constant `C` such that for all instances and all `1 ≤
h ≤ b` each of `E|Ĉ_h - C_n| + E|Ĉ_h^ξ - C_n|`, `E|D̂ + Ĉ_h - s²|` and `E|D̂ + Ĉ_h^ξ - s²|` is at
most `C n^ε (h/n + h^{-1/2} + n^{-1/2})`; expectations are over the sample (`∂I.law`), the
sources (`srcMean h`) and the signs (`signMean`). (2) For all `σ, τ, η > 0` there is `N` such
that for `b ≥ N`, `b^τ ≤ h ≤ b^{1-τ}` and `s² ≥ σ²` the coverage of both intervals is within `η`
of `1 - α`.

In the library: `CVNet.trace_reading_history_rad` in `CVNet.Reading.Rademacher`. -/
theorem _root_.Headline.single_pass (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : LInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => signMean fun ξ => ∫ x, |I.ChatRad h a ξ x - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.Chat h a x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.ChatRad h a ξ x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.Chat h a x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.ChatRad h a ξ x)}) - (1 - α)|
            ≤ η) :=
  CVNet.trace_reading_history_rad κ

end CVNet
end

section
namespace CVNet

/-- The same reading without a bound on losses and responses. The gradient of the training loss
and the score may depend on a response `y z`; their derivatives of orders zero to three are at
most `C (1 + |y z| + ‖e‖)^c`, and `y` only needs bounded moments of all orders, so regression
with squared loss and Gaussian noise is included. `V̂` is the variance estimate that deletes
points and retrains. `C` depends only on the table `κ` and on `ε`, and `N` only on `κ, σ, z, α,
τ, η`. (1) `E|V̂ - s²| ≤ C n^{-1/2+ε}`, and for `1 ≤ h ≤ b` the error of the reading from a
single training pass (`ReadRad`, with and without random signs) is at most `C n^ε (h/n + h^{-1/2}
+ n^{-1/2})`. (2) For `b ≥ N` and `s² ≥ σ²` four conclusions hold together (`BarsOK`), for the
readings from a single training pass (`b^τ ≤ h ≤ b^{1-τ}`) and for deletion and retraining: the
coverage is within `η` of `1 - α`, and the ratio of widths differs from 1 by at most `η` in mean
absolute value.

In the library: `CVNet.trace_reading_history_rad_response` in `CVNet.Unbounded.Response`. -/
theorem _root_.Headline.single_pass_unbounded (κ : ConstP) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInstR.{u} κ,
      (Integrable (fun x => I.cv.Vhat x) I.law ∧ ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε)) ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
        ReadRad I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : LInstR.{u} κ,
      N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → BarsOK I.cv I.P (I.S.dfold κ.T) τ z α η) :=
  CVNet.trace_reading_history_rad_response κ

end CVNet
end

section
namespace CVNet
open Reading ScoreAux Pooled

/-- Two folds suffice. For symmetric training (one initial value for all folds, sample weights
that depend only on the position inside the fold; full batch is a special case) and two folds `k
≠ l` fixed in advance, `h` sources are drawn per fold uniformly without replacement (`srcMean`),
and every source of fold `l` carries an independent sign (`signMean`). (1) For `1 ≤ h ≤ b`,
`E|Ĉ^{pair}_{kl} - C_n|` and `E|D̂ + Ĉ^{pair}_{kl} - s²|` are at most `C n^ε (h/n + h^{-1/2} +
n^{-1/2})`, with and without signs. (2) For `b ≥ N`, `b^τ ≤ h ≤ b^{1-τ}` and `s² ≥ σ²`, `|P(R̄ ∈
R̂ ± z √(max(D̂ + Ĉ^{pair}_{kl}, 0)/n)) - (1 - α)| ≤ η`, with and without signs. `C` depends only
on the table of constants and `ε`, and `N` only on the table of constants and `σ, z, α, τ, η`;
neither depends on the instance, the pair of folds or `h`.

In the library: `CVNet.trace_reading_two_folds` in `CVNet.TwoFolds.Main`. -/
theorem _root_.Headline.two_folds (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.S.ChatPair κ.T h k l x a - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l →
        ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))}) - (1 - α)| ≤ η) :=
  CVNet.trace_reading_two_folds κ

end CVNet
end

section
namespace PolyPrice
open PriceOfTable hiding Pt
open CVNet

/-- The main theorem with a reading of two folds only. For every number of folds `K ≥ 2`, number
of steps `T ≥ 1`, level `α ∈ (0,1)` and accuracy `ε > 0`, with `c = cKT K T` (1 for one step,
`μ_K` for two or more), there are a table of constants `κ`, a margin `δ > 0` and, for every `b ≥
2`, a pair of populations `D b` (one training rule with step size 1, full batch and one initial
value for all folds) such that the following holds. (1) The reading of two folds is accurate
uniformly on the symmetric class: for all instances with true variance at least `σ²` (one initial
value for all folds, sample weights that depend only on the position inside the fold), any two
folds `k ≠ l` fixed in advance, `b^ρ ≤ h ≤ b^{1-ρ}` and all large enough sample sizes, the
interval that keeps the training trajectories of the folds `k`, `l` only and uses one forward and
one backward pass has coverage within `η` of `1-α` and expected width at most
`(1+η)·2z_{α/2}√(s²/n)`. (2) Keeping only the loss tables costs the factor `√(1+c)`, as in part
(2) of `Headline.main`. (3) On the same pairs `D b` the reading of two folds costs the factor 1:
coverage at least `1-α-ε` on both populations, a variance estimate close to `1+c` on the hard and
to the within-fold variance `D` on the easy population with mean absolute error at most `ε`, and
expected width at most `1+ε` times the textbook width on the easy population. (4) The reading of
all pairs of folds also costs the factor 1, as in part (3) of `Headline.main`. (5) The factor in
(2) cannot be larger, as in part (4) of `Headline.main`.

In the library: `PolyPrice.headline_two_folds` in `PolyPrice.TwoFold`. -/
theorem _root_.Headline.main_two_folds (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym →
        ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, N ≤ I.b → SrcOK ρ I.b h → σ ^ 2 ≤ I.cv.s2 I.P →
          |pairCover I h k l (zq (α / 2)) - (1 - α)| ≤ η ∧
          pairWidth I h k l (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
          PathPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (k l : Fin κ.K) (h : ℕ), N ≤ b → k ≠ l → SrcOK ρ b h →
          1 - α - ε ≤ pairCover (D b hb).hard h k l (zq (α / 2)) ∧
          1 - α - ε ≤ pairCover (D b hb).easy h k l (zq (α / 2)) ∧
          pairErr (D b hb).hard h k l (1 + cKT K T) ≤ ENNReal.ofReal ε ∧
          pairErr (D b hb).easy h k l (D b hb).dE ≤ ENNReal.ofReal ε ∧
          pairWidth (D b hb).easy h k l (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          readErr (D b hb).hard h w all (1 + cKT K T) ≤ ENNReal.ofReal ε ∧
          readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) :=
  PolyPrice.headline_two_folds K T hK hT hα hα1 hε

end PolyPrice
end

section
namespace CVNet
open Function
variable (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool)

/-- Fine-tuning a transformer by mini-batch momentum gradient descent with weight decay, under
elementary conditions. The network structure `c`, the fine-tuning plan `f` (LoRA, partial
training or full fine-tuning), `K` and `T` are fixed. The law of the sample `(s, y)` is
arbitrary, except that given the input the conditional probability of every class is at least `γ
> 0`. The pre-trained weights are arbitrary with `‖w₀‖ ≤ R` and may vary with `n`; the initial
values of the folds have norm at most `C₀`; step sizes, weight decay and momentum coefficients
are at most `A` in absolute value (arbitrary warm-up and decay schedules); batches are fixed in
advance, independently of the data, and contain at least the fraction `1/ρ` of the training set.
Training uses the cross-entropy; the evaluation score is the cross-entropy or the multiclass
Brier score, and the expected cross-validation score is at least `κ₀` below chance level. For `b
≥ n₀` the four conclusions `BarsOK` hold, with `n₀` uniform in everything else.

In the library: `CVNet.transformer_vocab_sgd` in `CVNet.Transformer.VocabularyMinibatch`. -/
theorem _root_.Headline.transformer (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ)
        (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
          (∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ ρ * (B k t).card) →
            ∫ x, ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ →
              BarsOK ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).toCV T) P
                ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).dfold T) τ z α η :=
  CVNet.transformer_vocab_sgd c f hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hη

end CVNet
end

section
namespace CVNet
open Function

/-- Fine-tuning a transformer with AdamW, with initial values and batches drawn at random. Fixed
are the network structure `c`, the fine-tuning plan `f`, the number of folds `K ≥ 2` and of steps
`T`, the damping `ε > 0` (added as `ε²` under the square root), the bounds `R`, `A` and `C₀`, the
batch fraction `1/ρ`, the label noise `γ > 0`, the margin `κ₀ > 0` and `0 < τ < 1/2`. The seed
`w` has an arbitrary law `ν` and is independent of the data. The initial values are a measurable
function of the seed with norm at most `C₀`; every batch is a random nonempty set of training
points that contains at least the fraction `1/ρ` of the training set; the hyperparameters satisfy
`0 ≤ β₁, β₂ < 1`, and step sizes and weight decay are at most `A` in absolute value. For all
large `b`: (1) there is an integer `h` with `b^τ ≤ h ≤ b^{1-τ}`; (2) for every seed the training
is AdamW on the average cross-entropy of the batch, written out line by line in `TfAdamWSteps`;
(3) let `G` be the set of seeds for which the expected cross-validation score is at least `κ₀`
below chance level. For the two intervals read from a single training pass and for the interval
from deletion and retraining, the coverage, averaged over seeds and data, is within `η + ν(Gᶜ)`
of `1 - α`, and over the seeds in `G` the mean of `|width / ideal width - 1|` is at most `η`
(`SeedBars`). The version with gradient clipping and with random noise in the training passes
(dropout, random augmentation) is `CVNet.transformer_fine_tuning_recipe`; the same with a damping
of the size of the gradients is `CVNet.transformer_tensor_adamw_recipe`.

In the library: `CVNet.transformer_random_seed_adamw` in `CVNet.SeedAdamW`. -/
theorem _root_.Headline.adamw (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A) (init : Ω → Fin K → EuclideanSpace ℝ f.Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
          SeedInit C₀ init → SeedBatches K b T ρ B →
            (∀ w, TfAdamWSteps c f hR ce w₀ ε q (init w) (B w) T) ∧
            SeedBars ν (fun w => (tfAdamW c f hR ce w₀ ε q (init w) (B w)).cv T (tfAdamW_regular c f hR ce w₀ hε hq (init w) (B w))) P (fun w => (tfAdamW c f hR ce w₀ ε q (init w) (B w)).table T)
              {w | ∫ x, ((tfAdamW c f hR ce w₀ ε q (init w) (B w)).cv T (tfAdamW_regular c f hR ce w₀ hε hq (init w) (B w))).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀} τ z α η :=
  CVNet.transformer_random_seed_adamw c f hR ce K T hK hε A ρ C₀ hγ hκ hz hτ hτ2 hη

end CVNet
end

/-! ## Comparing two training runs from public records -/

section
namespace PubRecord
open PriceOfTable CVNet PolyPrice

/-- The theorem on public records, for an arbitrary correlation of the losses. The number of
folds `K ≥ 2`, the number of steps `T ≥ 1`, the level `α ∈ (0,1)`, the accuracy `ε > 0` and the
correlation `ϖ < 1` of the losses of the two runs are arbitrary; `c > 0` is any number with `c ≤
cKT K T` and `1 + c ≤ 2/(1-ϖ)`. There is a table of constants `κ` depending on these only such
that the following holds. (1) With `2Kh` additional numbers per run the factor is 1: for any two
runs in the class whose difference has true variance at least `σ²`, and all large enough sample
sizes, the interval read from the two public records has coverage within `η` of `1-α` and
expected width at most `1+η` times the true width. Moreover, for every `b ≥ 2` there are two
learners (identical training, different scores; full-batch gradient descent with step size 1) and
two populations, all four pairs satisfying `GDHyp κ`, such that: (2) with only the loss columns
and the exact standard error of each run the factor is `√(1+c)`: the four true variances are
equal and agree with the respective within-fold variances (all in `1 ± ε`), the correlation of
the losses is `ϖ ± ε` on both populations, `C/D` of the difference is about `c` on the hard and
about 0 on the easy side, and every measurable confidence set that reads the loss columns of
every step of both runs, both exact standard errors and an independent seed, and covers `R̄¹ -
R̄²` with probability at least `1-α-δ` on the hard population, has expected length at least
`√(1+c)-ε` times the textbook width `D.ref α = 2z_{α/2}√(D_diff/n)` of the difference on the easy
population; (3) each individual error bar is correct and that of the difference is not: for large
sample sizes the textbook interval of each run has coverage within `ε` of `1-α` on both
populations, and so does that of the difference on the easy population, while on the hard one its
coverage is only `P(|N| ≤ z_{α/2}/√(1+c))` up to `ε`; (4) on the same pair the public record
removes the price: coverage at least `1-α-ε` on both sides, variance estimates close to
`(1+c)·2(1-ϖ)` and `2(1-ϖ)`, and expected width at most `1+ε` times the textbook width on the
easy side; (5) the premise of (2) is not empty, and `√(1+c)` is attained on this pair by an
interval that reads only the loss columns.

In the library: `PubRecord.public_record_all` in `PubRecord.MainAll`. -/
theorem _root_.Headline.public_records (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc0 : 0 < c) (hcc : c ≤ cKT K T) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (J : Duel.{u} κ κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ J.b → ReadOK ρ J.b h w → σ ^ 2 ≤ J.diff.s2 J.P →
          |recCover J h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          recWidth J h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Pair κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S₁.lr t = 1) ∧ (D b hb).Own c ϖ ε ∧
          PubPays.{v} (D b hb) α δ (√(1 + c) - ε)) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b →
          |ownCover (D b hb).i₁H (zq (α / 2)) - (1 - α)| ≤ ε ∧ |ownCover (D b hb).i₂H (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |ownCover (D b hb).i₁E (zq (α / 2)) - (1 - α)| ≤ ε ∧ |ownCover (D b hb).i₂E (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |diffCover (D b hb).easy (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |diffCover (D b hb).hard (zq (α / 2)) - nrm (zq (α / 2) / √(1 + c))| ≤ ε) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ recCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ recCover (D b hb).easy h w all (zq (α / 2)) ∧
          recErr (D b hb).hard h w all ((1 + c) * (2 * (1 - ϖ))) ≤ ENNReal.ofReal ε ∧
          recErr (D b hb).easy h w all (2 * (1 - ϖ)) ≤ ENNReal.ofReal ε ∧
          recWidth (D b hb).easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (D b hb).ref α)) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : PubIn κ.K b κ.T κ.T × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ pubCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ pubCover (D b hb).easy (Measure.dirac ()) A B ∧
          pubWidth (D b hb).easy (Measure.dirac ()) A B ≤ ENNReal.ofReal ((√(1 + c) + ε) * (D b hb).ref α)) :=
  PubRecord.public_record_all K T hK hT hα hα1 hε hc0 hcc hcϖ hϖ1

end PubRecord
end

section
namespace PubRecord
open PriceOfTable CVNet PolyPrice

/-- The exact price curve. The number of folds `K ≥ 2`, the number of steps `T ≥ 1`, the level `α
∈ (0,1)` and the correlation `ϖ ∈ (-1,1)` are arbitrary. The runs have one initial value for all
folds and full batches, and the error bars of the two runs are individually correct, equally
large and have correlation `ϖ` (with tolerance `t`, see `OwnNear`). Two runs are compared from
existing records only. (1) A factor `ρ > √(min (1 + c_{K,T}) (2/(1-ϖ)))` suffices: there is a
tolerance `t > 0` such that for any two tables of constants and any `σ > 0` the factor `ρ` is
enough for all large sample sizes (networks and optimisers of the two runs may differ). (2) A
factor `ρ < √(min (1 + c_{K,T}) (2/(1-ϖ)))` does not suffice: for every tolerance `t > 0` there
are a table of constants and `σ > 0` such that the factor `ρ` is not enough at any fold size `b ≥
2`, even if the analyst is given the exact standard errors of both runs, the loss columns of
every step and an independent seed, and may report arbitrary measurable sets.

In the library: `PubRecord.curve_exact` in `PubRecord.Curve`. -/
theorem _root_.Headline.price_curve (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ϖ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hϖ0 : -1 < ϖ) (hϖ1 : ϖ < 1) (ρ : ℝ) :
    (√(min (1 + cKT K T) (2 / (1 - ϖ))) < ρ → ∃ t : ℝ, 0 < t ∧ ∀ κ₁ κ₂ : Const, κ₁.K = K → κ₁.T = T → κ₂.T = T → ∀ σ : ℝ, 0 < σ →
      ∃ N : ℕ, ∀ b, N ≤ b → CurveOK κ₁ κ₂ σ α ϖ t ρ b) ∧
    (ρ < √(min (1 + cKT K T) (2 / (1 - ϖ))) → ∀ t : ℝ, 0 < t → ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ b, 2 ≤ b →
      ¬ CurveOK κ κ σ α ϖ t ρ b) :=
  PubRecord.curve_exact K T hK hT h0 h1 hϖ0 hϖ1 ρ

end PubRecord
end

/-! ## The loss table of a second-moment learner carries only its fold means -/

section
namespace CVTable
open scoped RealInnerProductSpace
variable {K b m m' : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `A` is a learner that sees the data only through the second-moment matrices of the folds and
a seed (`Learner`); the rows are Gaussian with mean zero, and the loss is the squared loss. The
joint law of the `K × b` loss table and `R̄` is the image, under a map that does not depend on
the population (`rebuild`), of the joint law of the `K` fold means and `R̄` together with
independent standard Gaussian noise. So the table carries no information about `R̄` beyond its
`K` fold means.

In the library: `CVTable.cv_table_from_foldMeans` in `CVNet.FoldMeans.Statements`. -/
theorem _root_.Headline.table_from_fold_means (Γ : Matrix (Fin m) (Fin m) ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (P : Measure Ω) [IsProbabilityMeasure P] :
    ((gaussData K b 0 Γ).prod P).map
        (fun q => (sqTable (A.residual q), A.meanRisk Γ (moments ⊥ q.1, q.2)))
      = ((((gaussData K b 0 Γ).prod P).map (fun q => (foldMean (sqTable (A.residual q)),
            A.meanRisk Γ (moments ⊥ q.1, q.2)))).prod
          (Measure.pi fun _ : Fin K => stdGaussian (Rows b))).map
        (fun r => (rebuild r.1.1 r.2, r.1.2)) :=
  CVTable.cv_table_from_foldMeans Γ A P

end CVTable
end

section
namespace CVTable
open scoped RealInnerProductSpace
variable {K b m m' : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A lower bound on the length of confidence sets, for every sample size. `A` and `B` are two
learners that see the data only through second moments, on two Gaussian populations. If a
measurable set that reads the whole loss table and an independent seed contains `R̄` with
probability at least `c` under `A`, then its expected length under `B` is at least `κ c -
τ(everything)`, for every pair `(κ,τ)` that satisfies the comparison `hτ` between the laws of the
`K` fold means.

In the library: `CVTable.cv_length_lower_bound` in `CVNet.FoldMeans.Statements`. -/
theorem _root_.Headline.length_from_fold_means (Γ : Matrix (Fin m) (Fin m) ℝ) (Γ' : Matrix (Fin m') (Fin m') ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (B : Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Ξ : Type*} [MeasurableSpace Ξ] (S : Measure Ξ) [IsProbabilityMeasure S]
    (C : Set (((Fin K → Fin b → ℝ) × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ c : ℝ≥0∞) (τ : Measure ((Fin K → ℝ) × ℝ))
    (hτ : κ • ((gaussData K b 0 Γ).prod P).map
            (fun q => (foldMean (sqTable (A.residual q)), A.meanRisk Γ (moments ⊥ q.1, q.2)))
      ≤ τ + (((gaussData K b 0 Γ').prod P').map
            (fun q => foldMean (sqTable (B.residual q)))).prod volume)
    (hcov : c ≤ (((gaussData K b 0 Γ).prod P).prod S)
          {r | ((sqTable (A.residual r.1), r.2), A.meanRisk Γ (moments ⊥ r.1.1, r.1.2)) ∈ C}) :
    κ * c ≤ τ Set.univ + ∫⁻ r, volume {t | ((sqTable (B.residual r.1), r.2), t) ∈ C}
          ∂(((gaussData K b 0 Γ').prod P').prod S) :=
  CVTable.cv_length_lower_bound Γ Γ' A B P P' S C hC κ c τ hτ hcov

end CVTable
end

/-! ## Axioms -/

#print axioms Headline.slope_times_reciprocity
#print axioms Headline.slope_times_reciprocity_own_seeds
#print axioms Headline.shared_rows_curve
#print axioms Headline.omitted_covariance_le_envelope
#print axioms Headline.omitted_covariance_le_envelope_row_randomness
#print axioms Headline.envelope_attained
#print axioms Headline.omitted_covariance_large_folds
#print axioms Headline.any_resampling_scheme
#print axioms Headline.double_difference
#print axioms Headline.variance_of_shared_tests
#print axioms Headline.any_folds_read_their_variance
#print axioms Headline.two_way_tables_own_seeds
#print axioms Headline.two_way_tables_read_variance
#print axioms Headline.repeated_folds_read_their_variance
#print axioms Headline.weights_exist_unique
#print axioms Headline.quadratic_forms_unbiased
#print axioms Headline.least_noise
#print axioms Headline.repeated_folds_ledger
#print axioms Headline.two_rounds_read_their_variance
#print axioms Headline.two_rounds_double_difference
#print axioms Headline.two_way_table_double_difference
#print axioms Headline.corrected_t_any_plan
#print axioms Headline.nonneg_estimate_must_widen
#print axioms Headline.table_estimate_must_widen_unbounded
#print axioms Headline.widened_estimate_never_short
#print axioms Headline.same_table_any_covariance
#print axioms Headline.same_table_no_seed
#print axioms Headline.leave_one_out_same_table
#print axioms Headline.zero_one_same_table
#print axioms Headline.same_table_different_variance
#print axioms Headline.omitted_covariance_not_estimable
#print axioms Headline.price_constant
#print axioms Headline.five_fold_price
#print axioms Headline.widths
#print axioms Headline.main
#print axioms Headline.textbook_interval
#print axioms Headline.exact_price
#print axioms Headline.price_in_true_width
#print axioms Headline.four_rungs
#print axioms Headline.hidden_objective
#print axioms Headline.hidden_objective_returned
#print axioms Headline.two_steps
#print axioms Headline.two_steps_any_width
#print axioms Headline.open_rule
#print axioms Headline.open_rule_fixed_n
#print axioms Headline.trained_to_zero
#print axioms Headline.price_by_order
#print axioms Headline.main_index_order
#print axioms Headline.deployed
#print axioms Headline.no_unbiased_estimate
#print axioms Headline.no_signal
#print axioms Headline.no_signal_class_means
#print axioms Headline.no_signal_selection
#print axioms Headline.no_signal_selection_attained
#print axioms Headline.any_learner
#print axioms Headline.stable_training
#print axioms Headline.stable_training_one_round
#print axioms Headline.constant_step
#print axioms Headline.constant_step_coverage
#print axioms Headline.frozen_coverage
#print axioms Headline.any_stopping_rule
#print axioms Headline.any_stopping_time
#print axioms Headline.swap_never_short
#print axioms Headline.any_second_split_never_short_own_seeds
#print axioms Headline.any_second_split_never_short_same_draws
#print axioms Headline.planned_refit_never_short
#print axioms Headline.swap_never_short_difference
#print axioms Headline.coupled_fits_never_short
#print axioms Headline.coupled_fits_never_short_equal_weights
#print axioms Headline.same_law_of_seed
#print axioms Headline.reading_covers
#print axioms Headline.reading_covers_of_spread
#print axioms Headline.swap_interval_covers
#print axioms Headline.row_components
#print axioms Headline.swap_surplus
#print axioms Headline.envelope_reading_mean
#print axioms Headline.envelope_reading_short_example
#print axioms Headline.one_reading
#print axioms Headline.two_readings_log
#print axioms Headline.two_limits_solved
#print axioms Headline.half_width_ge
#print axioms Headline.half_width_ge_any_placement
#print axioms Headline.quartic_le_least
#print axioms Headline.half_width_ge_number
#print axioms Headline.half_width_ge_of_covariances
#print axioms Headline.half_width_ge_even_folds
#print axioms Headline.two_more_fits
#print axioms Headline.two_more_fits_clipped
#print axioms Headline.few_fits_adamw
#print axioms Headline.adaptive_beats_every_schedule
#print axioms Headline.one_more_fit
#print axioms Headline.one_more_fit_clipped
#print axioms Headline.last_fit
#print axioms Headline.one_fit_line
#print axioms Headline.forest_deletions
#print axioms Headline.forest_bias
#print axioms Headline.single_pass
#print axioms Headline.single_pass_unbounded
#print axioms Headline.two_folds
#print axioms Headline.main_two_folds
#print axioms Headline.transformer
#print axioms Headline.adamw
#print axioms Headline.public_records
#print axioms Headline.price_curve
#print axioms Headline.table_from_fold_means
#print axioms Headline.length_from_fold_means
