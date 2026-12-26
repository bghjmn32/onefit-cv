import Ladder.AnyValidMean
import Ladder.AnySharpFolds
/-! # Every learner, held-out losses only: the factor `K`

Without any knowledge of the learner, the held-out losses alone bound the variance by `K` times the within-fold part, on average as well,
and the factor `K` cannot be improved: a learner that sees the folds attains it, with losses in `[0,1]`.

* `KFold.s2_le_card_mul`: `s² ≤ K D`;
* `KFold.valid_mean_table`: `K · Dhat` is on average at least `s²`, for every sample size;
* `card_sharp`: `s² = K D > 0` is possible for every `K ≥ 2` and `b ≥ 1`. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder
namespace KFold
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : KFold Z Ω K b) {P : Measure Z} {ν : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

/-- **Every learner**: the variance of cross-validation is at most `K` times the within-fold part. -/
theorem s2_le_card_mul (hA : A.SqInt P ν) (hK : 2 ≤ K) (hb : 1 ≤ b) : A.s2 P ν ≤ K * A.D P ν := by
  rw [A.s2_eq_D_add_C hA (by omega) hb]
  have := (abs_le.1 (A.disagreement_envelope hA hK hb).2).2
  linarith

/-- **Every learner, finite samples, held-out losses only**: `K · Dhat` is on average not too small. -/
theorem valid_mean_table (hA : A.SqInt P ν) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    A.s2 P ν ≤ ∫ s, (K : ℝ) * A.Dhat s.1 s.2 ∂(dataLaw K b P).prod ν := by
  rw [integral_const_mul, (A.integral_Dhat hA hb).2]
  exact A.s2_le_card_mul hA hK (by omega)
end KFold

/-- **The factor `K` is attained**, for every `K ≥ 2` and `b ≥ 1`, with losses in `[0,1]`. -/
theorem card_sharp {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) : ∃ A : KFold Bool Unit K b, (∀ k x ω z, A.loss k x ω z ∈ Set.Icc (0 : ℝ) 1) ∧
    0 < A.D coin (Measure.dirac ()) ∧ A.s2 coin (Measure.dirac ()) = K * A.D coin (Measure.dirac ()) := by
  obtain ⟨A, h1, h2, h3, -⟩ := envelope_sharp_folds hK hb zero_le_one le_rfl
  refine ⟨A, h1, h2, ?_⟩
  rw [A.s2_eq_D_add_C (fun _ => Integrable.of_finite) (by omega) hb, h3]
  ring
end Ladder
