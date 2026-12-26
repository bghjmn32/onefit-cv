import Ladder.AnyWorst
import Ladder.AnyGroups
/-! # The ladder for every learner, in one statement

`s² = n E(Rhat - Rbar)²` is what an error bar has to know. For an arbitrary learner (asymmetric, aware of the folds, a different rule in
every fold, any external randomness; only square-integrable losses are assumed) the records one may keep say the following about it.

1. Held-out losses only: `s² ≤ K D`, estimated without bias by `K · Dhat`. The factor `K` is attained (`card_sharp`).
2. Also the `K` final models and `m` fresh points: `s² ≤ D + (K-1) min(D, meanGap / 2)`, never more than the first line,
   and `Dhat + (K-1)/2 · (disagreement on the fresh points)` is on average at least `s²`. The bound is attained (`envelope_sharp`).
3. Also grouped retraining: `s² = D + n⁻¹ ∑ E (T - T⁻)(T' - T'⁻)`, with equality. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder
namespace Retrain
variable {Z Ω G : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : Retrain Z Ω G K b) {P : Measure Z} {ν : Measure Ω}
  [DecidableEq G] [Fintype G] [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

/-- **Every learner, one statement.** Held-out losses only; with the final models and `m ≥ 1` fresh points; with grouped retraining. -/
theorem every_learner (hA : A.toKFold.SqInt P ν) (hD : ∀ l h, (A.without l h).SqInt P ν) (hK : 2 ≤ K) (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    (A.toKFold.s2 P ν ≤ K * A.toKFold.D P ν ∧
      ∫ s, (K : ℝ) * A.toKFold.Dhat s.1 s.2 ∂(dataLaw K b P).prod ν = K * A.toKFold.D P ν) ∧
    (A.toKFold.s2 P ν ≤ A.toKFold.D P ν + ((K : ℝ) - 1) * min (A.toKFold.D P ν) (A.toKFold.meanGap P ν / 2) ∧
      A.toKFold.D P ν + ((K : ℝ) - 1) * min (A.toKFold.D P ν) (A.toKFold.meanGap P ν / 2) ≤ K * A.toKFold.D P ν ∧
      A.toKFold.s2 P ν ≤ ∫ q, (A.toKFold.Dhat q.1.1 q.1.2
          + ((K : ℝ) - 1) / 2 * freshMean (fun k l x ω z => (A.loss k x ω z - A.loss l x ω z) ^ 2) q.1.1 q.1.2 q.2)
        ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => P)) ∧
    A.toKFold.s2 P ν = A.toKFold.D P ν + (∑ k, ∑ l, if k = l then 0 else ∑ g, ∑ h,
        ∫ s, (A.total P k g s - A.totalWithout P k g l h s) * (A.total P l h s - A.totalWithout P l h k g s)
          ∂(dataLaw K b P).prod ν) / ((K : ℝ) * b) := by
  have h1 : A.toKFold.s2 P ν = A.toKFold.D P ν + A.toKFold.C P ν := A.toKFold.s2_eq_D_add_C hA (by omega) (by omega)
  have h2 := A.toKFold.disagreement_envelope hA hK (by omega)
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                                         linarith
  have h3 := (abs_le.1 h2.1).2
  have h4 := (abs_le.1 h2.2).2
  refine ⟨⟨A.toKFold.s2_le_card_mul hA hK (by omega), ?_⟩, ⟨?_, ?_, A.toKFold.envelope_valid_mean hA hK hb hm⟩, ?_⟩
  · rw [integral_const_mul, (A.toKFold.integral_Dhat hA hb).2]
  · rw [h1, mul_min_of_nonneg _ _ hK1]
    have : A.toKFold.C P ν ≤ min (((K : ℝ) - 1) * A.toKFold.D P ν) (((K : ℝ) - 1) * (A.toKFold.meanGap P ν / 2)) :=
      le_min h4 (by linarith)
    linarith
  · have := mul_le_mul_of_nonneg_left (min_le_left (A.toKFold.D P ν) (A.toKFold.meanGap P ν / 2)) hK1
    linarith
  · rw [h1, A.group_reciprocity hA hD]
end Retrain
end Ladder
