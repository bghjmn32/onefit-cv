import OneFit.AFinal
import OneFit.FLine
/-! # The ratio and the dividing line, without hypotheses -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace OneFit
universe u

/-- **One more fit reads the ratio of the two parts of the variance.** The learner may be any rule whose deletion tables are bounded by
`ℓ` after up to `2h` points have been removed, with pairs of folds that contribute equally, and `√n ≤ h ≤ b / 4`. The group of about `h`
points is chosen after the held-out losses have been seen. First statement: the within-fold part is estimated from all `K` folds, and
`K + 1` models are trained in total. Second statement: it is estimated from the folds other than `q`, and `K` models are trained in total,
since the model of fold `q` of the `K`-fold run is not used (`uses_K_models`). -/
theorem one_fit_reads_ratio {K : ℕ} (hK : 2 ≤ K) {s A₀ c₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hc : 0 < c₀) (Cω : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (ℓ : ℝ), 2 ≤ b →
      EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EchoFit.EqualPairs A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (dice b)).real {y | t < |Cone A s A₀ h k q y.1 y.2 / A.Dhat y.1 - A.Cn P / A.Dn P|}
          ≤ C * rate K b h ℓ * (1 + 1 / t) ∧
        (EqualFolds A P →
          ((CVNet.sampleLaw K b P).prod (dice b)).real {y | t < |Cone A s A₀ h k q y.1 y.2 / withinOff A q y.1 - A.Cn P / A.Dn P|}
            ≤ C * rate K b h ℓ * (1 + 1 / t)) :=
  one_fit_ratio hK hc (pairMean hK hs0 hs1 hA Cω)

/-- **The rate for the ratio with a group of `⌈n^{4/5}⌉` points.** With `Λ = log (e n)` and tables bounded by `κ √Λ` the ratio is missed
by more than `t` with probability at most `C Λ^{3/2} n^{-1/5} (1 + 1/t)`, for all folds of at least `b₀` points. -/
theorem one_fit_reads_ratio_rate {K : ℕ} (hK : 2 ≤ K) {s A₀ c₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hc : 0 < c₀)
    (Cω κ : ℝ) : ∃ (C : ℝ) (b₀ : ℕ), 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVNet.CVArray Z K b), b₀ ≤ b →
      Nonempty (EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) →
      EchoFit.EqualPairs A P → ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | t < |Cone A s A₀ (size K b) k q y.1 y.2 / A.Dhat y.1 - A.Cn P / A.Dn P|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t) ∧
        (EqualFolds A P → ((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | t < |Cone A s A₀ (size K b) k q y.1 y.2 / withinOff A q y.1 - A.Cn P / A.Dn P|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)) :=
  ratio_rate_one hK hc (pairMean hK hs0 hs1 hA Cω) κ

/-- **The dividing line**, for every number of folds `K ≥ 2` and every slope parameter `s` between `0` and `1`. For one class of
learners: one fit whose training set is chosen after a look at the held-out losses gives the ratio of the two parts of the variance, even
if it takes the place of the last of the `K` fits; `K` fold models and any number `M ≤ M₀` of further models are not enough if all
training sets are fixed before a model has been seen. -/
theorem one_fit_beats_every_schedule {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : Line K s :=
  one_fit_beats_every_schedule_of hK (pairMean hK hs0 hs1 one_pos 1)

end OneFit
