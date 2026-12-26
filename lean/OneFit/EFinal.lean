import OneFit.AFinal
import OneFit.ELastLimit
/-! # One more fit is enough, and `K` training runs in total are enough

The theorems of the preceding files with the mean error of one reading (`pairMean`) put in. The hypotheses are those written in
the statements and nothing else. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open EchoFit (DeletionTablesUpTo EqualPairs Reads Within ranged pairTarget foldPairs)

namespace OneFit

universe u

/-- **One more fit is enough.** The learner may be any rule whose deletion tables stay bounded after up to `2h` points have been
removed, with pairs of folds that contribute equally. After the `K`-fold run one more model is trained, the model of fold `q`
without a random group of about `h` points of fold `k`, where `√n ≤ h ≤ b / 4`. The number `Ĉ₁` read from it is within
`C (n h^{-3/2} + ℓ³ h / n)` of the missing term in mean, and the intervals built from it have the nominal coverage. -/
theorem one_more_fit {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → Reads A P (dice b) (fun y => Cone A s A₀ h k q y.1 y.2) κ₀ C (rate K b h ℓ)
        (ℓ ^ 4 / √((K : ℝ) * b)) :=
  one_more_fit_of hK (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **Pairs chosen in advance.** Nothing is assumed about the pairs except that the average of their contributions is the missing
term. The constant does not depend on the number of pairs. -/
theorem chosen_pairs {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Fin K × Fin K), (∀ r, (p r).1 ≠ (p r).2) →
        A.Cn P = (∑ r, pairTarget A P (p r).1 (p r).2) / Fintype.card ι →
        Reads A P (diceRounds ι b) (fun y => ConeAvg A s A₀ h p y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) :=
  average_of_pairs hK (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **Any number of rounds**, for learners whose pairs of folds contribute equally: each round trains one more model for a pair of
folds chosen in advance, repetitions allowed. The average of the readings has the same guarantee with the same constant. -/
theorem more_rounds {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ (R : ℕ) (p : Fin R → Fin K × Fin K), 0 < R → (∀ r, (p r).1 ≠ (p r).2) →
        Reads A P (diceRounds (Fin R) b) (fun y => ConeAvg A s A₀ h p y.1 y.2) κ₀ C (rate K b h ℓ)
          (ℓ ^ 4 / √((K : ℝ) * b)) :=
  more_rounds_of hK (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **`K (K - 1) / 2` more fits are enough for every learner.** Nothing is assumed about symmetry: the learner may treat the folds
differently and may depend on the order of its training points. Each of the `K (K - 1) / 2` pairs of folds is read once with one
more fit, and the variance estimate uses the average of the readings. -/
theorem all_pairs {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
        Reads A P (diceRounds (foldPairs K) b) (fun y => ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2) κ₀ C
          (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) :=
  all_pairs_of hK (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **`K` training runs in total are enough.** The models of the folds other than `q` are trained as usual. The last training run
gives the model of fold `q` without a random group of about `h` points of fold `k`; the points of fold `q` are not scored for the
estimate. The interval for the average risk of the `K - 1` ordinary models, with the variance estimate `D̂ + (K-2)/(K-1) Ĉ₁`, has
the nominal coverage. The lower bound for the true variance concerns the folds other than `q`. -/
theorem last_fit {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (c₁ ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h k q y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) :=
  last_fit_of hK hA.le (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **One more fit with a group of about `n^{4/5}` points.** For folds with at least `32768 K⁴` points the mean error of `Ĉ₁` is at
most `C ℓ³ n^{-1/5}`, and the coverage error is at most `C (ℓ^{3/2} n^{-1/10} + ℓ⁴ n^{-1/2})`. -/
theorem one_more_fit_rate {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ)
    (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 32768 * K ^ 4 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) → EqualPairs A P → ∀ k q : Fin K, k ≠ q →
        Reads A P (dice b) (fun y => Cone A s A₀ h k q y.1 y.2) κ₀ C (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ))
          (ℓ ^ 4 / √((K : ℝ) * b)) ∧
        ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | |√((K : ℝ) * b) * (A.Rhat y.1 - A.Rbar P y.1)| ≤ z * √(A.Dhat y.1 + Cone A s A₀ h k q y.1 y.2)} - (1 - α)|
          ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ)) :=
  one_more_fit_rate_of hK (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **All pairs, with groups of about `n^{4/5}` points**, for every learner. -/
theorem all_pairs_rate {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ)
    (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 32768 * K ^ 4 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) →
        Reads A P (diceRounds (foldPairs K) b) (fun y => ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2) κ₀ C
          (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ)) (ℓ ^ 4 / √((K : ℝ) * b)) :=
  all_pairs_rate_of hK (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **`K` training runs in total, with a group of about `n^{4/5}` points.** -/
theorem last_fit_rate {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (c₁ ℓ : ℝ), 32768 * K ^ 4 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) → ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) → EqualPairs A P → ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h k q y.1 y.2) κ₀ C (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ))
          (ℓ ^ 4 / √((K : ℝ) * b)) ∧
        ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | |√(((K : ℝ) - 1) * b) * (RhatOff A q y.1 - RbarOff A P q y.1)|
              ≤ z * √(DhatOff A q y.1 + ConeOff A s A₀ h k q y.1 y.2)} - (1 - α)|
          ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ)) :=
  last_fit_rate_of hK hA.le (pairMean hK hs0 hs1 hA Cω) c₀ κ₀ hc hκ

/-- **One more fit, uniformly over learners and data laws.** For every tolerance `ε` there is a number `δ > 0` such that
`n h^{-3/2} + ℓ³ h / n ≤ δ` and `ℓ⁴ n^{-1/2} ≤ δ` are enough for coverage within `ε` of nominal and for the ratios of the variances
and of the widths to be within `ε` of one in mean. -/
theorem one_more_fit_uniform {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EqualPairs A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      rate K b h ℓ ≤ δ → ℓ ^ 4 / √((K : ℝ) * b) ≤ δ → ∀ k q : Fin K, k ≠ q →
        Within A P (dice b) (fun y => A.Dhat y.1 + Cone A s A₀ h k q y.1 y.2) ε ∧
        Within A P (dice b) (fun y => ranged κ₀ (A.Dhat y.1) (Cone A s A₀ h k q y.1 y.2)) ε :=
  one_more_fit_uniform_of hK (pairMean hK hs0 hs1 hA Cω) κ₀ hκ₀ hc₀ hε

/-- **The same for every learner**, without any condition on the pairs of folds, when each pair is read once. -/
theorem all_pairs_uniform {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ₀ : ℝ) (hκ₀ :
    (K : ℝ) ≤ κ₀)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      rate K b h ℓ ≤ δ → ℓ ^ 4 / √((K : ℝ) * b) ≤ δ →
        Within A P (diceRounds (foldPairs K) b)
          (fun y => A.Dhat y.1 + ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2) ε ∧
        Within A P (diceRounds (foldPairs K) b)
          (fun y => ranged κ₀ (A.Dhat y.1) (ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2)) ε :=
  all_pairs_uniform_of hK (pairMean hK hs0 hs1 hA Cω) κ₀ hκ₀ hc₀ hε

/-- **One more fit in the limit, for a sequence of problems.** If `n h^{-3/2} + ℓ³ h / n` and `ℓ⁴ n^{-1/2}` tend to zero, the
coverage tends to `1 - α`, and the ratio of the estimated to the true variance and the ratio of the width to that of the interval
with the true variance tend to one in mean, hence in probability. The variance estimate is `D̂ + Ĉ₁`, restricted to the range from
`0` to `κ₀ D̂` with a constant `κ₀ ≥ K`. -/
theorem one_more_fit_limit {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ₀ : ℝ) (hκ₀ :
    (K : ℝ) ≤ κ₀)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (b h : ℕ → ℕ) (ℓ : ℕ → ℝ) (hb : ∀ m, 2 ≤ b m) (h1 : ∀ m, √((K : ℝ) * b m) ≤ h m)
    (h2 : ∀ m, 4 * h m ≤ b m) (hρ : Tendsto (fun m => rate K (b m) (h m) (ℓ m)) atTop (𝓝 0))
    (hη : Tendsto (fun m => ℓ m ^ 4 / √((K : ℝ) * b m)) atTop (𝓝 0))
    (Z : ℕ → Type u) [∀ m, MeasurableSpace (Z m)] (P : ∀ m, Measure (Z m)) [∀ m, IsProbabilityMeasure (P m)]
    (A : ∀ m, CVNet.CVArray (Z m) K (b m)) (T : ∀ m, DeletionTablesUpTo (A m) (P m) A₀ c₀ Cω (ℓ m) (2 * h m))
    (hE : ∀ m, EqualPairs (A m) (P m)) {k q : Fin K} (hkq : k ≠ q) :
    (∀ z α : ℝ, CVNet.IsTwoSided z α → Tendsto (fun m => ((CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))).real
        {y | |√((K : ℝ) * b m) * ((A m).Rhat y.1 - (A m).Rbar (P m) y.1)|
          ≤ z * √(ranged κ₀ ((A m).Dhat y.1) (Cone (A m) s A₀ (h m) k q y.1 y.2))}) atTop (𝓝 (1 - α))) ∧
    Tendsto (fun m => ∫ y, |ranged κ₀ ((A m).Dhat y.1) (Cone (A m) s A₀ (h m) k q y.1 y.2) / (A m).s2 (P m) - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ y, |√(ranged κ₀ ((A m).Dhat y.1) (Cone (A m) s A₀ (h m) k q y.1 y.2)) / √((A m).s2 (P m)) - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) :=
  one_more_fit_limit_of hK (pairMean hK hs0 hs1 hA Cω) κ₀ hκ₀ hc₀ b h ℓ hb h1 h2 hρ hη Z P A T hE hkq

/-- **Many data points.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from which on the conclusions
hold for every group size between `n^{4/5}` and `2 n^{4/5}`, uniformly over learners and data laws. -/
theorem one_more_fit_limit_uniform {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b) (h : ℕ), ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h → (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) →
      DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * h) → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → Within A P (dice b) (fun y => A.Dhat y.1 + Cone A s A₀ h k q y.1 y.2) ε ∧
        Within A P (dice b) (fun y => ranged κ₀ (A.Dhat y.1) (Cone A s A₀ h k q y.1 y.2)) ε :=
  one_more_fit_limit_uniform_of hK (pairMean hK hs0 hs1 hA Cω) κ κ₀ hκ₀ hc₀ hε

/-- **The group size `h = ⌈n^{4/5}⌉`.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from which on the
conclusions hold, uniformly over learners and data laws. -/
theorem one_more_fit_ceil {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b),
      DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊) →
      EqualPairs A P → ∀ k q : Fin K, k ≠ q →
        Within A P (dice b) (fun y => A.Dhat y.1 + Cone A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2) ε ∧
        Within A P (dice b) (fun y => ranged κ₀ (A.Dhat y.1) (Cone A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2)) ε :=
  one_more_fit_ceil_of hK (pairMean hK hs0 hs1 hA Cω) κ κ₀ hκ₀ hc₀ hε

/-- **`K` training runs in total, uniformly over learners and data laws.** For every tolerance `ε` there is a number `δ > 0` such
that `n h^{-3/2} + ℓ³ h / n ≤ δ` and `ℓ⁴ n^{-1/2} ≤ δ` are enough for coverage within `ε` of nominal and for the ratios of the
variances and of the widths to be within `ε` of one in mean. -/
theorem last_fit_uniform {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (c₁ ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) → EqualPairs A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      rate K b h ℓ ≤ δ → ℓ ^ 4 / √((K : ℝ) * b) ≤ δ → ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        WithinOff A P q (dice b) (fun y => DhatOff A q y.1 + ConeOff A s A₀ h k q y.1 y.2) ε ∧
        WithinOff A P q (dice b) (fun y => ranged κ₀ (DhatOff A q y.1) (ConeOff A s A₀ h k q y.1 y.2)) ε :=
  last_fit_uniform_of hK hA.le (pairMean hK hs0 hs1 hA Cω) κ₀ hκ₀ hc₀ hε

/-- **`K` training runs in total, in the limit, for a sequence of problems.** If `n h^{-3/2} + ℓ³ h / n` and `ℓ⁴ n^{-1/2}` tend to
zero, the coverage tends to `1 - α`, and the ratio of the estimated to the true variance and the ratio of the width to that of the
interval with the true variance tend to one in mean, hence in probability. -/
theorem last_fit_limit {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) (b h : ℕ → ℕ) (ℓ c₁ : ℕ → ℝ) (hb : ∀ m, 2 ≤ b m)
    (h1 : ∀ m, √((K : ℝ) * b m) ≤ h m) (h2 : ∀ m, 4 * h m ≤ b m)
    (hρ : Tendsto (fun m => rate K (b m) (h m) (ℓ m)) atTop (𝓝 0))
    (hη : Tendsto (fun m => ℓ m ^ 4 / √((K : ℝ) * b m)) atTop (𝓝 0))
    (Z : ℕ → Type u) [∀ m, MeasurableSpace (Z m)] (P : ∀ m, Measure (Z m)) [∀ m, IsProbabilityMeasure (P m)]
    (A : ∀ m, CVNet.CVArray (Z m) K (b m)) (T : ∀ m, DeletionTablesUpTo (A m) (P m) A₀ (c₁ m) Cω (ℓ m) (2 * h m))
    (hE : ∀ m, EqualPairs (A m) (P m)) {k q : Fin K} (hkq : k ≠ q) (hv : ∀ m, c₀ ≤ s2Off (A m) (P m) q) :
    (∀ z α : ℝ, CVNet.IsTwoSided z α → Tendsto (fun m => ((CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))).real
        {y | |√(((K : ℝ) - 1) * b m) * (RhatOff (A m) q y.1 - RbarOff (A m) (P m) q y.1)|
          ≤ z * √(ranged κ₀ (DhatOff (A m) q y.1) (ConeOff (A m) s A₀ (h m) k q y.1 y.2))}) atTop (𝓝 (1 - α))) ∧
    Tendsto (fun m => ∫ y, |ranged κ₀ (DhatOff (A m) q y.1) (ConeOff (A m) s A₀ (h m) k q y.1 y.2) / s2Off (A m) (P m) q - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ y, |√(ranged κ₀ (DhatOff (A m) q y.1) (ConeOff (A m) s A₀ (h m) k q y.1 y.2))
          / √(s2Off (A m) (P m) q) - 1| ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) :=
  last_fit_limit_of hK hA.le (pairMean hK hs0 hs1 hA Cω) κ₀ hκ₀ hc₀ b h ℓ c₁ hb h1 h2 hρ hη Z P A T hE hkq hv

/-- **`K` training runs in total, many data points.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from
which on the conclusions hold for every group size between `n^{4/5}` and `2 n^{4/5}`, uniformly over learners and data laws. -/
theorem last_fit_limit_uniform {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b) (h : ℕ) (c₁ : ℝ), ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) →
      DeletionTablesUpTo A P A₀ c₁ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * h) → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        WithinOff A P q (dice b) (fun y => DhatOff A q y.1 + ConeOff A s A₀ h k q y.1 y.2) ε ∧
        WithinOff A P q (dice b) (fun y => ranged κ₀ (DhatOff A q y.1) (ConeOff A s A₀ h k q y.1 y.2)) ε :=
  last_fit_limit_uniform_of hK hA.le (pairMean hK hs0 hs1 hA Cω) κ κ₀ hκ₀ hc₀ hε

/-- **`K` training runs in total, with the group size `h = ⌈n^{4/5}⌉`.** -/
theorem last_fit_ceil {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b) (c₁ : ℝ),
      DeletionTablesUpTo A P A₀ c₁ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊) →
      EqualPairs A P → ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        WithinOff A P q (dice b)
          (fun y => DhatOff A q y.1 + ConeOff A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2) ε ∧
        WithinOff A P q (dice b)
          (fun y => ranged κ₀ (DhatOff A q y.1) (ConeOff A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2)) ε :=
  last_fit_ceil_of hK hA.le (pairMean hK hs0 hs1 hA Cω) κ κ₀ hκ₀ hc₀ hε

end OneFit
