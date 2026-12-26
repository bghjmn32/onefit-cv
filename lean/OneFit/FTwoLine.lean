import OneFit.FFinal
import OneFit.FTwo
/-! # The dividing line for two fits

Two fits with a look between them give the ratio of the two parts of the variance of `K`-fold cross-validation, for every number `K` of
folds. If all training sets are fixed in advance, no number of fits is enough. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open BlindFit (Tab look unifPt seen)

namespace OneFit
open BlkF

/-- **Two fits with a look between them beat every schedule.** For every bound `M₀` there is one class of learners such that:
* (two fits) the ordinary model of fold `k` and one more model, whose training set is chosen after the held-out losses of the first have been
  seen, give the ratio of the two parts of the variance, for every learner of the class;
* (preset) for all `M ≤ M₀`, every rule that chooses `M` training sets from the data and the coins, and every estimator that sees these `M`
  models and the `K` models of the complete run, there is a learner in the class for which the ratio is missed by `1 / (5 (K + M))` with
  probability at least `39 / 100`. -/
theorem two_fits_beat_every_schedule {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : ∃ (C : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b →
    ∀ M₀ : ℕ, ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
      (∀ G ∈ 𝓛, 1 / 4 ≤ (look K b G).Dn (unifPt N)) ∧
      (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b (unifPt N)).prod (dice b)).real
            {y | t < |Cone (look K b G) s 1 (size K b) k q y.1 y.2 / foldVar (look K b G) k y.1
              - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)) ∧
      ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
        ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
        ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
          {y | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan y)
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} := by
  obtain ⟨C₁, b₁, h₁⟩ := one_fit_beats_every_schedule hK hs0 hs1
  obtain ⟨C₂, b₂, -, h₂⟩ := two_fits_read_ratio_rate.{0} hK (c₀ := 1 / 4) hs0 hs1 one_pos (by norm_num) 1 C₁
  refine ⟨C₂, max b₁ b₂, fun b hb M₀ => ?_⟩
  obtain ⟨N, hN, 𝓛, g0, g1, -, -, -, g3⟩ := h₁ b ((le_max_left _ _).trans hb) M₀
  exact ⟨N, hN, 𝓛, g0, fun G hG => h₂ (Fin N) (unifPt N) b (look K b G) ((le_max_right _ _).trans hb) (g1 G hG).1 (g1 G hG).2
    (equalFolds_look G), g3⟩

/-- All statements for one class of learners and with one constant: bounded tables, two fits, `K` fits, `K + 1` fits, and the bound for training
sets fixed in advance. -/
theorem line_with_two_fits {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : ∃ (C : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b →
    ∀ M₀ : ℕ, ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
      (∀ G ∈ 𝓛, 1 / 4 ≤ (look K b G).Dn (unifPt N)) ∧
      (∀ G ∈ 𝓛, Nonempty (EchoFit.DeletionTablesUpTo (look K b G) (unifPt N) 1 (1 / 4) 1
        (C * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) ∧ EchoFit.EqualPairs (look K b G) (unifPt N)) ∧
      (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ (V : (CVNet.Pt K b → Fin N) → ℝ), (V = foldVar (look K b G) k ∨ V = withinOff (look K b G) q
          ∨ V = (look K b G).Dhat) → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b (unifPt N)).prod (dice b)).real
            {y | t < |Cone (look K b G) s 1 (size K b) k q y.1 y.2 / V y.1
              - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)) ∧
      ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
        ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
        ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
          {y | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan y)
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} := by
  obtain ⟨C₁, b₁, h₁⟩ := one_fit_beats_every_schedule hK hs0 hs1
  obtain ⟨C₂, b₂, -, h₂⟩ := two_fits_read_ratio_rate.{0} hK (c₀ := 1 / 4) hs0 hs1 one_pos (by norm_num) 1 C₁
  refine ⟨max C₁ C₂, max (max b₁ b₂) 1, fun b hb M₀ => ?_⟩
  have hb1 : b₁ ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb2 : b₂ ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  obtain ⟨N, hN, 𝓛, g0, g1, g2, g2', -, g3⟩ := h₁ b hb1 M₀
  have hL := EchoFit.BlkD.one_le_logE (K := K) (b := b) (by omega) ((le_max_right _ _).trans hb)
  have up : ∀ {c : ℝ}, c ≤ max C₁ C₂ → ∀ {t : ℝ}, 0 < t →
      c * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)
        ≤ max C₁ C₂ * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t) :=
    fun {c} hc {t} ht => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by positivity) _)) (by positivity)
  refine ⟨N, hN, 𝓛, g0, fun G hG => ⟨?_, (g1 G hG).2⟩, fun G hG k q hkq V hV t ht => ?_, g3⟩
  · obtain ⟨T⟩ := (g1 G hG).1
    exact ⟨widen T (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  · rcases hV with h | h | h <;> subst h
    · exact (h₂ (Fin N) (unifPt N) b (look K b G) hb2 (g1 G hG).1 (g1 G hG).2 (equalFolds_look G) k q hkq t ht).trans
        (up (le_max_right _ _) ht)
    · exact (g2 G hG k q hkq t ht).trans (up (le_max_left _ _) ht)
    · exact (g2' G hG k q hkq t ht).trans (up (le_max_left _ _) ht)

end OneFit
