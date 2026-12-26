import BlindFit.AOf
import EchoFit.Limit
/-! # The limit of many data points: one look reads the ratio, and no number of preset fits does -/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace BlindFit

/-- `log³ (e K b) / b^(1/4) → 0`. -/
theorem BlkA.eventually_rate_le {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ b : ℕ in atTop, Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) ≤ θ := by
  filter_upwards [(EchoFit.BlkD.log_pow_div 12 hK).eventually (ge_mem_nhds (pow_pos hθ 4)), eventually_gt_atTop 0] with b h1 hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hL := EchoFit.BlkD.one_le_logE hK hb
  have e : (Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ)) ^ 4
      = Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 12 / b := by
    rw [div_pow, ← pow_mul, ← Real.rpow_natCast ((b : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hb0.le]
    norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) hθ.le (by norm_num : (4 : ℕ) ≠ 0)).mp (e.le.trans h1)

/-- **One look reads the ratio, and no number of preset fits does.** For every accuracy `ε`, all large sample sizes and every bound
`M₀` there is one class of learners with two properties. Two more fits, the second chosen after the first, are within `ε` of the
ratio with probability at least `1 - ε`, for every learner of the class. Every rule for `M ≤ M₀` preset fits, with every estimator,
misses the ratio by `1 / (5 (K + M))` with probability at least `39 / 100`, for some learner of the class. -/
theorem one_look_of (hH : HeadlineUpTo) {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ M₀ : ℕ,
    ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
      (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ((CVNet.sampleLaw K b (unifPt N)).prod (EchoFit.diceLaw b)).real
          {s | ε < |EchoFit.Chat (look K b G) (Nat.sqrt b) k q s.1 s.2 / (look K b G).Dhat s.1
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} ≤ ε) ∧
      ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
        ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
        ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
          {q | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan q)
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} := by
  obtain ⟨C, b₀, hC⟩ := hH K hK
  have hw : 0 < 1 + 1 / ε := by positivity
  have hc : 0 < |C| + 1 := by positivity
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (BlkA.eventually_rate_le (K := K) (by omega)
    (show 0 < ε / ((|C| + 1) * (1 + 1 / ε)) by positivity))
  refine ⟨max b₀ (max b₁ 1), fun b hb M₀ => ?_⟩
  obtain ⟨N, hN, 𝓛, -, -, h2, h3⟩ := hC b ((le_max_left _ _).trans hb) M₀
  refine ⟨N, hN, 𝓛, fun G hG k q hkq => (h2 G hG k q hkq ε hε).trans ?_, h3⟩
  have h4 := hb₁ b (((le_max_left _ _).trans (le_max_right _ _)).trans hb)
  have hL := EchoFit.BlkD.one_le_logE (K := K) (b := b) (by omega) (((le_max_right _ _).trans (le_max_right _ _)).trans hb)
  set y : ℝ := Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  calc C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / ε) = C * y * (1 + 1 / ε) := by
        rw [hy]; ring
    _ ≤ (|C| + 1) * (ε / ((|C| + 1) * (1 + 1 / ε))) * (1 + 1 / ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul ((le_abs_self C).trans (by linarith)) h4 hy0 hc.le) hw.le
    _ = ε := by field_simp

end BlindFit
