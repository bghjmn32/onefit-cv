import CVNet.StableTraining.TwoPassExamples
/-! # Two linear passes per fold: choices of the number of rounds and sources

For stable training of any length. One round with about `n^{1/3}` signed sources per fold costs one forward and one reverse linear
pass per fold and has coverage error of order `n^{-1/3}`; a bounded number of sources per round and of order `√n` rounds give
`n^{-1/2}`, both up to powers of the logarithm of the size and the number of steps. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

/-- **One round is enough for stable training of any length.** With one round and `h ≈ n^{1/3}` signed sources per fold the variance
estimate costs one forward and one reverse linear pass through each of the `K` stored runs, and the coverage error is at most
`C Λ⁸⁸ lg²⁴ / n^{1/3}`. -/
theorem stable_training_one_round_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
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
            ≤ C * Λ ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((K : ℝ) * b) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, hC, H⟩ := stable_training_two_pass_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C * (2 + 2 * K), by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hst hs2 h h1 h2 hhb z α hz
  have hn4 := four_le_size hK hb
  have hlog := (one_le_log_size hK hb T).1
  have hh : 1 ≤ h := by
    have h3 : (1 : ℝ) ≤ h := (Real.one_le_rpow (by linarith) (by norm_num)).trans h1
    exact_mod_cast h3
  have hRn : 1 ≤ K * b := Nat.mul_pos (by omega) (by omega)
  have hΛ0 : 0 ≤ Λ ^ 88 := pow_nonneg (zero_le_one.trans hS.one_le) _
  refine (H Z Θ E P b S T Λ hb hS hst hs2 h 1 hh hhb le_rfl hRn z α hz).trans ?_
  have p1 := two_pass_rate_le_mul (u := √((K : ℝ) * b)) (v := ((1 : ℕ) : ℝ) * h) (w := √((h : ℝ) / b)) hS.one_le
    (zero_le_one.trans hlog) (Real.sqrt_nonneg _) (by positivity) (by positivity)
  have p2 := one_round_rate_le hK hb hlog h1 h2
  refine (mul_le_mul_of_nonneg_left (p1.trans (mul_le_mul_of_nonneg_left p2 hΛ0)) hC).trans (le_of_eq ?_)
  ring

/-- Arithmetic of `R h ≥ √n` sources per fold. -/
theorem full_rate_le {K b h R : ℕ} {lg : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hlg : 1 ≤ lg) (hh : 1 ≤ h)
    (h1 : √((K : ℝ) * b) ≤ (R : ℝ) * h) :
    lg ^ 12 / √((K : ℝ) * b) + lg ^ 24 / ((R : ℝ) * h) + lg ^ 6 * √((h : ℝ) / b)
      ≤ (2 + K) * (√(h : ℝ) * lg ^ 24 / √((K : ℝ) * b)) := by
  have hn4 := four_le_size hK hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : 0 < √((K : ℝ) * b) := Real.sqrt_pos.mpr (by linarith)
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hh1 : (1 : ℝ) ≤ √(h : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hh)
  have hl0 : 0 < lg := by linarith
  have t0 : lg ^ 24 / √((K : ℝ) * b) ≤ √(h : ℝ) * lg ^ 24 / √((K : ℝ) * b) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hh1) hs.le
  have t1 : lg ^ 12 / √((K : ℝ) * b) ≤ lg ^ 24 / √((K : ℝ) * b) :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hlg (by norm_num)) hs.le
  have t2 : lg ^ 24 / ((R : ℝ) * h) ≤ lg ^ 24 / √((K : ℝ) * b) := div_le_div_of_nonneg_left (by positivity) hs h1
  have t3 : √((h : ℝ) / b) ≤ K * (√(h : ℝ) / √((K : ℝ) * b)) := by
    have e1 : √((h : ℝ) / b) = √(K : ℝ) * (√(h : ℝ) / √((K : ℝ) * b)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg h), Real.sqrt_mul (Nat.cast_nonneg K)]
      field_simp
    have e2 : √(K : ℝ) ≤ K := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [e1]; exact mul_le_mul_of_nonneg_right e2 (by positivity)
  have t4 : lg ^ 6 * √((h : ℝ) / b) ≤ K * (√(h : ℝ) * lg ^ 24 / √((K : ℝ) * b)) := by
    calc lg ^ 6 * √((h : ℝ) / b) ≤ lg ^ 24 * (K * (√(h : ℝ) / √((K : ℝ) * b))) :=
          mul_le_mul (pow_le_pow_right₀ hlg (by norm_num)) t3 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  linarith

/-- **The full rate from `√n` signed sources per fold.** With `h` sources per fold and round and `R h ≥ √n`, the coverage error of the
interval from two linear passes per fold and round is at most `C √h Λ⁸⁸ lg²⁴ / √n`, for stable training of any length. -/
theorem stable_training_two_pass_full_rate (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m →
        (sampleLaw K b P).real {x | ¬ ∀ k, S.StableSteps T Λ x k} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → √((K : ℝ) * b) ≤ (R : ℝ) * h → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √(S.twoPassVhat T h q.1 q.2)} - (1 - α)|
            ≤ C * √(h : ℝ) * Λ ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / √((K : ℝ) * b) := by
  obtain ⟨C, hC, H⟩ := stable_training_two_pass_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C * (2 + K), by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hst hs2 h R hh hhb hR hRn hRh z α hz
  have hlog := (one_le_log_size hK hb T).1
  have hΛ0 : 0 ≤ Λ ^ 88 := pow_nonneg (zero_le_one.trans hS.one_le) _
  refine (H Z Θ E P b S T Λ hb hS hst hs2 h R hh hhb hR hRn z α hz).trans ?_
  have p1 := two_pass_rate_le_mul (u := √((K : ℝ) * b)) (v := (R : ℝ) * h) (w := √((h : ℝ) / b)) hS.one_le
    (zero_le_one.trans hlog) (Real.sqrt_nonneg _) (by positivity) (by positivity)
  have p2 := full_rate_le hK hb hlog hh hRh
  refine (mul_le_mul_of_nonneg_left (p1.trans (mul_le_mul_of_nonneg_left p2 hΛ0)) hC).trans (le_of_eq ?_)
  ring

end CVNet
