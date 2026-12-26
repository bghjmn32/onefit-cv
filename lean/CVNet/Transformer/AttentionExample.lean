import CVNet.Transformer.AttentionRegression
/-! # An example with explicit numbers -/

open MeasureTheory ProbabilityTheory Finset Function

namespace CVNet

/-- The regression function: inner product of the first two tokens divided by `√d`, passed
through tanh. -/
noncomputable def exF (d : ℕ) (x : Tok 8 d) : ℝ := Real.tanh (inner ℝ (x 0) (x 1) / √d)

theorem measurable_exF (d : ℕ) : Measurable (exF d) := by
  have h : Continuous fun x : Tok 8 d => (inner ℝ (x 0) (x 1) : ℝ) / √d :=
    ((continuous_apply 0).inner (continuous_apply 1)).div_const _
  exact (tg_temperate_tanh.1.continuous.comp h).measurable

theorem exF_le (d : ℕ) (x : Tok 8 d) : |exF d x| ≤ 1 := (Real.abs_tanh_lt_one _).le

theorem attention_example {z α : ℝ} (hz : IsTwoSided z α) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ b d : ℕ, n₀ ≤ b → d ≤ 5 * b →
    ∀ init : Fin 5 → AttPar d 16 64, (∀ k, ‖init k‖ ≤ 10) →
      BarsOK ((attRegGD b init fun _ => 1 / 10).toCV 30)
        (regLawX (Measure.pi fun _ : Fin 8 => stdGaussian (EuclideanSpace ℝ (Fin d))) (exF d) 1)
        ((attRegGD b init fun _ => 1 / 10).dfold 30) (1 / 3) z α η := by
  obtain ⟨n₀, hn⟩ := attention_regression 5 30 8 16 64 (by norm_num) (1 / 10) 10 1 1 one_pos hz (τ := 1 / 3) (by norm_num) hη
  refine ⟨n₀, fun b d hb hd init hi => hn b d hb ?_ (exF d) (measurable_exF d) (exF_le d) init _ hi fun t _ => ?_⟩
  · have h : (d : ℝ) ≤ 5 * b := by exact_mod_cast hd
    push_cast
    linarith
  · rw [abs_of_pos (by norm_num)]

end CVNet
