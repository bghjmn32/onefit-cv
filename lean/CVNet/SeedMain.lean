import CVNet.SeedMeasurable
/-! # The main theorem for a random seed, without a measurability assumption on the training run

`trace_reading_random_training`: initial values, history weights and sample weights are measurable functions of the seed; everything else about the training procedure is the same for all seeds. Joint measurability of losses
and derivative tables is then a theorem (`SeedTraining.meas`), so no measurability assumption on the outcome of training is left. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v

/-- The smoothness assumptions of the class make a seed-indexed family of training procedures jointly measurable. -/
theorem SeedTraining.seedMeas {Ω Z Θ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
    {S₀ : LSpec Z Θ E K b} {S : Ω → LSpec Z Θ E K b} (H : SeedTraining S₀ S) [Nonempty Ω] {P : Measure Z} {y : Z → ℝ} {T : ℕ} {A C₀ C : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (hyp : ∀ w, LHypR (S w) P y T A C₀ C c Cp) : SeedMeas (fun w => (S w).toCV T) (fun w => (S w).dfold T) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty Ω)
  refine H.meas (fun t z => ?_) (fun z => ?_) T
  · rw [← H.grad w]
    exact ((hyp w).grad_smooth t z).differentiable (by norm_num)
  · rw [← H.score w]
    exact ((hyp w).score_smooth z).differentiable (by norm_num)

/-- **The main theorem with a random seed.** The law `P` of an observation, the response `y`, the number of folds `κ.K` and the number of steps `κ.T` are fixed. `S w` is the training procedure with seed `w`: network, loss and
score are the same for all seeds (`S₀`), initial values, history weights and sample weights (which carry the batches) are measurable functions of the seed. The seed has law `ν` and is independent of the data, and each `S w`
satisfies the assumptions with the same constants `κ`.

(1) For every `ε > 0` there is `C`, depending only on `κ` and `ε`: averaged over seed and sample, `E |V̂ - s²| ≤ C n ^ (-1/2 + ε)`, and for `1 ≤ h ≤ b` the errors of both readings of a single training run are at most
`C n ^ ε (h / n + h ^ (-1/2) + n ^ (-1/2))`; all integrands are integrable. The truth `s²`, `C_n` is that of the procedure with the same seed.

(2) For `σ, τ, η > 0` and a normal quantile `z` of two-sided level `α` there is `N`, depending only on `κ` and `σ, z, α, τ, η`, such that for `b ≥ N` the conclusions `SeedBars` hold with the good seeds `{w | σ² ≤ s²(w)}`: this set is measurable; for deletion retraining and for both
readings of a single training run the coverage over seed and sample is within `η + P(s²(w) < σ²)` of `1 - α`, and the mean of `|width / ideal width - 1|` over the good seeds is at most `η`. -/
theorem trace_reading_random_training (κ : ConstP) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      {Z Θ E : Type u} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : ℕ), 2 ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (y : Z → ℝ) (S₀ : LSpec Z Θ E κ.K b) (S : Ω → LSpec Z Θ E κ.K b), SeedTraining S₀ S →
        (∀ w, LHypR (S w) P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) →
          SeedError ν P {()} (fun _ (q : Ω × (Pt κ.K b → Z)) => ((S q.1).toCV κ.T).Vhat q.2 - ((S q.1).toCV κ.T).s2 P) (C * ((κ.K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → SeedRead ν (fun w => (S w).toCV κ.T) P (fun w => (S w).dfold κ.T) h
            (C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      {Z Θ E : Type u} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : ℕ), N ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (y : Z → ℝ) (S₀ : LSpec Z Θ E κ.K b) (S : Ω → LSpec Z Θ E κ.K b), SeedTraining S₀ S →
        (∀ w, LHypR (S w) P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) →
          SeedBars ν (fun w => (S w).toCV κ.T) P (fun w => (S w).dfold κ.T) {w | σ ^ 2 ≤ ((S w).toCV κ.T).s2 P} τ z α η) := by
  obtain ⟨H1, H2⟩ := trace_reading_random_seed.{u, v} κ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := H1 ε hε
    refine ⟨C, hC0, fun {Ω} _ ν _ {Z Θ E} _ _ _ _ _ _ _ _ _ _ _ b hb P _ y S₀ S hS hyp => ?_⟩
    have : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
    exact hC ν b hb P y S hyp (hS.seedMeas hyp)
  · obtain ⟨N, hN⟩ := H2 σ hσ z α hz τ hτ η hη
    refine ⟨N, fun {Ω} _ ν _ {Z Θ E} _ _ _ _ _ _ _ _ _ _ _ b hb P _ y S₀ S hS hyp => ?_⟩
    have : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
    exact hN ν b hb P y S hyp (hS.seedMeas hyp)

end CVNet
