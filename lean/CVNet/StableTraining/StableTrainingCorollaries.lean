import CVNet.AnyLearner.SampledMain
import CVNet.StableTraining.StableTrainingInterval
/-! # Stable training: the interval itself, the normal limit, and sampled sources

Further conclusions of the theorem on arbitrary learners, for gradient training with bounded
amplification. In all of them the constant does not depend on the number of steps. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

/-- A probability and a nominal level both lie in `[0, 1]`. -/
theorem abs_prob_sub_le_one {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (s : Set X)
    {z α : ℝ} (hz : IsTwoSided z α) : |ν.real s - (1 - α)| ≤ 1 := by
  have h1 : 0 ≤ ν.real s ∧ ν.real s ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have h2 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [abs_le]; constructor <;> linarith

/-- The rate exceeds one when `n` is small compared with the amplification. -/
theorem one_le_rate {C₀ Λ lg s : ℝ} (hC₀ : 1 ≤ C₀) (hΛ : 1 ≤ Λ) (hlog : 1 ≤ lg) (hs : 0 < s)
    (h : ¬ C₀ * Λ ^ 6 * lg ≤ s) : 1 ≤ C₀ * Λ ^ 44 * lg ^ 12 / s := by
  rw [one_le_div hs]
  have h2 : Λ ^ 6 ≤ Λ ^ 44 := pow_le_pow_right₀ hΛ (by norm_num)
  have h3 : lg ≤ lg ^ 12 := le_self_pow₀ hlog (by norm_num)
  have : 0 ≤ lg := by linarith
  calc s ≤ C₀ * Λ ^ 6 * lg := (not_le.1 h).le
    _ ≤ C₀ * Λ ^ 44 * lg ^ 12 := by gcongr

/-- **The interval after stable training contains the target.** The interval `R̂ ± z √(V̂ / n)` contains `R̄`,
the average true risk of the `K` fitted models, with probability `1 - α + O(Λ⁴⁴ (log (e n (T + 1)))¹² / √n)`. -/
theorem stable_training_ci (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |(sampleLaw K b P).real {x | (S.toCV T).Rbar P x ∈ (S.toCV T).ci z x} - (1 - α)|
            ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C, hC, H⟩ := stable_training_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C, hC, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hs2 z α hz
  rw [← (S.toCV T).cover_eq_ci P (NormalApprox.npos hK hb) z]
  exact H Z Θ E P b S T Λ hb hS hs2 z α hz

/-- **Normal limit after stable training**, uniformly in the threshold and for any number of steps. -/
theorem stable_training_normal (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P → ∀ t : ℝ,
          |(sampleLaw K b P).real {x | √((K : ℝ) * b) * ((S.toCV T).Rhat x - (S.toCV T).Rbar P x) / √((S.toCV T).s2 P) ≤ t}
              - (gaussianReal 0 1).real (Set.Iic t)|
            ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  obtain ⟨C₂, hC₂, H₂⟩ := any_learner_normal.{u} K hK A c₀ ((2 * m + 2) * Cx + Cω) hc
  refine ⟨C₂ * C₁ ^ 4 + C₀, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hs2 t
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have hlg0 : 0 ≤ lg := by linarith
  have e0 : (C₂ * C₁ ^ 4 + C₀) * Λ ^ 44 * lg ^ 12 / √n
      = C₂ * (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 / √n + C₀ * Λ ^ 44 * lg ^ 12 / √n := by ring
  rw [e0]
  by_cases hsmall : C₀ * Λ ^ 6 * lg ≤ √n
  · obtain ⟨D⟩ := H Z Θ E P K b S T Cω c₀ Λ hK hb hS hs2 hsmall
    refine (H₂ Z P b (S.toCV T) _ hb D t).trans (le_add_of_nonneg_right (by positivity))
  · have h1 := one_le_rate hC₀ hΛ hlog hs hsmall
    have h2 : 0 ≤ C₂ * (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 / √n := by positivity
    refine le_trans ?_ (h1.trans (le_add_of_nonneg_left h2))
    have a1 : 0 ≤ (gaussianReal 0 1).real (Set.Iic t) ∧ (gaussianReal 0 1).real (Set.Iic t) ≤ 1 :=
      ⟨measureReal_nonneg, measureReal_le_one⟩
    have a2 := measureReal_nonneg (μ := sampleLaw K b P)
      (s := {x | √n * ((S.toCV T).Rhat x - (S.toCV T).Rbar P x) / √((S.toCV T).s2 P) ≤ t})
    have a3 : (sampleLaw K b P).real {x | √n * ((S.toCV T).Rhat x - (S.toCV T).Rbar P x) / √((S.toCV T).s2 P) ≤ t} ≤ 1 :=
      measureReal_le_one
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2]

/-- **Stable training, correction read from sampled sources.** Only `h` points per fold are deleted and refitted, in each of `R`
independent rounds, with or without random signs. The coverage error is
`O(Λ⁴⁴ (log (e n (T + 1)))¹² / √n + Λ⁸⁸ (log (e n (T + 1)))²⁴ / (R h))`, with a constant that does not depend on the number of steps. -/
theorem stable_training_sampled_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P →
        ∀ (signed : Bool) (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √((S.toCV T).sampledVhat signed h q.1 q.2)} - (1 - α)|
            ≤ C * (Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + Λ ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  obtain ⟨C₂, hC₂, H₂⟩ := any_learner_sampled_interval.{u} K hK A c₀ ((2 * m + 2) * Cx + Cω) hc
  refine ⟨C₂ * C₁ ^ 8 + C₀, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hs2 signed h R hh hhb hR z α hz
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have hlg0 : 0 ≤ lg := by linarith
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set a := Λ ^ 44 * lg ^ 12 / √n with ha
  set c := Λ ^ 88 * lg ^ 24 / ((R : ℝ) * h) with hcd
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  by_cases hsmall : C₀ * Λ ^ 6 * lg ≤ √n
  · obtain ⟨D⟩ := H Z Θ E P K b S T Cω c₀ Λ hK hb hS hs2 hsmall
    refine (H₂ Z P b (S.toCV T) _ hb D signed h R hh hhb hR z α hz).trans ?_
    have e1 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 / √n = C₁ ^ 4 * a := by rw [ha]; ring
    have e2 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 8 / ((R : ℝ) * h) = C₁ ^ 8 * c := by rw [hcd]; ring
    rw [e1, e2]
    have h1 : C₁ ^ 4 ≤ C₁ ^ 8 := pow_le_pow_right₀ hC₁ (by norm_num)
    calc C₂ * (C₁ ^ 4 * a + C₁ ^ 8 * c) ≤ C₂ * (C₁ ^ 8 * a + C₁ ^ 8 * c) := by gcongr
      _ = C₂ * C₁ ^ 8 * (a + c) := by ring
      _ ≤ (C₂ * C₁ ^ 8 + C₀) * (a + c) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
  · refine (abs_prob_sub_le_one _ _ hz).trans ((one_le_rate hC₀ hΛ hlog hs hsmall).trans ?_)
    have e1 : C₀ * Λ ^ 44 * lg ^ 12 / √n = C₀ * a := by rw [ha]; ring
    rw [e1]
    have h1 : 0 ≤ C₂ * C₁ ^ 8 := by positivity
    have h2 : 0 ≤ C₀ * c := by positivity
    calc C₀ * a ≤ C₀ * (a + c) := by linarith
      _ ≤ (C₂ * C₁ ^ 8 + C₀) * (a + c) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith

end CVNet
