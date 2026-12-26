import CVNet.AnyLearner.ApproximateReading
import CVNet.StableTraining.StableTrainingCorollaries
import CVNet.StableTraining.TangentTable
/-! # Stable training is enough without retraining

The variance estimate is read off the `K` stored training runs: every deleted point costs one linearised
pass through a stored run, and no model is trained again. The coverage error keeps the order
`1 / √n`, up to powers of the amplification and of `log n`, for any number of training steps. With `h`
sampled sources per fold in each of `R` rounds, the price of sampling is `1 / (R h)`. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

/-- Under the sampling law every round draws `h` sources in every fold, almost surely. -/
theorem Round.ae_card_src {K b h : ℕ} (hb : h ≤ b) (R : ℕ) :
    ∀ᵐ ω ∂Round.lawR K b h R, ∀ ρ l, ((ω ρ).src l).card = h := by
  have := Round.isProbabilityMeasure_law (K := K) hb
  have h1 : ∀ᵐ ω ∂Round.law K b h, ∀ l, (ω.src l).card = h := by
    rw [ae_iff]
    unfold Round.law
    rw [smul_apply, sum_apply, Finset.sum_eq_zero, smul_zero]
    intro ω hω
    have h2 : ω.1 ∈ srcs K b h := (Finset.mem_product.1 hω).1
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_not]
    exact dsg_mem_srcs.1 h2
  unfold Round.lawR
  exact ae_all_iff.2 fun ρ => (measurePreserving_eval (fun _ : Fin R => Round.law K b h) ρ).quasiMeasurePreserving.ae h1

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

open StableTraining

/-- Constant in the distance between the variance estimates with and without retraining. -/
noncomputable def tangentConst (A ϱ Cx : ℝ) (m : ℕ) : ℝ := 224000 * hbd A |ϱ| ^ 20 * levelConst Cx m ^ 4

theorem tangentConst_nonneg {A ϱ Cx : ℝ} (hCx : 0 ≤ Cx) (m : ℕ) : 0 ≤ tangentConst A ϱ Cx m := by
  have h1 := one_le_levelConst hCx m
  have h2 := one_le_hbd A |ϱ|
  unfold tangentConst; positivity

/-- **The variance estimate without retraining is close to the one with retraining**: outside an event of probability
`O(1 / n⁸)` they differ by at most `C Λ⁸ (log (e n (T + 1)))⁴ / √n`, with all sources and with sampled sources. -/
theorem prob_not_close_le {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T m : ℕ}
    {A ϱ Cx Cω Λ : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : S.StableTraining P T A ϱ Cx Cω Λ m)
    (hsm : 40800 * hbd A |ϱ| ^ 16 * levelConst Cx m * Λ ^ 6 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ≤ √((K : ℝ) * b)) :
    ∃ bad : Set (Pt K b → Z), (sampleLaw K b P).real bad ≤ ((2 * m + 3) * Cx + Cω) / ((K : ℝ) * b) ^ 8 ∧
      ∀ x ∉ bad,
        |S.tangentVhat T x - (S.toCV T).Vhat x|
            ≤ tangentConst A ϱ Cx m * (Λ ^ 8 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 4 / √((K : ℝ) * b)) ∧
          ∀ (h R : ℕ), 1 ≤ h → 1 ≤ R → ∀ ω : Fin R → Round K b, (∀ ρ l, ((ω ρ).src l).card = h) →
            |S.sampledTangentVhat T h x ω - (S.toCV T).sampledVhat false h x ω|
              ≤ tangentConst A ϱ Cx m * (Λ ^ 8 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 4 / √((K : ℝ) * b)) := by
  have hCx := hS.reading.nonneg
  have hlog := (one_le_log_size hK hb T).1
  obtain ⟨g1, g2, g3, g4, g5⟩ := readingLevel_facts hCx m hlog
  set lg := Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) with hlg
  set lev := √((Cx * (((4 : ℕ) : ℝ) + 8) + 1) * lg) with hlev
  set τ := readingLevel Cx m lg with hτ
  have h1 := prob_not_stableAt_le hK hb hS
  have h2 := S.prob_not_tameGap_le (P := P) (T := T) (u := lev) hS.reading hS.plain.differentiable_grad (by omega) (by omega)
    (by linarith) g2
  refine ⟨{x | ¬ ∀ k, S.StableAt T |ϱ| Λ τ x k} ∪ {x | ¬ S.TameGap T lev x}, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← add_div]; ring
  · intro x hx
    rw [Set.mem_union, not_or] at hx
    simp only [Set.mem_ofPred_eq, not_not] at hx
    have hg : S.TameGap T τ x := fun i j hij =>
      (hx.2 i j hij).trans (mul_le_mul_of_nonneg_right g3 (norm_nonneg _))
    have hsm' : 40800 * hbd A |ϱ| ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b) := by
      rw [g5]; refine le_trans (le_of_eq ?_) hsm; ring
    have key := GDSpec.abs_tangentVhat_sub_le hS.plain hK hb hS.one_le g4 hsm' hx.1 hg
    have e : 224000 * hbd A |ϱ| ^ 20 * Λ ^ 8 * τ ^ 8 / √((K : ℝ) * b)
        = tangentConst A ϱ Cx m * (Λ ^ 8 * lg ^ 4 / √((K : ℝ) * b)) := by
      rw [show τ ^ 8 = (τ ^ 2) ^ 4 by ring, g5, tangentConst]; ring
    rw [e] at key
    exact key

end

/-- Bookkeeping shared by the two coverage theorems without retraining. -/
theorem rate_bounds {K b m : ℕ} (T : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) {Cx Cω Λ : ℝ} (hCx : 0 ≤ Cx) (hΛ : 1 ≤ Λ) :
    Λ ^ 8 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 4 / √((K : ℝ) * b)
        ≤ Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) ∧
      ((2 * m + 3) * Cx + Cω) / ((K : ℝ) * b) ^ 8
        ≤ ((2 * m + 3) * max Cx 0 + |Cω|) * (Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)) := by
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have hlg0 : 0 ≤ lg := by linarith
  constructor
  · refine div_le_div_of_nonneg_right ?_ hs.le
    exact mul_le_mul (pow_le_pow_right₀ hΛ (by norm_num)) (pow_le_pow_right₀ hlog (by norm_num)) (by positivity) (by positivity)
  · rw [max_eq_left hCx]
    have h1 : (2 * (m : ℝ) + 3) * Cx + Cω ≤ (2 * m + 3) * Cx + |Cω| := by linarith [le_abs_self Cω]
    have h2 : 0 ≤ (2 * (m : ℝ) + 3) * Cx + |Cω| := by positivity
    have h3 : √n ≤ n ^ 8 := by
      have h4 : √n ≤ n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      exact h4.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : (1 : ℝ) ≤ Λ ^ 44 * lg ^ 12 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) (one_le_pow₀ hlog)
    calc ((2 * (m : ℝ) + 3) * Cx + Cω) / n ^ 8 ≤ ((2 * m + 3) * Cx + |Cω|) / n ^ 8 := by gcongr
      _ ≤ ((2 * m + 3) * Cx + |Cω|) / √n := div_le_div_of_nonneg_left h2 hs h3
      _ ≤ ((2 * m + 3) * Cx + |Cω|) * (Λ ^ 44 * lg ^ 12 / √n) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h5 hs.le) h2

/-- **Stable training is enough, without retraining and for any number of steps.** `S.tangentVhat T` is computed from the
data and the `K` stored training runs; no model is refitted. For gradient training with `GDSpec.StableTraining` and true
variance at least `c₀ > 0`, for all levels simultaneously,
`|P(|√n (R̂ - R̄)| ≤ z √V̂) - (1 - α)| ≤ C Λ⁴⁴ (log (e n (T + 1)))¹² / √n`, where `C` does not depend on the number of
steps, the batch schedule, the step sizes, the decay factors, the initial value, the number of parameters or the data
law. -/
theorem stable_training_interval_without_retraining (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |(sampleLaw K b P).real
              {x | |√((K : ℝ) * b) * ((S.toCV T).Rhat x - (S.toCV T).Rbar P x)| ≤ z * √(S.tangentVhat T x)} - (1 - α)|
            ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  obtain ⟨C₂, hC₂, H₂⟩ := any_learner_interval_approx.{u} K hK A c₀ ((2 * m + 2) * Cx + Cω) hc
  have hM1 := one_le_levelConst (le_max_right Cx 0) m
  have hG1 := StableTraining.one_le_hbd A |ϱ|
  set M := levelConst (max Cx 0) m with hM
  set G := StableTraining.hbd A |ϱ| with hG
  set C₃ := tangentConst A ϱ (max Cx 0) m with hC₃
  have hC₃0 : 0 ≤ C₃ := tangentConst_nonneg (le_max_right _ _) m
  set C₄ := (2 * (m : ℝ) + 3) * max Cx 0 + |Cω| with hC₄
  have hC₄0 : 0 ≤ C₄ := by have := le_max_right Cx 0; positivity
  set C₅ := C₀ + 40800 * G ^ 16 * M with hC₅
  have hC₅1 : 1 ≤ C₅ := by
    have : 0 ≤ 40800 * G ^ 16 * M := by positivity
    linarith
  refine ⟨C₂ * (C₁ ^ 4 + C₃) + C₄ + C₅, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hs2 z α hz
  have hCx := hS.reading.nonneg
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  obtain ⟨r1, r2⟩ := rate_bounds (m := m) T hK hb (Cx := Cx) (Cω := Cω) hCx hΛ
  rw [max_eq_left hCx] at hM hC₃
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have hlg0 : 0 ≤ lg := by linarith
  set a := Λ ^ 44 * lg ^ 12 / √n with ha
  have ha0 : 0 ≤ a := by positivity
  have e0 : (C₂ * (C₁ ^ 4 + C₃) + C₄ + C₅) * Λ ^ 44 * lg ^ 12 / √n = (C₂ * (C₁ ^ 4 + C₃) + C₄ + C₅) * a := by rw [ha]; ring
  rw [e0]
  by_cases hsmall : C₅ * Λ ^ 6 * lg ≤ √n
  · have s1 : C₀ * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      have : 0 ≤ 40800 * G ^ 16 * M := by positivity
      gcongr; linarith
    have s2 : 40800 * G ^ 16 * M * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      gcongr; linarith
    obtain ⟨D⟩ := H Z Θ E P K b S T Cω c₀ Λ hK hb hS hs2 s1
    rw [hM] at s2
    obtain ⟨bad, hbad, hclose⟩ := prob_not_close_le hK hb hS s2
    rw [← hC₃] at hclose
    have h1 : (sampleLaw K b P).real {x | C₃ * (Λ ^ 8 * lg ^ 4 / √n) < |S.tangentVhat T x - (S.toCV T).Vhat x|}
        ≤ ((2 * m + 3) * Cx + Cω) / n ^ 8 := by
      refine (measureReal_mono fun x hx => ?_).trans hbad
      by_contra hcon
      exact absurd (hclose x hcon).1 (not_le.2 hx)
    refine (H₂ Z P b (S.toCV T) _ hb D (S.tangentVhat T) _ _ (by positivity) h1 z α hz).trans ?_
    have e1 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 / √n = C₁ ^ 4 * a := by rw [ha]; ring
    rw [e1]
    have h2 : C₃ * (Λ ^ 8 * lg ^ 4 / √n) ≤ C₃ * a := mul_le_mul_of_nonneg_left r1 hC₃0
    have h3 : 0 ≤ C₅ * a := by positivity
    calc C₂ * (C₁ ^ 4 * a + C₃ * (Λ ^ 8 * lg ^ 4 / √n)) + ((2 * m + 3) * Cx + Cω) / n ^ 8
        ≤ C₂ * (C₁ ^ 4 * a + C₃ * a) + C₄ * a := by gcongr
      _ ≤ _ := by linarith
  · refine (abs_prob_sub_le_one _ _ hz).trans ((one_le_rate hC₅1 hΛ hlog hs hsmall).trans ?_)
    have e1 : C₅ * Λ ^ 44 * lg ^ 12 / √n = C₅ * a := by rw [ha]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ ha0
    have : 0 ≤ C₂ * (C₁ ^ 4 + C₃) + C₄ := by positivity
    linarith

/-- **Stable training is enough: sampled sources, no retraining.** `h` sources per fold are drawn in each of `R`
independent rounds; each of them costs one linearised pass through each stored run that used it, and no model is refitted. The
coverage error is `O(Λ⁴⁴ (log (e n (T + 1)))¹² / √n + Λ⁸⁸ (log (e n (T + 1)))²⁴ / (R h))`; with `R h` of order `√n` both terms have
the same order in `n`, up to logarithms. -/
theorem stable_training_sampled_interval_without_retraining (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ)
    (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √(S.sampledTangentVhat T h q.1 q.2)} - (1 - α)|
            ≤ C * (Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + Λ ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  obtain ⟨C₂, hC₂, H₂⟩ := any_learner_sampled_interval_approx.{u} K hK A c₀ ((2 * m + 2) * Cx + Cω) hc
  have hM1 := one_le_levelConst (le_max_right Cx 0) m
  have hG1 := StableTraining.one_le_hbd A |ϱ|
  set M := levelConst (max Cx 0) m with hM
  set G := StableTraining.hbd A |ϱ| with hG
  set C₃ := tangentConst A ϱ (max Cx 0) m with hC₃
  have hC₃0 : 0 ≤ C₃ := tangentConst_nonneg (le_max_right _ _) m
  set C₄ := (2 * (m : ℝ) + 3) * max Cx 0 + |Cω| with hC₄
  have hC₄0 : 0 ≤ C₄ := by have := le_max_right Cx 0; positivity
  set C₅ := C₀ + 40800 * G ^ 16 * M with hC₅
  have hC₅1 : 1 ≤ C₅ := by
    have : 0 ≤ 40800 * G ^ 16 * M := by positivity
    linarith
  refine ⟨C₂ * (C₁ ^ 8 + C₃) + C₄ + C₅, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hs2 h R hh hhb hR z α hz
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hCx := hS.reading.nonneg
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  obtain ⟨r1, r2⟩ := rate_bounds (m := m) T hK hb (Cx := Cx) (Cω := Cω) hCx hΛ
  rw [max_eq_left hCx] at hM hC₃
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
  by_cases hsmall : C₅ * Λ ^ 6 * lg ≤ √n
  · have s1 : C₀ * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      have : 0 ≤ 40800 * G ^ 16 * M := by positivity
      gcongr; linarith
    have s2 : 40800 * G ^ 16 * M * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      gcongr; linarith
    obtain ⟨D⟩ := H Z Θ E P K b S T Cω c₀ Λ hK hb hS hs2 s1
    rw [hM] at s2
    obtain ⟨bad, hbad, hclose⟩ := prob_not_close_le hK hb hS s2
    rw [← hC₃] at hclose
    set μ := sampleLaw K b P with hμ
    set ν := Round.lawR K b h R with hν
    have h1 : (μ.prod ν).real {q | C₃ * (Λ ^ 8 * lg ^ 4 / √n)
        < |S.sampledTangentVhat T h q.1 q.2 - (S.toCV T).sampledVhat false h q.1 q.2|} ≤ ((2 * m + 3) * Cx + Cω) / n ^ 8 := by
      have h2 : ∀ᵐ q ∂μ.prod ν, ∀ ρ l, ((q.2 ρ).src l).card = h :=
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Round.ae_card_src hhb R)
      have h3 : {q : (Pt K b → Z) × (Fin R → Round K b) | C₃ * (Λ ^ 8 * lg ^ 4 / √n)
          < |S.sampledTangentVhat T h q.1 q.2 - (S.toCV T).sampledVhat false h q.1 q.2|}
            ≤ᵐ[μ.prod ν] Prod.fst ⁻¹' toMeasurable μ bad := by
        filter_upwards [h2] with q hq hq1
        by_contra hcon
        have h4 : q.1 ∉ bad := fun h5 => hcon (subset_toMeasurable μ bad h5)
        exact absurd ((hclose q.1 h4).2 h R hh hR q.2 hq) (not_le.2 hq1)
      have h5 : (μ.prod ν) (Prod.fst ⁻¹' toMeasurable μ bad) = μ bad := by
        rw [(measurePreserving_fst (μ := μ) (ν := ν)).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
          measure_toMeasurable]
      refine le_trans ?_ hbad
      rw [measureReal_def, measureReal_def, ← h5]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h3)
    refine (H₂ Z P b (S.toCV T) _ hb D false h R hh hhb hR (fun q => S.sampledTangentVhat T h q.1 q.2) _ _ (by positivity) h1
      z α hz).trans ?_
    have e1 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 / √n = C₁ ^ 4 * a := by rw [ha]; ring
    have e2 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 8 / ((R : ℝ) * h) = C₁ ^ 8 * c := by rw [hcd]; ring
    rw [e1, e2]
    have h2 : C₃ * (Λ ^ 8 * lg ^ 4 / √n) ≤ C₃ * a := mul_le_mul_of_nonneg_left r1 hC₃0
    have h3 : C₁ ^ 4 ≤ C₁ ^ 8 := pow_le_pow_right₀ hC₁ (by norm_num)
    have h4 : 0 ≤ C₅ * (a + c) := by positivity
    have h5 : 0 ≤ C₂ * C₃ * c + C₄ * c := by positivity
    calc C₂ * (C₁ ^ 4 * a + C₁ ^ 8 * c + C₃ * (Λ ^ 8 * lg ^ 4 / √n)) + ((2 * m + 3) * Cx + Cω) / n ^ 8
        ≤ C₂ * (C₁ ^ 8 * a + C₁ ^ 8 * c + C₃ * a) + C₄ * a := by gcongr
      _ ≤ _ := by linarith
  · refine (abs_prob_sub_le_one _ _ hz).trans ((one_le_rate hC₅1 hΛ hlog hs hsmall).trans ?_)
    have e1 : C₅ * Λ ^ 44 * lg ^ 12 / √n = C₅ * a := by rw [ha]; ring
    rw [e1]
    have h1 : 0 ≤ C₂ * (C₁ ^ 8 + C₃) + C₄ := by positivity
    calc C₅ * a ≤ C₅ * (a + c) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end CVNet
