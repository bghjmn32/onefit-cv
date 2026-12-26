import CVNet.AnyLearner.Main
import CVNet.StableTraining.TameReadings
import CVNet.StableTraining.DeletionTables
/-! # Stable training is enough, for any number of steps

Gradient training whose readouts have sub-Gaussian directional tails, whose data matrix has operator
norm of order `√n`, and whose accumulated amplification is at most `Λ` on an event of probability at
least `1 - Cω / n⁸`, satisfies the interface of the theorem on arbitrary learners with
`ℓ = C Λ¹¹ (log (e n (T + 1)))³`. Hence the interval has coverage error at most
`C Λ⁴⁴ (log (e n (T + 1)))¹² / √n`. The constant does not depend on the number of steps `T`, and no upper
bound on `T` is assumed: `T` enters through the logarithm only. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- The stacked data matrix has operator norm at most `ϱ √n`. -/
def BoundedStack (ϱ : ℝ) (x : Pt K b → Z) : Prop :=
  ∀ v : Θ, ∑ p, ‖S.read (x p) v‖ ^ 2 ≤ ϱ ^ 2 * ((K : ℝ) * b) * ‖v‖ ^ 2

/-- **Stable training.** Hypotheses on the training rule `S`, run for `T` steps, and on the data law
`P`; `n = K b`.
* `plain`: gradient descent (full batch or any batch schedule) with nonnegative step sizes and any decay
  factors, on losses whose gradient, like the evaluation loss, is bounded by `A` together with its
  derivatives up to order three;
* `dim_le`: the readout has dimension at most `m` (the parameter space is unrestricted);
* `reading`: readings of a fixed direction have sub-Gaussian tails with constant `Cx`;
* `event`: outside an event of probability `Cω / n⁸` the data matrix has operator norm at most `ϱ √n`,
  and training amplifies perturbations by at most `Λ` in total. -/
structure StableTraining (P : Measure Z) (T : ℕ) (A ϱ Cx Cω Λ : ℝ) (m : ℕ) : Prop where
  plain : S.PlainGD A
  dim_le : finrank ℝ E ≤ m
  reading : SubGaussianReading S.read P Cx
  one_le : 1 ≤ Λ
  event : (sampleLaw K b P).real {x | ¬ (S.BoundedStack ϱ x ∧ ∀ k, S.BoundedAmplification T Λ x k)}
    ≤ Cω / ((K : ℝ) * b) ^ 8

theorem PlainGD.abs_score_le {S : GDSpec Z Θ E K b} {A : ℝ} (h : S.PlainGD A) (z : Z) (e : E) : |S.score z e| ≤ A := by
  have := h.score_le z e 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

theorem PlainGD.differentiable_grad {S : GDSpec Z Θ E K b} {A : ℝ} (h : S.PlainGD A) (z : Z) : Differentiable ℝ (S.grad z) :=
  (h.grad_smooth z).differentiable (by norm_num)

end GDSpec

/-- Square of the reading level, divided by `log (e n (T + 1))`. -/
noncomputable def levelConst (Cx : ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ 2 * (Cx * (((4 : ℕ) : ℝ) + 8) + 1)

theorem one_le_levelConst {Cx : ℝ} (h : 0 ≤ Cx) (m : ℕ) : 1 ≤ levelConst Cx m := by
  unfold levelConst
  have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have h2 : 1 ≤ Cx * (((4 : ℕ) : ℝ) + 8) + 1 := by
    have : 0 ≤ Cx * (((4 : ℕ) : ℝ) + 8) := by positivity
    linarith
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- The logarithmic factor of the rates: at least one, and at least `log (e n)`. -/
theorem one_le_log_size {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) (T : ℕ) :
    1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ∧
      Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) := by
  have hn := four_le_size hK hb
  have hT : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have h1 : (K : ℝ) * b ≤ (K : ℝ) * b * (T + 1) := le_mul_of_one_le_right (by linarith) hT
  have he := Real.exp_pos 1
  constructor
  · rw [Real.log_mul he.ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (K : ℝ) * b * (T + 1))]
  · exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h1 he.le)

/-- For a number of steps that is polynomial in `n` the logarithmic factor is of order `log (e n)`. -/
theorem log_size_le_of_le_pow {K b T p : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hT : (T : ℝ) ≤ ((K : ℝ) * b) ^ p) :
    Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ≤ (p + 2) * Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
  have hn := four_le_size hK hb
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have he := Real.exp_pos 1
  have h1 : 1 ≤ n ^ p := one_le_pow₀ (by linarith)
  have h2 : (T : ℝ) + 1 ≤ n ^ (p + 1) := by
    rw [pow_succ]; nlinarith
  have h3 : n * ((T : ℝ) + 1) ≤ n ^ (p + 2) := by
    calc n * ((T : ℝ) + 1) ≤ n * n ^ (p + 1) := mul_le_mul_of_nonneg_left h2 hn0.le
      _ = n ^ (p + 2) := by ring
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h3 he.le)).trans ?_
  rw [Real.log_mul he.ne' (by positivity), Real.log_mul he.ne' hn0.ne', Real.log_exp, Real.log_pow]
  push_cast
  have : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  nlinarith

/-- The level `τ` at which a sample reads a direction computed without it: `τ² = levelConst · lg`, where `lg` stands for
`log (e n (T + 1))`. -/
noncomputable def readingLevel (Cx : ℝ) (m : ℕ) (lg : ℝ) : ℝ := ((m : ℝ) + 1) * √((Cx * (((4 : ℕ) : ℝ) + 8) + 1) * lg)

theorem readingLevel_facts {Cx lg : ℝ} (hCx : 0 ≤ Cx) (m : ℕ) (hlg : 1 ≤ lg) :
    1 ≤ √((Cx * (((4 : ℕ) : ℝ) + 8) + 1) * lg) ∧
      Cx * (((4 : ℕ) : ℝ) + 8) * lg ≤ √((Cx * (((4 : ℕ) : ℝ) + 8) + 1) * lg) ^ 2 ∧
      √((Cx * (((4 : ℕ) : ℝ) + 8) + 1) * lg) ≤ readingLevel Cx m lg ∧
      1 ≤ readingLevel Cx m lg ∧
      readingLevel Cx m lg ^ 2 = levelConst Cx m * lg := by
  have hD1 : 1 ≤ Cx * (((4 : ℕ) : ℝ) + 8) + 1 := by
    have : 0 ≤ Cx * (((4 : ℕ) : ℝ) + 8) := by positivity
    linarith
  have hDl := one_le_mul_of_one_le_of_one_le hD1 hlg
  have h1 := Real.one_le_sqrt.mpr hDl
  have h2 := Real.sq_sqrt (zero_le_one.trans hDl)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine ⟨h1, ?_, le_mul_of_one_le_left (zero_le_one.trans h1) hm1, one_le_mul_of_one_le_of_one_le hm1 h1, ?_⟩
  · rw [h2]; exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hlg)
  · unfold readingLevel levelConst; rw [mul_pow, h2]; ring

/-- **The conditions on the data set hold with high probability**, for every number of steps. -/
theorem prob_not_stableAt_le {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T m : ℕ}
    {A ϱ Cx Cω Λ : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : S.StableTraining P T A ϱ Cx Cω Λ m) :
    (sampleLaw K b P).real
        {x | ¬ ∀ k, S.StableAt T |ϱ| Λ (readingLevel Cx m (Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))))) x k}
      ≤ ((2 * m + 2) * Cx + Cω) / ((K : ℝ) * b) ^ 8 := by
  obtain ⟨h1, h2, -, -, -⟩ := readingLevel_facts hS.reading.nonneg m (one_le_log_size hK hb T).1
  set lg := Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) with hlg
  set lev := √((Cx * (((4 : ℕ) : ℝ) + 8) + 1) * lg) with hlev
  have h3 := S.prob_not_tame_le (P := P) (u := lev) hS.reading hS.plain.differentiable_grad (by omega) (by omega)
    hS.dim_le (by linarith) h2
  have hsub : {x | ¬ ∀ k, S.StableAt T |ϱ| Λ (readingLevel Cx m lg) x k}
      ⊆ {x | ¬ S.TameReadings T lev x} ∪ {x | ¬ (S.BoundedStack ϱ x ∧ ∀ k, S.BoundedAmplification T Λ x k)} := by
    intro x hx
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    simp only [Set.mem_ofPred_eq, not_not] at hcon
    obtain ⟨g1, g2, g3⟩ := hcon
    exact hx fun k => g1.stableAt (by linarith) (abs_nonneg ϱ) hS.dim_le (fun v => by rw [sq_abs]; exact g2 v) (g3 k)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ((add_le_add h3 hS.event).trans (le_of_eq ?_)))
  rw [← add_div]

/-- **Stable training satisfies the interface of the theorem on arbitrary learners**, with
`ℓ = C Λ¹¹ (log (e n (T + 1)))³`, whenever `n` is not too small compared with `Λ` and with `log T`. -/
theorem deletionTables_of_stableTraining (A ϱ Cx : ℝ) (m : ℕ) : ∃ C₀ C : ℝ, 1 ≤ C₀ ∧ 1 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (K b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Cω c₀ Λ : ℝ), 2 ≤ K → 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P →
        C₀ * Λ ^ 6 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ≤ √((K : ℝ) * b) →
        Nonempty ((S.toCV T).DeletionTables P A c₀ ((2 * m + 2) * Cx + Cω)
          (C * Λ ^ 11 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 3)) := by
  obtain ⟨C₀, C, hC₀, hC, H⟩ := deletion_tables_of_stable.{u, v, w} A |ϱ|
  set M := levelConst (max Cx 0) m with hM
  have hM1 : 1 ≤ M := one_le_levelConst (le_max_right _ _) m
  refine ⟨C₀ * M, C * M ^ 3, one_le_mul_of_one_le_of_one_le hC₀ hM1,
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM1), ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ K b S T Cω c₀ Λ hK hb hS hs2 hsmall
  have hCx : 0 ≤ Cx := hS.reading.nonneg
  rw [max_eq_left hCx] at hM
  obtain ⟨hlog, hlog'⟩ := one_le_log_size hK hb T
  have hn4 := four_le_size hK hb
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hlg0 : 0 ≤ lg := by linarith
  obtain ⟨-, -, -, hτ1, hτ2⟩ := readingLevel_facts hCx m hlog
  set τ : ℝ := readingLevel Cx m lg with hτ
  rw [← hM] at hτ2
  have hτ6 : τ ^ 6 = M ^ 3 * lg ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hτ2, mul_pow]
  have hΛ := hS.one_le
  -- the exceptional event
  set μ := sampleLaw K b P with hμ
  set bad : Set (Pt K b → Z) := {x | ¬ ∀ k, S.StableAt T |ϱ| Λ τ x k} with hbad
  have hbadP : μ.real bad ≤ ((2 * m + 2) * Cx + Cω) / n ^ 8 := prob_not_stableAt_le hK hb hS
  have hstable : ∀ x ∈ (toMeasurable μ bad)ᶜ, ∀ k, S.StableAt T |ϱ| Λ τ x k := by
    intro x hx
    have hx' : x ∉ bad := fun h => hx (subset_toMeasurable μ bad h)
    rwa [hbad, Set.mem_ofPred_eq, not_not] at hx'
  have hsm : C₀ * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b) := by
    rw [hτ2]
    refine le_trans (le_of_eq ?_) hsmall
    ring
  have hℓ : C * Λ ^ 11 * τ ^ 6 = C * M ^ 3 * Λ ^ 11 * lg ^ 3 := by rw [hτ6]; ring
  have key := fun x hx => H Z Θ E K b S T Λ τ x hK (by omega) hS.plain hΛ hτ1 hsm (hstable x hx)
  rw [hℓ] at key
  have hℓ1 : lg ^ 3 ≤ C * M ^ 3 * Λ ^ 11 * lg ^ 3 := by
    refine le_mul_of_one_le_left (by positivity) ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM1)) (one_le_pow₀ hΛ)
  exact ⟨{
    good := (toMeasurable μ bad)ᶜ
    measurable_good := (measurableSet_toMeasurable _ _).compl
    bdd := fun x k B ζ => hS.plain.abs_score_le ζ _
    prob := by
      rw [compl_compl, measureReal_def, measure_toMeasurable]
      exact hbadP
    entry := fun x hx => (key x hx).1
    first := fun x hx => (key x hx).2.1
    second := fun x hx => (key x hx).2.2
    one_le := (one_le_pow₀ hlog).trans hℓ1
    log_le := by
      have h1 : lg ≤ lg ^ 3 := le_self_pow₀ hlog (by norm_num)
      have h2 : 1 ≤ C * M ^ 3 * Λ ^ 11 * lg ^ 3 := (one_le_pow₀ hlog).trans hℓ1
      refine hlog'.trans ?_
      calc lg ≤ C * M ^ 3 * Λ ^ 11 * lg ^ 3 := h1.trans hℓ1
        _ ≤ (C * M ^ 3 * Λ ^ 11 * lg ^ 3) ^ 2 := le_self_pow₀ h2 (by norm_num)
    nondeg := hs2 }⟩

/-- Both a coverage probability and its nominal level lie in `[0, 1]`. -/
theorem abs_cover_sub_le_one {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)
    [IsProbabilityMeasure P] {z α : ℝ} (hz : IsTwoSided z α) : |A.cover P z - (1 - α)| ≤ 1 := by
  have h1 : 0 ≤ A.cover P z ∧ A.cover P z ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have h2 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [abs_le]; constructor <;> linarith

/-- **Coverage after stable training, for any number of steps.** Let gradient training satisfy
`GDSpec.StableTraining`, let the true variance be at least `c₀ > 0`. Then for all levels simultaneously
`|P(|√n (R̂ - R̄)| ≤ z √V̂) - (1 - α)| ≤ C Λ⁴⁴ (log (e n (T + 1)))¹² / √n`,
where `n = K b` and `C` depends on `K`, on the bounds `A, ϱ, Cx, Cω, c₀` and on the dimension bound `m` of
the readout only: not on the number of steps, the batch schedule, the step sizes, the decay factors, the
initial value, the number of parameters or the data law. No upper bound on `T` is assumed. -/
theorem stable_training_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |(S.toCV T).cover P z - (1 - α)|
            ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  obtain ⟨C₂, hC₂, H₂⟩ := any_learner_interval.{u} K hK A c₀ ((2 * m + 2) * Cx + Cω) hc
  refine ⟨C₂ * C₁ ^ 4 + C₀, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hs2 z α hz
  obtain ⟨hlog, hlog'⟩ := one_le_log_size hK hb T
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have hlg0 : 0 ≤ lg := by linarith
  by_cases hsmall : C₀ * Λ ^ 6 * lg ≤ √n
  · obtain ⟨D⟩ := H Z Θ E P K b S T Cω c₀ Λ hK hb hS hs2 hsmall
    refine (H₂ Z P b (S.toCV T) _ hb D z α hz).trans ?_
    refine div_le_div_of_nonneg_right ?_ hs.le
    have e : C₂ * (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 = C₂ * C₁ ^ 4 * Λ ^ 44 * lg ^ 12 := by ring
    rw [e]
    have : 0 ≤ C₀ * Λ ^ 44 * lg ^ 12 := by positivity
    linarith
  · refine (abs_cover_sub_le_one _ P hz).trans ?_
    rw [one_le_div hs]
    have h1 : √n ≤ C₀ * Λ ^ 6 * lg := (not_le.1 hsmall).le
    have h2 : Λ ^ 6 ≤ Λ ^ 44 := pow_le_pow_right₀ hΛ (by norm_num)
    have h3 : lg ≤ lg ^ 12 := le_self_pow₀ hlog (by norm_num)
    calc √n ≤ C₀ * Λ ^ 6 * lg := h1
      _ ≤ C₀ * Λ ^ 44 * lg ^ 12 := by gcongr
      _ ≤ (C₂ * C₁ ^ 4 + C₀) * Λ ^ 44 * lg ^ 12 := by
        have : 0 ≤ C₂ * C₁ ^ 4 := by positivity
        gcongr
        linarith

/-- **The same with `log (e n)` only**, when the number of steps is at most a fixed power of `n`; the constant then depends
on the exponent `p`. -/
theorem stable_training_interval_polynomial_steps (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m p : ℕ) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        (T : ℝ) ≤ ((K : ℝ) * b) ^ p → S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P →
        ∀ z α : ℝ, IsTwoSided z α → |(S.toCV T).cover P z - (1 - α)|
            ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C, hC, H⟩ := stable_training_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C * ((p : ℝ) + 2) ^ 12, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hT hS hs2 z α hz
  refine (H Z Θ E P b S T Λ hb hS hs2 z α hz).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 := pow_le_pow_left₀ (zero_le_one.trans (one_le_log_size hK hb T).1) (log_size_le_of_le_pow hK hb hT) 12
  have h2 : 0 ≤ C * Λ ^ 44 := by have := zero_le_one.trans hS.one_le; positivity
  refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq ?_)
  ring

end
end CVNet
