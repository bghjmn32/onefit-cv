import CVNet.Traj.ProductLaw
import CVNet.Traj.Measurable
/-! # Readings of directions that do not depend on the sample being read

A direction computed without the sample `z_s` is, conditionally on the other samples, a fixed
direction. A sub-Gaussian tail for readings of fixed directions therefore carries over to it, and a
polynomial number of such directions is handled at the price of a logarithm. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- Readings of a fixed direction have sub-Gaussian tails:
`P(‖X_z a‖ > u ‖a‖) ≤ Cₓ exp(-u² / Cₓ)` for every fixed direction `a` and every `u ≥ 0`. -/
def SubGaussianReading (read : Z → Θ →L[ℝ] E) (P : Measure Z) (Cx : ℝ) : Prop :=
  ∀ (a : Θ) (u : ℝ), 0 ≤ u → P.real {z | u * ‖a‖ < ‖read z a‖} ≤ Cx * Real.exp (-(u ^ 2 / Cx))

omit [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem SubGaussianReading.nonneg {read : Z → Θ →L[ℝ] E} {P : Measure Z} {Cx : ℝ}
    (h : SubGaussianReading read P Cx) : 0 ≤ Cx := by
  have h0 := h 0 0 le_rfl
  have h1 : 0 ≤ Cx * Real.exp (-(0 ^ 2 / Cx)) := le_trans measureReal_nonneg h0
  exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)

theorem measurable_reading {read : Z → Θ →L[ℝ] E} (hread : ∀ ϑ : Θ, Measurable fun z => read z ϑ) :
    Measurable fun q : Z × Θ => read q.1 q.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (ϑ : Θ) (z : Z) => read z ϑ)
    (fun z => (read z).continuous) (fun ϑ => hread ϑ)
  exact h.comp measurable_swap

/-- **One direction.** If `a` does not read the sample `s`, the tail of a fixed direction applies. -/
theorem SubGaussianReading.tail_indep {read : Z → Θ →L[ℝ] E} {P : Measure Z} [IsProbabilityMeasure P] {Cx : ℝ}
    (h : SubGaussianReading read P Cx) (hread : ∀ ϑ : Θ, Measurable fun z => read z ϑ)
    (s : Pt K b) {a : (Pt K b → Z) → Θ} (ha : Measurable a) (hs : ∀ x z, a (Function.update x s z) = a x)
    {u : ℝ} (hu : 0 ≤ u) :
    (sampleLaw K b P).real {x | u * ‖a x‖ < ‖read (x s) (a x)‖} ≤ Cx * Real.exp (-(u ^ 2 / Cx)) := by
  have hjoint := measurable_reading hread
  set B : Set ((Pt K b → Z) × Z) := {q | u * ‖a q.1‖ < ‖read q.2 (a q.1)‖} with hB
  have hBm : MeasurableSet B := by
    refine measurableSet_lt ?_ ?_
    · exact ((ha.comp measurable_fst).norm).const_mul u
    · exact (hjoint.comp (measurable_snd.prodMk (ha.comp measurable_fst))).norm
  let G : (Pt K b → Z) → Z → ℝ≥0∞ := fun x ζ => B.indicator 1 (x, ζ)
  have hG : Measurable (Function.uncurry G) := (measurable_const (a := (1 : ℝ≥0∞))).indicator hBm
  have hGs : ∀ x z ζ, G (Function.update x s z) ζ = G x ζ := by
    intro x z ζ
    have h1 : ((Function.update x s z, ζ) ∈ B) ↔ ((x, ζ) ∈ B) := by
      simp only [hB, Set.mem_ofPred_eq, hs x z]
    show B.indicator 1 (Function.update x s z, ζ) = B.indicator 1 (x, ζ)
    by_cases h2 : (x, ζ) ∈ B
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h1.2 h2)]; rfl
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (fun h3 => h2 (h1.1 h3))]
  have hI := lintegral_indep_coord P s G hG hGs
  have hSm : MeasurableSet {x : Pt K b → Z | u * ‖a x‖ < ‖read (x s) (a x)‖} :=
    measurableSet_lt (ha.norm.const_mul u) (hjoint.comp ((measurable_pi_apply s).prodMk ha)).norm
  have h1 : ∫⁻ x, G x (x s) ∂sampleLaw K b P = sampleLaw K b P {x | u * ‖a x‖ < ‖read (x s) (a x)‖} := by
    rw [← lintegral_indicator_one hSm]
    rfl
  have h2 : ∀ x, ∫⁻ ζ, G x ζ ∂P ≤ ENNReal.ofReal (Cx * Real.exp (-(u ^ 2 / Cx))) := by
    intro x
    have hSx : MeasurableSet {ζ : Z | u * ‖a x‖ < ‖read ζ (a x)‖} :=
      measurableSet_lt measurable_const (hread (a x)).norm
    have h3 : ∫⁻ ζ, G x ζ ∂P = P {ζ | u * ‖a x‖ < ‖read ζ (a x)‖} := by
      rw [← lintegral_indicator_one hSx]
      rfl
    rw [h3, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (h (a x) u hu)
  have h3 : sampleLaw K b P {x | u * ‖a x‖ < ‖read (x s) (a x)‖}
      ≤ ENNReal.ofReal (Cx * Real.exp (-(u ^ 2 / Cx))) := by
    rw [← h1, hI]
    refine (lintegral_mono h2).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal ?_ h3
  exact mul_nonneg h.nonneg (Real.exp_pos _).le

/-- **A finite family of directions**, each of which does not read the sample it is paired with. -/
theorem SubGaussianReading.tail_family {read : Z → Θ →L[ℝ] E} {P : Measure Z} [IsProbabilityMeasure P] {Cx : ℝ}
    (h : SubGaussianReading read P Cx) (hread : ∀ ϑ : Θ, Measurable fun z => read z ϑ)
    {ι : Type*} (I : Finset ι) (s : ι → Pt K b) (a : ι → (Pt K b → Z) → Θ) (ha : ∀ i ∈ I, Measurable (a i))
    (hs : ∀ i ∈ I, ∀ x z, a i (Function.update x (s i) z) = a i x) {u : ℝ} (hu : 0 ≤ u) :
    (sampleLaw K b P).real {x | ∃ i ∈ I, u * ‖a i x‖ < ‖read (x (s i)) (a i x)‖}
      ≤ (I.card : ℝ) * (Cx * Real.exp (-(u ^ 2 / Cx))) := by
  have e : {x : Pt K b → Z | ∃ i ∈ I, u * ‖a i x‖ < ‖read (x (s i)) (a i x)‖}
      = ⋃ i ∈ I, {x | u * ‖a i x‖ < ‖read (x (s i)) (a i x)‖} := by
    ext x; simp
  rw [e]
  refine (measureReal_biUnion_finset_le I _).trans ?_
  refine (Finset.sum_le_sum fun i hi => h.tail_indep hread (s i) (ha i hi) (hs i hi) hu).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- With `u² = Cₓ (p + 8) log(e n)` a family of at most `N n ^ p` directions fails with probability at
most `N Cₓ / n⁸`. -/
theorem card_mul_tail_le {Cx N n u : ℝ} {p : ℕ} {m : ℕ} (hC : 0 ≤ Cx) (hN : 0 ≤ N) (hn : 1 ≤ n)
    (hm : (m : ℝ) ≤ N * n ^ p) (hu : Cx * ((p : ℝ) + 8) * Real.log (Real.exp 1 * n) ≤ u ^ 2) :
    (m : ℝ) * (Cx * Real.exp (-(u ^ 2 / Cx))) ≤ N * Cx / n ^ 8 := by
  have hn0 : 0 < n := by linarith
  rcases hC.eq_or_lt with h0 | hC0
  · rw [← h0]; simp
  have hen : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : ((p : ℝ) + 8) * Real.log (Real.exp 1 * n) ≤ u ^ 2 / Cx := by
    rw [le_div_iff₀ hC0]; linarith
  have h2 : Real.exp (-(u ^ 2 / Cx)) ≤ 1 / n ^ (p + 8) := by
    have h3 : Real.exp (-(u ^ 2 / Cx)) ≤ Real.exp (-(((p : ℝ) + 8) * Real.log n)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
      exact Real.log_le_log hn0 (le_mul_of_one_le_left hn0.le hen)
    refine h3.trans (le_of_eq ?_)
    rw [Real.exp_neg, one_div]
    congr 1
    rw [mul_comm, Real.exp_mul, Real.exp_log hn0, ← Real.rpow_natCast]
    push_cast
    rfl
  calc (m : ℝ) * (Cx * Real.exp (-(u ^ 2 / Cx))) ≤ (N * n ^ p) * (Cx * (1 / n ^ (p + 8))) := by gcongr
    _ = N * Cx / n ^ 8 := by
      rw [pow_add]; field_simp

end
end CVNet
