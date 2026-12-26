import Secret.NormTail
/-! # Tail of the injective norm of a Gaussian tensor: exchange of integrals and choice of height -/

open MeasureTheory ProbabilityTheory Finset Metric
open NetPrice (gs dot)
open scoped ENNReal NNReal

namespace Secret
variable {m d : ℕ}

/-- Expected exponential integral over a set of finite measure on which the inner expectation is
bounded. -/
theorem swap_le {A V : Type*} [MeasurableSpace A] [MeasurableSpace V] (μ : Measure A) [SFinite μ] (ν : Measure V) [SFinite ν]
    {f : A → V → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {S : Set V} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (h : ∀ v ∈ S, ∫⁻ a, f a v ∂μ ≤ c) : ∫⁻ a, (∫⁻ v in S, f a v ∂ν) ∂μ ≤ c * ν S := by
  rw [lintegral_lintegral_swap hf.aemeasurable, ← setLIntegral_const]
  exact setLIntegral_mono' hS h

theorem upper_int (l : ℝ) : ∫⁻ Y, (∫⁻ v in ball (0 : Slots m d) 2, ex l Y v) ∂gs (Fin m → Fin d)
    ≤ ENNReal.ofReal (2 * Real.exp (l ^ 2 * 4 ^ m / 2)) * volume (ball (0 : Slots m d) 2) :=
  swap_le _ _ (measurable_ex l) measurableSet_ball fun _ hv => ex_int_le l hv

/-- Tail of the norm at height `B √d`: the exponent is linear in `d`. -/
theorem norm_tail (hm : 1 ≤ m) (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B) :
    (gs (Fin m → Fin d)).real {Y | B * √(d : ℝ) ≤ ‖mform Y‖}
      ≤ 2 * (Real.exp (4 ^ m / 2 - B / 2) * (2 / rad m) ^ m) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd'
  have hsq : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hd'.le
  have hr := rad_pos hm
  set V := (volume (ball (0 : Slots m d) 2)).toReal with hV
  have hVfin : volume (ball (0 : Slots m d) 2) ≠ ∞ := measure_ball_lt_top.ne
  have hVpos : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ two_pos).ne' hVfin
  have hVe : volume (ball (0 : Slots m d) 2) = ENNReal.ofReal V := (ENNReal.ofReal_toReal hVfin).symm
  have hfin : Module.finrank ℝ (Slots m d) = m * d := by
    rw [Module.finrank_pi_fintype]; simp
  set G := (rad m / 2) ^ (m * d) with hG
  have hGpos : 0 < G := by positivity
  set Φ : ((Fin m → Fin d) → ℝ) → ℝ≥0∞ := fun Y => ∫⁻ v in ball (0 : Slots m d) 2, ex (√(d : ℝ)) Y v with hΦ
  have mΦ : Measurable Φ := (measurable_ex (m := m) (d := d) (√(d : ℝ))).lintegral_prod_right'
  set ε := ENNReal.ofReal (Real.exp (√(d : ℝ) * (B * √(d : ℝ)) / 2)) * (ENNReal.ofReal G * volume (ball (0 : Slots m d) 2)) with hε
  have hsub : {Y : (Fin m → Fin d) → ℝ | B * √(d : ℝ) ≤ ‖mform Y‖} ⊆ {Y | ε ≤ Φ Y} := by
    intro Y hY
    have h := lower_int hm (mform Y) hsd.le (mul_pos hB hsd) hY
    rw [hfin] at h
    exact h
  have h1 : ε * (gs (Fin m → Fin d)) {Y | B * √(d : ℝ) ≤ ‖mform Y‖}
      ≤ ENNReal.ofReal (2 * Real.exp (√(d : ℝ) ^ 2 * 4 ^ m / 2)) * volume (ball (0 : Slots m d) 2) :=
    ((mul_le_mul_right (measure_mono hsub) ε).trans (mul_meas_ge_le_lintegral mΦ ε)).trans (upper_int _)
  have h2 : (gs (Fin m → Fin d)) {Y | B * √(d : ℝ) ≤ ‖mform Y‖}
      = ENNReal.ofReal ((gs (Fin m → Fin d)).real {Y | B * √(d : ℝ) ≤ ‖mform Y‖}) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  set p := (gs (Fin m → Fin d)).real {Y | B * √(d : ℝ) ≤ ‖mform Y‖} with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  rw [hε, h2, hVe, ← ENNReal.ofReal_mul hGpos.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h3 : √(d : ℝ) * (B * √(d : ℝ)) / 2 = d * (B / 2) := by rw [show √(d : ℝ) * (B * √(d : ℝ)) = B * (√(d : ℝ) * √(d : ℝ)) by ring, hsq]; ring
  have h4 : √(d : ℝ) ^ 2 * 4 ^ m / 2 = d * (4 ^ m / 2) := by rw [sq, hsq]; ring
  rw [h3, h4] at h1
  have h5 : Real.exp (d * (B / 2)) * G * p ≤ 2 * Real.exp (d * (4 ^ m / 2)) := by
    refine le_of_mul_le_mul_right ?_ hVpos
    linarith
  have h6 : (Real.exp (4 ^ m / 2 - B / 2) * (2 / rad m) ^ m) ^ d = Real.exp (d * (4 ^ m / 2)) / (Real.exp (d * (B / 2)) * G) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_sub, Real.exp_sub, ← pow_mul, hG, ← inv_div (rad m) 2, inv_pow]
    field_simp
  rw [h6, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

theorem exists_height (m : ℕ) (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) : ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, 1 ≤ d →
    2 * (Real.exp (4 ^ m / 2 - B / 2) * (2 / rad m) ^ m) ^ d ≤ η := by
  have hr := rad_pos hm
  set G := (2 / rad m) ^ m with hG
  have hGpos : 0 < G := by positivity
  set q := min 1 (η / 2) with hq
  have hqpos : 0 < q := lt_min one_pos (half_pos hη)
  refine ⟨max 1 (4 ^ m - 2 * Real.log (q / G)), lt_max_of_lt_left one_pos, fun d hd => ?_⟩
  set B := max 1 (4 ^ m - 2 * Real.log (q / G)) with hB
  have h1 : 4 ^ m - 2 * Real.log (q / G) ≤ B := le_max_right _ _
  have h2 : Real.exp (4 ^ m / 2 - B / 2) * G ≤ q := by
    have h3 : Real.exp (4 ^ m / 2 - B / 2) ≤ q / G := by
      rw [← Real.exp_log (div_pos hqpos hGpos)]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ q / G * G := mul_le_mul_of_nonneg_right h3 hGpos.le
      _ = q := div_mul_cancel₀ _ hGpos.ne'
  have h4 : (Real.exp (4 ^ m / 2 - B / 2) * G) ^ d ≤ q := by
    refine (pow_le_pow_left₀ (by positivity) h2 d).trans ?_
    exact (pow_le_pow_of_le_one hqpos.le (min_le_left _ _) hd).trans (pow_one q).le
  have h5 : q ≤ η / 2 := min_le_right _ _
  linarith

end Secret
