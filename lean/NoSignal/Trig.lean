import NoSignal.Defs

namespace NoSignal
open MeasureTheory Set

/-! ### scalar inequalities -/

lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg ht
  have hpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (1 + t + t ^ 2 / 2)⁻¹ := by gcongr
    _ ≤ 1 - t + t ^ 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg (t ^ 2)]

lemma abs_cos_sub_exp_le (x : ℝ) : |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 / 8 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.cos_le_one_sub_sq_div_two_add_pow_four x
  have h3 := exp_neg_le_quad (t := x ^ 2 / 2) (by positivity)
  have h4 := Real.add_one_le_exp (-(x ^ 2 / 2))
  have h5 : 0 ≤ x ^ 4 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_sinc_sub_one_le (t : ℝ) (ht : t ≠ 0) : |Real.sin t / t - 1| ≤ t ^ 2 / 6 := by
  wlog hpos : 0 < t generalizing t
  · have hneg : 0 < -t := by
      rcases lt_or_gt_of_ne ht with h | h
      · linarith
      · exact absurd h hpos
    have := this (-t) (neg_ne_zero.2 ht) hneg
    simpa [Real.sin_neg, neg_div_neg_eq] using this
  have h1 := Real.sin_gt_sub_cube hpos
  have h2 := Real.sin_lt hpos
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hpos]
    nlinarith
  · have : Real.sin t / t ≤ 1 := by rw [div_le_one hpos]; exact h2.le
    nlinarith [sq_nonneg t]

lemma abs_sinc_le_one (t : ℝ) : |Real.sin t / t| ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [abs_div, div_le_one (abs_pos.2 h)]
    exact Real.abs_sin_le_abs (x := t)

/-! ### exponential integrals -/

lemma integral_abs_exp (f : ℝ → ℝ) (δ : ℝ) :
    ∫ u, f |u| * Real.exp (-(δ * |u|)) = 2 * ∫ u in Ioi (0:ℝ), f u * Real.exp (-(δ * u)) :=
  integral_comp_abs (f := fun v => f v * Real.exp (-(δ * v)))

lemma integrable_comp_abs' {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have hf' : IntegrableOn (fun x => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf'
  have := int_Iic.union hf'
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma integrable_abs_pow_exp (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : ℝ => |u| ^ m * Real.exp (-(δ * |u|))) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-(δ * u))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := δ)
      (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos hδ
    refine this.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact integrable_comp_abs' (f := fun v : ℝ => v ^ m * Real.exp (-(δ * v))) h1

lemma integral_abs_pow_exp (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : ℝ, |u| ^ m * Real.exp (-(δ * |u|)) = 2 * (m.factorial / δ ^ (m + 1)) := by
  rw [integral_abs_exp (fun v => v ^ m)]
  congr 1
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := δ) (by positivity) hδ
  rw [Real.Gamma_nat_eq_factorial] at h
  calc ∫ u in Ioi (0:ℝ), u ^ m * Real.exp (-(δ * u))
      = ∫ t in Ioi (0:ℝ), t ^ ((m : ℝ) + 1 - 1) * Real.exp (-(δ * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        simp [Real.rpow_natCast]
    _ = _ := by
        rw [h]
        have : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast, one_div, inv_pow]
        field_simp

lemma integrable_exp_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : ℝ => Real.exp (-(δ * |u|))) := by
  simpa using integrable_abs_pow_exp 0 hδ

lemma integral_exp_abs {δ : ℝ} (hδ : 0 < δ) : ∫ u : ℝ, Real.exp (-(δ * |u|)) = 2 / δ := by
  have := integral_abs_pow_exp 0 hδ
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at this
  rw [this]; ring

/-- Lorentzian: the cosine transform of `exp (-δ|u|)` -/
lemma integral_cos_exp_abs {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∫ u : ℝ, Real.cos (u * z) * Real.exp (-(δ * |u|)) = 2 * (δ / (δ ^ 2 + z ^ 2)) := by
  have h0 : ∀ u : ℝ, Real.cos (u * z) * Real.exp (-(δ * |u|))
      = Real.cos (|u| * z) * Real.exp (-(δ * |u|)) := by
    intro u
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_mul, Real.cos_neg]
  simp_rw [h0]
  rw [integral_abs_exp (fun v => Real.cos (v * z))]
  congr 1
  have hre : (-(δ : ℂ) + z * Complex.I).re < 0 := by simp [hδ]
  have h := integral_exp_mul_complex_Ioi hre 0
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have h2 : ∫ u in Ioi (0:ℝ), Real.cos (u * z) * Real.exp (-(δ * u)) =
      (∫ u in Ioi (0:ℝ), Complex.exp ((-(δ : ℂ) + z * Complex.I) * u)).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [RCLike.re_eq_complex_re, Complex.exp_re]
    simp
    ring_nf
  rw [h2, h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  field_simp

end NoSignal
