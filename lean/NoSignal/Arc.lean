import NoSignal.Trig

namespace NoSignal
open MeasureTheory Set

lemma ae_ne_zero : ∀ᵐ u : ℝ, u ≠ 0 := by
  rw [ae_iff]
  simp

lemma abs_sin_div_le (u z : ℝ) : |Real.sin (u * z) / u| ≤ |z| := by
  rcases eq_or_ne u 0 with rfl | h
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.2 h)]
    calc |Real.sin (u * z)| ≤ |u * z| := Real.abs_sin_le_abs (x := u * z)
      _ = |z| * |u| := by rw [abs_mul, mul_comm]

lemma measurable_sin_div (z : ℝ) : Measurable (fun u : ℝ => Real.sin (u * z) / u) := by fun_prop

lemma integrable_sin_div {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    Integrable (fun u : ℝ => Real.sin (u * z) / u * Real.exp (-(δ * |u|))) := by
  refine ((integrable_exp_abs hδ).const_mul |z|).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_sin_div_le u z) (Real.exp_pos _).le

/-- the smoothed sign has an explicit Fourier form -/
lemma integral_sin_div {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∫ u : ℝ, Real.sin (u * z) / u * Real.exp (-(δ * |u|)) = 2 * Real.arctan (z / δ) := by
  set F : ℝ → ℝ := fun z => ∫ u : ℝ, Real.sin (u * z) / u * Real.exp (-(δ * |u|)) with hF
  have hd : ∀ z, HasDerivAt F (2 * (δ / (δ ^ 2 + z ^ 2))) z := by
    intro z
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (z : ℝ) (u : ℝ) => Real.sin (u * z) / u * Real.exp (-(δ * |u|)))
      (F' := fun (z : ℝ) (u : ℝ) => Real.cos (u * z) * Real.exp (-(δ * |u|)))
      (bound := fun u => Real.exp (-(δ * |u|))) (x₀ := z) (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun z => (integrable_sin_div hδ z).aestronglyMeasurable)
      (integrable_sin_div hδ z) (by fun_prop)
      (Filter.Eventually.of_forall fun u x _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have := Real.abs_cos_le_one (u * x)
        have h2 := Real.exp_pos (-(δ * |u|))
        nlinarith)
      (integrable_exp_abs hδ)
      (by
        filter_upwards [ae_ne_zero] with u hu x _
        have h1 : HasDerivAt (fun x : ℝ => u * x) u x := by
          simpa using (hasDerivAt_id x).const_mul u
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (u * x)) (Real.cos (u * x) * u) x := h1.sin
        have h3 : HasDerivAt (fun x : ℝ => Real.sin (u * x) / u * Real.exp (-(δ * |u|)))
            (Real.cos (u * x) * u / u * Real.exp (-(δ * |u|))) x :=
          (h2.div_const u).mul_const _
        rwa [mul_div_assoc, div_self hu, mul_one] at h3)
    have h2 := h.2
    rw [integral_cos_exp_abs hδ z] at h2
    exact h2
  have hg : ∀ z, HasDerivAt (fun z => 2 * Real.arctan (z / δ)) (2 * (δ / (δ ^ 2 + z ^ 2))) z := by
    intro z
    have h1 : HasDerivAt (fun x : ℝ => x / δ) (1 / δ) z := (hasDerivAt_id z).div_const δ
    have h2 : HasDerivAt (fun x : ℝ => 2 * Real.arctan (x / δ))
        (2 * (1 / (1 + (z / δ) ^ 2) * (1 / δ))) z := (h1.arctan).const_mul 2
    refine h2.congr_deriv ?_
    have : δ ^ 2 + z ^ 2 ≠ 0 := by positivity
    field_simp
  have hdiff : ∀ z, HasDerivAt (fun z => F z - 2 * Real.arctan (z / δ)) 0 z := by
    intro z
    have := (hd z).sub (hg z)
    rw [sub_self] at this
    exact this
  have hc := is_const_of_deriv_eq_zero (fun z => (hdiff z).differentiableAt)
    (fun z => (hdiff z).deriv) z 0
  have h0 : F 0 = 0 := by simp [hF]
  simp only [h0, zero_div, Real.arctan_zero, mul_zero, sub_zero] at hc
  linarith

/-! ### Gaussian double integrals -/

/-- the exponent of the bivariate normal characteristic function -/
noncomputable def gq (ρ : ℝ) (u : ℝ × ℝ) : ℝ :=
  Real.exp (-((u.1 ^ 2 + 2 * ρ * (u.1 * u.2) + u.2 ^ 2) / 2))

lemma gq_pos (ρ : ℝ) (u : ℝ × ℝ) : 0 < gq ρ u := Real.exp_pos _

lemma measurable_gq (ρ : ℝ) : Measurable (gq ρ) := by unfold gq; fun_prop

lemma gq_swap (ρ : ℝ) (u : ℝ × ℝ) : gq ρ u.swap = gq ρ u := by
  unfold gq; congr 1; simp only [Prod.fst_swap, Prod.snd_swap]; ring

lemma gq_le {ρ : ℝ} (_hρ : |ρ| < 1) (u : ℝ × ℝ) :
    gq ρ u ≤ Real.exp (-((1 - |ρ|) / 2) * u.1 ^ 2) * Real.exp (-((1 - |ρ|) / 2) * u.2 ^ 2) := by
  unfold gq
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : -(|ρ| * (|u.1| * |u.2|)) ≤ ρ * (u.1 * u.2) := by
    rw [← abs_mul, ← abs_mul]; exact neg_abs_le _
  have h2 : 2 * (|u.1| * |u.2|) ≤ u.1 ^ 2 + u.2 ^ 2 := by
    rw [← sq_abs u.1, ← sq_abs u.2]; nlinarith [sq_nonneg (|u.1| - |u.2|)]
  have h3 := abs_nonneg ρ
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

lemma integrable_gq {ρ : ℝ} (hρ : |ρ| < 1) : Integrable (gq ρ) (volume.prod volume) := by
  have hb : 0 < (1 - |ρ|) / 2 := by linarith
  have h := (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)
  refine h.mono' (measurable_gq ρ).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gq_pos ρ u)]
  exact gq_le hρ u

lemma integrable_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) := by
  have := (integrable_mul_exp_neg_mul_sq hb).norm
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp

lemma integrable_abs_fst_gq {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (fun u : ℝ × ℝ => |u.1| * gq ρ u) (volume.prod volume) := by
  have hb : 0 < (1 - |ρ|) / 2 := by linarith
  have h := (integrable_abs_mul_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)
  refine h.mono' (measurable_fst.abs.mul (measurable_gq ρ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (gq_pos ρ u), mul_assoc]
  gcongr
  exact gq_le hρ u

lemma integral_gq_snd (ρ x : ℝ) :
    ∫ y : ℝ, gq ρ (x, y) = √(2 * Real.pi) * Real.exp (-((1 - ρ ^ 2) / 2) * x ^ 2) := by
  have h1 : ∀ y : ℝ, gq ρ (x, y) =
      Real.exp (-((1 - ρ ^ 2) / 2) * x ^ 2) * Real.exp (-(1 / 2) * (y + ρ * x) ^ 2) := by
    intro y
    unfold gq
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_add_right_eq_self (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)),
    integral_gaussian, mul_comm]
  congr 2
  ring

lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
  linarith

/-- two-dimensional Gaussian integral: this is where `(1 - ρ²)^{-1/2}` comes from -/
lemma integral_gq {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ u, gq ρ u ∂(volume.prod volume) = 2 * Real.pi / √(1 - ρ ^ 2) := by
  have hp := one_sub_sq_pos hρ
  rw [integral_prod _ (integrable_gq hρ)]
  simp_rw [integral_gq_snd]
  rw [integral_const_mul, integral_gaussian]
  have : Real.pi / ((1 - ρ ^ 2) / 2) = 2 * Real.pi / (1 - ρ ^ 2) := by field_simp
  rw [this, Real.sqrt_div (by positivity), ← mul_div_assoc, Real.mul_self_sqrt (by positivity)]

lemma integral_abs_mul_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, |x| * Real.exp (-b * x ^ 2) = 1 / b := by
  have h0 : ∀ x : ℝ, |x| * Real.exp (-b * x ^ 2) = |x| * Real.exp (-b * |x| ^ 2) := by
    intro x; rw [sq_abs]
  simp_rw [h0]
  rw [integral_comp_abs (f := fun x => x * Real.exp (-b * x ^ 2))]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := b) two_pos (by norm_num) hb
  have h1 : ∫ x in Ioi (0:ℝ), x * Real.exp (-b * x ^ 2) =
      ∫ x in Ioi (0:ℝ), x ^ (1:ℝ) * Real.exp (-b * x ^ (2:ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    norm_num
  rw [h1, h]
  norm_num
  rw [Real.rpow_neg_one]
  ring

lemma integral_abs_fst_gq {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ u, |u.1| * gq ρ u ∂(volume.prod volume) = √(2 * Real.pi) * (2 / (1 - ρ ^ 2)) := by
  have hp := one_sub_sq_pos hρ
  rw [integral_prod _ (integrable_abs_fst_gq hρ)]
  simp_rw [integral_const_mul, integral_gq_snd]
  have h1 : ∀ x : ℝ, |x| * (√(2 * Real.pi) * Real.exp (-((1 - ρ ^ 2) / 2) * x ^ 2)) =
      √(2 * Real.pi) * (|x| * Real.exp (-((1 - ρ ^ 2) / 2) * x ^ 2)) := fun x => by ring
  simp_rw [h1]
  rw [integral_const_mul, integral_abs_mul_gaussian (by linarith)]
  congr 1
  field_simp

lemma integrable_abs_snd_gq {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (fun u : ℝ × ℝ => |u.2| * gq ρ u) (volume.prod volume) := by
  have h := (integrable_abs_fst_gq hρ).swap
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp [gq_swap]

lemma integral_abs_snd_gq {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ u, |u.2| * gq ρ u ∂(volume.prod volume) = √(2 * Real.pi) * (2 / (1 - ρ ^ 2)) := by
  rw [← integral_abs_fst_gq hρ, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [gq_swap]

/-- the damping weight -/
noncomputable def damp (δ : ℝ) (u : ℝ × ℝ) : ℝ :=
  Real.exp (-(δ * |u.1|)) * Real.exp (-(δ * |u.2|))

lemma damp_pos (δ : ℝ) (u : ℝ × ℝ) : 0 < damp δ u := by unfold damp; positivity

lemma measurable_damp (δ : ℝ) : Measurable (damp δ) := by unfold damp; fun_prop

lemma integrable_damp {δ : ℝ} (hδ : 0 < δ) : Integrable (damp δ) (volume.prod volume) :=
  (integrable_exp_abs hδ).mul_prod (integrable_exp_abs hδ)

lemma damp_le_one {δ : ℝ} (hδ : 0 < δ) (u : ℝ × ℝ) : damp δ u ≤ 1 := by
  unfold damp
  rw [← Real.exp_add]
  apply Real.exp_le_one_iff.2
  have := abs_nonneg u.1; have := abs_nonneg u.2
  nlinarith [mul_nonneg hδ.le (abs_nonneg u.1), mul_nonneg hδ.le (abs_nonneg u.2)]

lemma one_sub_damp_le (δ : ℝ) (u : ℝ × ℝ) : 1 - damp δ u ≤ δ * |u.1| + δ * |u.2| := by
  unfold damp
  rw [← Real.exp_add]
  have := Real.add_one_le_exp (-(δ * |u.1|) + -(δ * |u.2|))
  linarith

lemma integrable_gq_damp {ρ δ : ℝ} (hρ : |ρ| < 1) (hδ : 0 < δ) :
    Integrable (fun u => gq ρ u * damp δ u) (volume.prod volume) := by
  refine (integrable_gq hρ).mono' ((measurable_gq ρ).mul (measurable_damp δ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gq_pos ρ u), abs_of_pos (damp_pos δ u)]
  exact mul_le_of_le_one_right (gq_pos ρ u).le (damp_le_one hδ u)

/-- damping changes the Gaussian integral by at most a multiple of `δ / (1 - ρ²)` -/
lemma abs_integral_gq_damp_sub {ρ δ : ℝ} (hρ : |ρ| < 1) (hδ : 0 < δ) :
    |∫ u, gq ρ u * damp δ u ∂(volume.prod volume) - 2 * Real.pi / √(1 - ρ ^ 2)| ≤
      δ * (4 * √(2 * Real.pi) / (1 - ρ ^ 2)) := by
  rw [← integral_gq hρ, ← integral_sub (integrable_gq_damp hρ hδ) (integrable_gq hρ)]
  have hb : Integrable (fun u : ℝ × ℝ => δ * (|u.1| * gq ρ u) + δ * (|u.2| * gq ρ u))
      (volume.prod volume) :=
    ((integrable_abs_fst_gq hρ).const_mul δ).add ((integrable_abs_snd_gq hρ).const_mul δ)
  calc |∫ u, (gq ρ u * damp δ u - gq ρ u) ∂(volume.prod volume)|
      ≤ ∫ u, (δ * (|u.1| * gq ρ u) + δ * (|u.2| * gq ρ u)) ∂(volume.prod volume) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun u => ?_)
        have h1 := gq_pos ρ u
        have h2 := damp_le_one hδ u
        have h3 := one_sub_damp_le δ u
        rw [Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
        nlinarith
    _ = _ := by
        rw [integral_add ((integrable_abs_fst_gq hρ).const_mul δ)
          ((integrable_abs_snd_gq hρ).const_mul δ), integral_const_mul, integral_const_mul,
          integral_abs_fst_gq hρ, integral_abs_snd_gq hρ]
        ring

end NoSignal
