import CVNet.NormalApprox.CharToCdf
/-! # From a Stein identity to the characteristic function of the standard normal -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace CVNet.NormalApprox

lemma ode_bound {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) {c₁ c₂ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (hb : ∀ t, |h' t + t * h t| ≤ |t| * c₁ + t ^ 2 * c₂) (t : ℝ) :
    |h t - h 0 * Real.exp (-t ^ 2 / 2)| ≤ t ^ 2 * c₁ + |t| ^ 3 * c₂ := by
  have hH : ∀ x, HasDerivAt (fun x => Real.exp (x ^ 2 / 2) * h x)
      (Real.exp (x ^ 2 / 2) * (h' x + x * h x)) x := by
    intro x
    have e1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have h3 := (hasDerivAt_pow 2 x).div_const 2
      have h4 : (((2:ℕ):ℝ) * x ^ (2 - 1)) / 2 = x := by norm_num
      rw [h4] at h3; exact h3
    have h5 := (e1.exp).mul (hd x)
    have h6 : Real.exp (x ^ 2 / 2) * x * h x + Real.exp (x ^ 2 / 2) * h' x
        = Real.exp (x ^ 2 / 2) * (h' x + x * h x) := by ring
    rw [h6] at h5; exact h5
  have hbd : ∀ x ∈ Set.uIcc 0 t, ‖Real.exp (x ^ 2 / 2) * (h' x + x * h x)‖
      ≤ Real.exp (t ^ 2 / 2) * (|t| * c₁ + t ^ 2 * c₂) := by
    intro x hx
    have hxt : |x| ≤ |t| := by
      have h3 := Set.abs_sub_left_of_mem_uIcc hx
      simpa using h3
    have hsq : x ^ 2 ≤ t ^ 2 := sq_le_sq.mpr hxt
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h3 : Real.exp (x ^ 2 / 2) ≤ Real.exp (t ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
    have h4 : |h' x + x * h x| ≤ |t| * c₁ + t ^ 2 * c₂ :=
      (hb x).trans (add_le_add (mul_le_mul_of_nonneg_right hxt h1) (mul_le_mul_of_nonneg_right hsq h2))
    exact mul_le_mul h3 h4 (abs_nonneg _) (Real.exp_pos _).le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hH x).hasDerivWithinAt) hbd (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Real.exp_zero, one_mul] at hmv
  have hE : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hprod : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hEn : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
  have h7 : h t - h 0 * Real.exp (-t ^ 2 / 2)
      = Real.exp (-t ^ 2 / 2) * (Real.exp (t ^ 2 / 2) * h t - h 0) := by
    rw [mul_sub, ← mul_assoc, hprod]; ring
  rw [h7, abs_mul, abs_of_pos hEn]
  calc Real.exp (-t ^ 2 / 2) * |Real.exp (t ^ 2 / 2) * h t - h 0|
      ≤ Real.exp (-t ^ 2 / 2) * (Real.exp (t ^ 2 / 2) * (|t| * c₁ + t ^ 2 * c₂) * |t|) :=
        mul_le_mul_of_nonneg_left hmv hEn.le
    _ = (Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2)) * ((|t| * c₁ + t ^ 2 * c₂) * |t|) := by ring
    _ = |t| ^ 2 * c₁ + t ^ 2 * |t| * c₂ := by rw [hprod]; ring
    _ = t ^ 2 * c₁ + |t| ^ 3 * c₂ := by rw [← sq_abs t]; ring

lemma taylor_lip {φ φ' : ℝ → ℝ} {L : ℝ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hL : ∀ x y, |φ' x - φ' y| ≤ L * |x - y|) (hL0 : 0 ≤ L) (w w' : ℝ) :
    |φ w - φ w' - φ' w * (w - w')| ≤ L * (w - w') ^ 2 := by
  have hH : ∀ x, HasDerivAt (fun x => φ x - φ' w * x) (φ' x - φ' w) x := by
    intro x
    have h1 := (hd x).fun_sub ((hasDerivAt_id' x).const_mul (φ' w))
    rw [mul_one] at h1; exact h1
  have hbd : ∀ x ∈ Set.uIcc w w', ‖φ' x - φ' w‖ ≤ L * |w' - w| := by
    intro x hx
    refine (hL x w).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    exact Set.abs_sub_left_of_mem_uIcc hx
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hH x).hasDerivWithinAt) hbd (convex_uIcc w w') right_mem_uIcc left_mem_uIcc
  simp only [Real.norm_eq_abs] at hmv
  have h1 : φ w - φ w' - φ' w * (w - w') = φ w - φ' w * w - (φ w' - φ' w * w') := by ring
  rw [h1]
  refine hmv.trans (le_of_eq ?_)
  rw [abs_sub_comm w' w, mul_assoc, ← sq, sq_abs]

/-- Stein identity with remainder `r`: `|E W φ(W) - E φ'(W) Λ| ≤ ‖φ''‖ r`. -/
def SteinId {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (W Lam : Ω → ℝ) (r : ℝ) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ x, HasDerivAt φ (φ' x) x) →
    (∀ x y, |φ' x - φ' y| ≤ L * |x - y|) → (∀ x, |φ x| ≤ 1) → (∀ x, |φ' x| ≤ L + 1) →
    |∫ ω, W ω * φ (W ω) ∂μ - ∫ ω, φ' (W ω) * Lam ω ∂μ| ≤ L * r

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma half_bound {W Lam : Ω → ℝ} (hW : Measurable W) {B : ℝ} (hWb : ∀ ω, |W ω| ≤ B)
    (hL : Measurable Lam) {G : ℝ} (hLb : ∀ ω, |Lam ω| ≤ G) {s r e : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hst : SteinId μ W Lam r) (he : ∫ ω, |Lam ω - s ^ 2| ∂μ ≤ e)
    {c d : ℝ → ℝ} (hc : ∀ x, HasDerivAt c (d x) x) (hd : ∀ x, HasDerivAt d (-c x) x)
    (hc1 : ∀ x, |c x| ≤ 1) (hd1 : ∀ x, |d x| ≤ 1) (t : ℝ) :
    |∫ ω, c (t * (W ω / s)) ∂μ - c 0 * Real.exp (-t ^ 2 / 2)| ≤ t ^ 2 * (e / s ^ 2) + |t| ^ 3 * (r / s ^ 3) := by
  have hB : 0 ≤ B := by
    obtain ⟨ω⟩ : Nonempty Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact (IsProbabilityMeasure.ne_zero μ) (Measure.eq_zero_of_isEmpty μ)
    exact (abs_nonneg _).trans (hWb ω)
  have he0 : 0 ≤ e := (integral_nonneg fun _ => abs_nonneg _).trans he
  have hccont : Continuous c := continuous_iff_continuousAt.mpr fun x => (hc x).continuousAt
  have hdcont : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hint : ∀ {f : Ω → ℝ} {D : ℝ}, Measurable f → (∀ ω, |f ω| ≤ D) → Integrable f μ :=
    fun {f D} hf hD => Integrable.of_bound hf.aestronglyMeasurable D (ae_of_all _ hD)
  have hcm : ∀ a : ℝ, Measurable fun ω => c (a * W ω) := fun a =>
    hccont.measurable.comp (hW.const_mul a)
  have hdm : ∀ a : ℝ, Measurable fun ω => d (a * W ω) := fun a =>
    hdcont.measurable.comp (hW.const_mul a)
  have hderiv : ∀ t, HasDerivAt (fun t => ∫ ω, c (t * (W ω / s)) ∂μ)
      (∫ ω, (W ω / s) * d (t * (W ω / s)) ∂μ) t := by
    intro t₀
    have hm1 : ∀ t : ℝ, Measurable fun ω => t * (W ω / s) := fun t => (hW.div_const s).const_mul t
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Set.univ) (bound := fun _ => B / s)
      (F := fun t ω => c (t * (W ω / s))) (F' := fun t ω => (W ω / s) * d (t * (W ω / s)))
      Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun t => (hccont.measurable.comp (hm1 t)).aestronglyMeasurable
    · exact hint (hccont.measurable.comp (hm1 t₀)) (fun ω => hc1 _)
    · exact ((hW.div_const s).mul (hdcont.measurable.comp (hm1 t₀))).aestronglyMeasurable
    · refine ae_of_all _ fun ω t _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hs]
      have h1 : |W ω| / s ≤ B / s := div_le_div_of_nonneg_right (hWb ω) hs.le
      calc |W ω| / s * |d (t * (W ω / s))| ≤ B / s * 1 :=
            mul_le_mul h1 (hd1 _) (abs_nonneg _) (div_nonneg hB hs.le)
        _ = B / s := mul_one _
    · exact integrable_const _
    · refine ae_of_all _ fun ω t _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => t * (W ω / s)) (W ω / s) t := by
        simpa using (hasDerivAt_id t).mul_const (W ω / s)
      have h2 := (hc (t * (W ω / s))).comp t h1
      rw [mul_comm] at h2
      exact h2
  have key : ∀ t, |∫ ω, (W ω / s) * d (t * (W ω / s)) ∂μ + t * ∫ ω, c (t * (W ω / s)) ∂μ|
      ≤ |t| * (e / s ^ 2) + t ^ 2 * (r / s ^ 3) := by
    intro t
    set a : ℝ := t / s with ha
    have hta : ∀ ω, t * (W ω / s) = a * W ω := fun ω => by rw [ha]; ring
    simp_rw [hta]
    have hSt := hst (fun w => d (a * w)) (fun w => -a * c (a * w)) (a ^ 2) (sq_nonneg _) ?_ ?_ (fun x => hd1 _) ?_
    · have e1 : ∫ ω, W ω / s * d (a * W ω) ∂μ = s⁻¹ * ∫ ω, W ω * d (a * W ω) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only; ring
      have hcL : Integrable (fun ω => c (a * W ω) * Lam ω) μ := by
        refine hint (D := 1 * G) ((hcm a).mul hL) fun ω => ?_
        rw [abs_mul]
        exact mul_le_mul (hc1 _) (hLb ω) (abs_nonneg _) zero_le_one
      have hci : Integrable (fun ω => c (a * W ω)) μ := hint (hcm a) fun ω => hc1 _
      have hLi : Integrable Lam μ := hint hL hLb
      have e2 : ∫ ω, -a * c (a * W ω) * Lam ω ∂μ = -a * ∫ ω, c (a * W ω) * Lam ω ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only; ring
      have e3 : ∫ ω, c (a * W ω) * (Lam ω - s ^ 2) ∂μ
          = ∫ ω, c (a * W ω) * Lam ω ∂μ - s ^ 2 * ∫ ω, c (a * W ω) ∂μ := by
        rw [← integral_const_mul, ← integral_sub hcL (hci.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only; ring
      have e4 : |∫ ω, c (a * W ω) * (Lam ω - s ^ 2) ∂μ| ≤ e := by
        refine (abs_integral_le_integral_abs).trans (le_trans ?_ he)
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
          ((hLi.sub (integrable_const _)).abs) (ae_of_all _ fun ω => ?_)
        simp only [abs_mul]
        calc |c (a * W ω)| * |Lam ω - s ^ 2| ≤ 1 * |Lam ω - s ^ 2| :=
              mul_le_mul_of_nonneg_right (hc1 _) (abs_nonneg _)
          _ = _ := one_mul _
      rw [e2] at hSt
      rw [e1]
      set I1 := ∫ ω, W ω * d (a * W ω) ∂μ
      set I2 := ∫ ω, c (a * W ω) * Lam ω ∂μ
      set I3 := ∫ ω, c (a * W ω) ∂μ
      set I4 := ∫ ω, c (a * W ω) * (Lam ω - s ^ 2) ∂μ
      have hs2 : s ≠ 0 := hs.ne'
      have h5 : s⁻¹ * I1 + t * I3 = -(t / s ^ 2) * I4 + s⁻¹ * (I1 - -a * I2) := by
        rw [e3, ha]; field_simp; ring
      rw [h5]
      calc |-(t / s ^ 2) * I4 + s⁻¹ * (I1 - -a * I2)|
          ≤ |-(t / s ^ 2) * I4| + |s⁻¹ * (I1 - -a * I2)| := abs_add_le _ _
        _ = |t| / s ^ 2 * |I4| + s⁻¹ * |I1 - -a * I2| := by
            rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (pow_pos hs 2), abs_of_pos (inv_pos.mpr hs)]
        _ ≤ |t| / s ^ 2 * e + s⁻¹ * (a ^ 2 * r) := by
            refine add_le_add (mul_le_mul_of_nonneg_left e4 (by positivity))
              (mul_le_mul_of_nonneg_left hSt (inv_pos.mpr hs).le)
        _ = |t| * (e / s ^ 2) + t ^ 2 * (r / s ^ 3) := by
            rw [ha]; field_simp
    · intro x
      have h1 : HasDerivAt (fun w : ℝ => a * w) a x := by simpa using (hasDerivAt_id x).const_mul a
      have h2 := (hd (a * x)).comp x h1
      have h3 : -c (a * x) * a = -a * c (a * x) := by ring
      rw [h3] at h2; exact h2
    · intro x y
      have hlip : |c (a * x) - c (a * y)| ≤ |a * x - a * y| := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1)
          (fun x _ => (hc x).hasDerivWithinAt) (fun x _ => hd1 x) convex_univ
          (Set.mem_univ (a * y)) (Set.mem_univ (a * x))
        simpa using hmv
      have h1 : -a * c (a * x) - -a * c (a * y) = -a * (c (a * x) - c (a * y)) := by ring
      rw [h1, abs_mul, abs_neg]
      calc |a| * |c (a * x) - c (a * y)| ≤ |a| * |a * x - a * y| :=
            mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
        _ = a ^ 2 * |x - y| := by rw [← mul_sub, abs_mul, ← mul_assoc, ← sq, sq_abs]
    · intro x
      rw [abs_mul, abs_neg]
      have h1 : |a| * |c (a * x)| ≤ |a| * 1 := mul_le_mul_of_nonneg_left (hc1 _) (abs_nonneg _)
      have h2 : |a| ≤ a ^ 2 + 1 := by
        rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1), abs_nonneg a]
      linarith
  have hfin := ode_bound hderiv (c₁ := e / s ^ 2) (c₂ := r / s ^ 3) (by positivity) (by positivity) key t
  simpa using hfin

theorem charFun_bound {W Lam : Ω → ℝ} (hW : Measurable W) {B : ℝ} (hWb : ∀ ω, |W ω| ≤ B)
    (hL : Measurable Lam) {G : ℝ} (hLb : ∀ ω, |Lam ω| ≤ G) {s r e : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hst : SteinId μ W Lam r) (he : ∫ ω, |Lam ω - s ^ 2| ∂μ ≤ e) (t : ℝ) :
    ‖charFun (μ.map (fun ω => W ω / s)) t - charFun (gaussianReal 0 1) t‖
      ≤ 2 * (t ^ 2 * (e / s ^ 2) + |t| ^ 3 * (r / s ^ 3)) := by
  have hint : ∀ {f : Ω → ℝ} {D : ℝ}, Measurable f → (∀ ω, |f ω| ≤ D) → Integrable f μ :=
    fun {f D} hf hD => Integrable.of_bound hf.aestronglyMeasurable D (ae_of_all _ hD)
  have hm1 : Measurable fun ω => t * (W ω / s) := (hW.div_const s).const_mul t
  have hC := half_bound μ hW hWb hL hLb hs hr hst he (c := Real.cos) (d := fun x => -Real.sin x)
    Real.hasDerivAt_cos (fun x => (Real.hasDerivAt_sin x).neg) Real.abs_cos_le_one
    (fun x => by rw [abs_neg]; exact Real.abs_sin_le_one x) t
  have hS := half_bound μ hW hWb hL hLb hs hr hst he (c := Real.sin) (d := Real.cos)
    Real.hasDerivAt_sin Real.hasDerivAt_cos Real.abs_sin_le_one Real.abs_cos_le_one t
  rw [Real.cos_zero, one_mul] at hC
  rw [Real.sin_zero, zero_mul, sub_zero] at hS
  have hcf : charFun (μ.map (fun ω => W ω / s)) t
      = ((∫ ω, Real.cos (t * (W ω / s)) ∂μ : ℝ) : ℂ) + ((∫ ω, Real.sin (t * (W ω / s)) ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [charFun_apply_real, integral_map (hW.div_const s).aemeasurable (by fun_prop)]
    have h1 : ∀ ω, Complex.exp (↑t * ↑(W ω / s) * Complex.I)
        = ((Real.cos (t * (W ω / s)) : ℝ) : ℂ) + ((Real.sin (t * (W ω / s)) : ℝ) : ℂ) * Complex.I := by
      intro ω
      rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp_rw [h1]
    rw [integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
    · exact (hint (Real.measurable_cos.comp hm1) (fun ω => Real.abs_cos_le_one _)).ofReal
    · exact ((hint (Real.measurable_sin.comp hm1) (fun ω => Real.abs_sin_le_one _)).ofReal).mul_const _
  have hg : charFun (gaussianReal 0 1) t = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    ring
  rw [hcf, hg]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im, Complex.add_im,
    Complex.mul_im, zero_add, sub_zero]
  linarith

end

end CVNet.NormalApprox
