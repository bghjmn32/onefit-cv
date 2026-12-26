import CVNet.Unbounded.Refit
/-! # The solution of Stein's equation for Lipschitz test functions -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace CVNet
namespace Stein

/-- Unnormalised Gaussian kernel `e^{-t²/2}`. -/
noncomputable def gk (t : ℝ) : ℝ := Real.exp (-(1 / 2) * t ^ 2)

theorem gk_pos (t : ℝ) : 0 < gk t := Real.exp_pos _
theorem gk_neg (t : ℝ) : gk (-t) = gk t := by unfold gk; rw [neg_sq]
theorem continuous_gk : Continuous gk := by unfold gk; fun_prop
theorem hasDerivAt_gk (t : ℝ) : HasDerivAt gk (-t * gk t) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).exp
  have e : -t * gk t = Real.exp (-(1 / 2) * t ^ 2) * (-(1 / 2) * (((2 : ℕ) : ℝ) * t ^ (2 - 1))) := by
    unfold gk; push_cast; ring
  rw [e]; exact h
theorem integrable_gk : Integrable gk := integrable_exp_neg_mul_sq (by norm_num)
theorem integrable_id_gk : Integrable fun t => t * gk t := integrable_mul_exp_neg_mul_sq (by norm_num)
theorem tendsto_gk : Tendsto gk atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  exact (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).const_mul_atTop_of_neg (by norm_num)

theorem exp_mul_gk (w : ℝ) : Real.exp (1 / 2 * w ^ 2) * gk w = 1 := by
  unfold gk; rw [← Real.exp_add]; simp

theorem tail_one (w : ℝ) : ∫ t in Ioi w, t * gk t = gk w := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := w) (f := fun t => -gk t) (f' := fun t => t * gk t) (m := 0)
    (fun t _ => by have h1 := (hasDerivAt_gk t).neg; rwa [neg_mul, neg_neg] at h1) integrable_id_gk.integrableOn
    (by have h1 := tendsto_gk.neg; rwa [neg_zero] at h1)
  rw [h]; ring

theorem tail_zero_le {w : ℝ} (hw : 0 ≤ w) : (1 + w) * ∫ t in Ioi w, gk t ≤ 2 * gk w := by
  have hd : ∀ t ∈ Ici w, HasDerivAt (fun t => -(2 / (1 + t)) * gk t) (2 * (1 + t + t ^ 2) / (1 + t) ^ 2 * gk t) t := by
    intro t ht
    have h00 : 0 < 1 + t := by have h1 : w ≤ t := ht; linarith
    have h0 : (1 + t) ≠ 0 := h00.ne'
    have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
    have h3 := (((hasDerivAt_const t (2 : ℝ)).div h2 h0).neg).mul (hasDerivAt_gk t)
    convert h3 using 1
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  have hpos : ∀ t ∈ Ioi w, 0 ≤ 2 * (1 + t + t ^ 2) / (1 + t) ^ 2 * gk t := by
    intro t ht
    have h1 : 0 ≤ t := hw.trans (le_of_lt ht)
    have := gk_pos t
    positivity
  have hlim : Tendsto (fun t => -(2 / (1 + t)) * gk t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 / (1 + t)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    have h2 := h1.neg.mul tendsto_gk
    rwa [neg_zero, zero_mul] at h2
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have hle : ∫ t in Ioi w, gk t ≤ ∫ t in Ioi w, 2 * (1 + t + t ^ 2) / (1 + t) ^ 2 * gk t := by
    refine setIntegral_mono_on integrable_gk.integrableOn hint measurableSet_Ioi fun t ht => ?_
    have h0 : 0 < 1 + t := by have h1 : w < t := ht; linarith
    have h1 : 1 ≤ 2 * (1 + t + t ^ 2) / (1 + t) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
    exact le_mul_of_one_le_left (gk_pos t).le h1
  rw [h] at hle
  have h4 : 0 < 1 + w := by linarith
  calc (1 + w) * ∫ t in Ioi w, gk t ≤ (1 + w) * (0 - -(2 / (1 + w)) * gk w) := mul_le_mul_of_nonneg_left hle h4.le
    _ = 2 * gk w := by field_simp; ring

theorem tail_zero_ge (w : ℝ) : w / (1 + w ^ 2) * gk w ≤ ∫ t in Ioi w, gk t := by
  have hd : ∀ t ∈ Ici w, HasDerivAt (fun t => -(t / (1 + t ^ 2)) * gk t) ((1 - 2 / (1 + t ^ 2) ^ 2) * gk t) t := by
    intro t _
    have h0 : (1 + t ^ 2) ≠ 0 := by positivity
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1)) t := (hasDerivAt_pow 2 t).const_add 1
    have h3 := (((hasDerivAt_id t).div h2 h0).neg).mul (hasDerivAt_gk t)
    convert h3 using 1
    · rfl
    · simp only [Pi.neg_apply, Pi.div_apply, id]
      push_cast
      field_simp
      ring
  have hb : ∀ t : ℝ, |1 - 2 / (1 + t ^ 2) ^ 2| ≤ 1 := by
    intro t
    have h1 : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have h2 : 2 / (1 + t ^ 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ h1]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    have h3 : 0 ≤ 2 / (1 + t ^ 2) ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have hint : Integrable fun t => (1 - 2 / (1 + t ^ 2) ^ 2) * gk t := by
    refine integrable_gk.mono' ((by fun_prop : Measurable fun t : ℝ => 1 - 2 / (1 + t ^ 2) ^ 2).mul continuous_gk.measurable).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos t)]
    exact mul_le_of_le_one_left (gk_pos t).le (hb t)
  have hlim : Tendsto (fun t => -(t / (1 + t ^ 2)) * gk t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) tendsto_gk
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos t), abs_neg]
    refine mul_le_of_le_one_left (gk_pos t).le ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2), div_le_one (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.integrableOn hlim
  have hle : ∫ t in Ioi w, (1 - 2 / (1 + t ^ 2) ^ 2) * gk t ≤ ∫ t in Ioi w, gk t := by
    refine setIntegral_mono_on hint.integrableOn integrable_gk.integrableOn measurableSet_Ioi fun t _ => ?_
    exact mul_le_of_le_one_left (gk_pos t).le ((le_abs_self _).trans (hb t))
  rw [h] at hle
  linarith

theorem tail_lin {w : ℝ} (hw : 0 ≤ w) : (1 + w ^ 2) * ∫ t in Ioi w, (t - w) * gk t ≤ gk w := by
  have h1 : ∫ t in Ioi w, (t - w) * gk t = gk w - w * ∫ t in Ioi w, gk t := by
    have h2 : ∀ t, (t - w) * gk t = t * gk t - w * gk t := fun t => by ring
    simp only [h2]
    rw [integral_sub integrable_id_gk.integrableOn (integrable_gk.integrableOn.const_mul w), tail_one, integral_const_mul]
  rw [h1]
  have h3 := mul_le_mul_of_nonneg_left (tail_zero_ge w) hw
  have h4 : 0 < 1 + w ^ 2 := by positivity
  have h5 : (1 + w ^ 2) * (w * (w / (1 + w ^ 2) * gk w)) = w ^ 2 * gk w := by field_simp
  have h6 := mul_le_mul_of_nonneg_left h3 h4.le
  nlinarith

/-- Conditions on the test function: continuous, Lipschitz with constant `ℓ`, within 1 of `c`,
and with average `c` under the Gaussian kernel. -/
structure StH (h : ℝ → ℝ) (c l : ℝ) : Prop where
  cont : Continuous h
  l0 : 0 ≤ l
  lip : ∀ x y, |h x - h y| ≤ l * |x - y|
  near : ∀ t, |h t - c| ≤ 1
  zero : ∫ t, (h t - c) * gk t = 0

/-- `-e^{w²/2} ∫_w^∞ (h - c) e^{-t²/2} dt`. -/
noncomputable def sol (h : ℝ → ℝ) (c w : ℝ) : ℝ := -(Real.exp (1 / 2 * w ^ 2) * ∫ t in Ioi w, (h t - c) * gk t)

namespace StH
variable {h : ℝ → ℝ} {c l : ℝ}

theorem integrable (H : StH h c l) : Integrable fun t => (h t - c) * gk t := by
  refine integrable_gk.mono' ((H.cont.sub continuous_const).mul continuous_gk).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos t)]
  exact mul_le_of_le_one_left (gk_pos t).le (H.near t)

theorem hasDerivAt_sol (H : StH h c l) (w : ℝ) : HasDerivAt (sol h c) (w * sol h c w + (h w - c)) w := by
  have hF := H.integrable
  have hFc : Continuous fun t => (h t - c) * gk t := (H.cont.sub continuous_const).mul continuous_gk
  have h1 : ∀ w, ∫ t in Ioi w, (h t - c) * gk t = (∫ t in Ioi 0, (h t - c) * gk t) - ∫ t in (0 : ℝ)..w, (h t - c) * gk t := by
    intro w
    have h2 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := w) hF.integrableOn hF.integrableOn
    linarith
  have h3 : HasDerivAt (fun w => ∫ t in Ioi w, (h t - c) * gk t) (-((h w - c) * gk w)) w := by
    rw [funext h1]
    have h4 := (hasDerivAt_const w (∫ t in Ioi 0, (h t - c) * gk t)).sub
      (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable (a := 0) (b := w))
        hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt)
    rw [zero_sub] at h4
    exact h4
  have h5 : HasDerivAt (fun w : ℝ => Real.exp (1 / 2 * w ^ 2)) (w * Real.exp (1 / 2 * w ^ 2)) w := by
    have h := ((hasDerivAt_pow 2 w).const_mul (1 / 2 : ℝ)).exp
    have e : w * Real.exp (1 / 2 * w ^ 2) = Real.exp (1 / 2 * w ^ 2) * (1 / 2 * (((2 : ℕ) : ℝ) * w ^ (2 - 1))) := by push_cast; ring
    rw [e]; exact h
  have h6 := (h5.mul h3).neg
  have e : w * sol h c w + (h w - c)
      = -(w * Real.exp (1 / 2 * w ^ 2) * (∫ t in Ioi w, (h t - c) * gk t) + Real.exp (1 / 2 * w ^ 2) * -((h w - c) * gk w)) := by
    have h7 := exp_mul_gk w
    unfold sol
    linear_combination -(h w - c) * h7
  rw [e]; exact h6

theorem sol_le_right (H : StH h c l) {w : ℝ} (hw : 0 ≤ w) : (1 + w) * |sol h c w| ≤ 2 := by
  have h1 : |∫ t in Ioi w, (h t - c) * gk t| ≤ ∫ t in Ioi w, gk t := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le integrable_gk.integrableOn (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gk_pos t)]
    exact mul_le_of_le_one_left (gk_pos t).le (H.near t)
  have hE : 0 < Real.exp (1 / 2 * w ^ 2) := Real.exp_pos _
  unfold sol
  rw [abs_neg, abs_mul, abs_of_pos hE]
  have h4 : 0 ≤ 1 + w := by linarith
  calc (1 + w) * (Real.exp (1 / 2 * w ^ 2) * |∫ t in Ioi w, (h t - c) * gk t|)
      ≤ (1 + w) * (Real.exp (1 / 2 * w ^ 2) * ∫ t in Ioi w, gk t) := by gcongr
    _ = Real.exp (1 / 2 * w ^ 2) * ((1 + w) * ∫ t in Ioi w, gk t) := by ring
    _ ≤ Real.exp (1 / 2 * w ^ 2) * (2 * gk w) := mul_le_mul_of_nonneg_left (tail_zero_le hw) hE.le
    _ = 2 * (Real.exp (1 / 2 * w ^ 2) * gk w) := by ring
    _ = 2 := by rw [exp_mul_gk, mul_one]

theorem deriv_le_right (H : StH h c l) {w : ℝ} (hw : 0 ≤ w) : |w * (w * sol h c w + (h w - c))| ≤ l + 1 := by
  have hE : 0 < Real.exp (1 / 2 * w ^ 2) := Real.exp_pos _
  have hF := H.integrable
  have hi1 : IntegrableOn (fun t => -w ^ 2 * ((h t - c) * gk t) + w * (h w - c) * (t * gk t)) (Ioi w) :=
    (hF.integrableOn.const_mul _).add (integrable_id_gk.integrableOn.const_mul _)
  have h1 : w * (w * sol h c w + (h w - c))
      = Real.exp (1 / 2 * w ^ 2) * ∫ t in Ioi w, (-w ^ 2 * ((h t - c) * gk t) + w * (h w - c) * (t * gk t)) := by
    rw [integral_add (hF.integrableOn.const_mul _) (integrable_id_gk.integrableOn.const_mul _), integral_const_mul, integral_const_mul, tail_one]
    have h7 := exp_mul_gk w
    unfold sol
    linear_combination -(w * (h w - c)) * h7
  have hi2 : IntegrableOn (fun t => (t - w) * gk t) (Ioi w) := by
    have h2 : (fun t => (t - w) * gk t) = fun t => t * gk t - w * gk t := by funext t; ring
    rw [h2]; exact integrable_id_gk.integrableOn.sub (integrable_gk.integrableOn.const_mul w)
  have h2 : |∫ t in Ioi w, (-w ^ 2 * ((h t - c) * gk t) + w * (h w - c) * (t * gk t))| ≤ ∫ t in Ioi w, (w ^ 2 * l + w) * ((t - w) * gk t) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi2.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_))
    have ht' : 0 < t - w := by have h3 : w < t := ht; linarith
    have e : -w ^ 2 * ((h t - c) * gk t) + w * (h w - c) * (t * gk t) = (w ^ 2 * (h w - h t) + w * (t - w) * (h w - c)) * gk t := by ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (gk_pos t), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (gk_pos t).le
    refine (abs_add_le _ _).trans ?_
    have h4 : |w ^ 2 * (h w - h t)| ≤ w ^ 2 * (l * (t - w)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
      have h5 := H.lip w t
      rwa [abs_sub_comm w t, abs_of_pos ht'] at h5
    have h5 : |w * (t - w) * (h w - c)| ≤ w * (t - w) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hw ht'.le)]
      exact mul_le_of_le_one_right (mul_nonneg hw ht'.le) (H.near w)
    calc _ ≤ w ^ 2 * (l * (t - w)) + w * (t - w) := add_le_add h4 h5
      _ = _ := by ring
  rw [h1, abs_mul, abs_of_pos hE]
  rw [integral_const_mul] at h2
  have hl := H.l0
  have h3 : (w ^ 2 * l + w) * ∫ t in Ioi w, (t - w) * gk t ≤ (l + 1) * gk w := by
    have hS0 : 0 ≤ ∫ t in Ioi w, (t - w) * gk t := setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have h3 : w < t := ht
      exact mul_nonneg (by linarith) (gk_pos t).le
    have h4 : w ^ 2 * l + w ≤ (l + 1) * (1 + w ^ 2) := by nlinarith [sq_nonneg (w - 1), sq_nonneg w]
    calc _ ≤ (l + 1) * (1 + w ^ 2) * ∫ t in Ioi w, (t - w) * gk t := mul_le_mul_of_nonneg_right h4 hS0
      _ = (l + 1) * ((1 + w ^ 2) * ∫ t in Ioi w, (t - w) * gk t) := by ring
      _ ≤ (l + 1) * gk w := mul_le_mul_of_nonneg_left (tail_lin hw) (by linarith)
  calc Real.exp (1 / 2 * w ^ 2) * |∫ t in Ioi w, (-w ^ 2 * ((h t - c) * gk t) + w * (h w - c) * (t * gk t))|
      ≤ Real.exp (1 / 2 * w ^ 2) * ((l + 1) * gk w) := mul_le_mul_of_nonneg_left (h2.trans h3) hE.le
    _ = (l + 1) * (Real.exp (1 / 2 * w ^ 2) * gk w) := by ring
    _ = l + 1 := by rw [exp_mul_gk, mul_one]

theorem refl (H : StH h c l) : StH (fun t => h (-t)) c l where
  cont := H.cont.comp continuous_neg
  l0 := H.l0
  lip x y := by
    have h1 := H.lip (-x) (-y)
    rwa [show -x - -y = -(x - y) by ring, abs_neg] at h1
  near t := H.near (-t)
  zero := by
    have h1 := integral_neg_eq_self (fun t => (h t - c) * gk t) (volume : Measure ℝ)
    simp only [gk_neg] at h1
    rw [h1]; exact H.zero

theorem sol_refl (H : StH h c l) (w : ℝ) : sol h c w = -sol (fun t => h (-t)) c (-w) := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := w) H.integrable.integrableOn H.integrable.integrableOn
  rw [H.zero] at h1
  have h2 := integral_comp_neg_Ioi (-w) (fun t => (h t - c) * gk t)
  simp only [gk_neg, neg_neg] at h2
  unfold sol
  rw [h2, neg_sq]
  linear_combination -(Real.exp (1 / 2 * w ^ 2)) * h1

theorem sol_le (H : StH h c l) (w : ℝ) : (1 + |w|) * |sol h c w| ≤ 2 := by
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]; exact H.sol_le_right hw
  · rw [H.sol_refl w, abs_neg, abs_of_nonpos hw]; exact H.refl.sol_le_right (neg_nonneg.mpr hw)

theorem deriv_le (H : StH h c l) (w : ℝ) : |w * (w * sol h c w + (h w - c))| ≤ l + 1 := by
  rcases le_total 0 w with hw | hw
  · exact H.deriv_le_right hw
  · have h1 := H.refl.deriv_le_right (neg_nonneg.mpr hw)
    rw [H.sol_refl w]
    have e : w * (w * -sol (fun t => h (-t)) c (-w) + (h w - c)) = -(-w * (-w * sol (fun t => h (-t)) c (-w) + (h (- -w) - c))) := by
      rw [neg_neg]; ring
    rw [e, abs_neg]; exact h1

end StH

theorem exists_sol {h : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1) (hL : ∀ x y, |h x - h y| ≤ l * |x - y|) :
    ∃ f f' : ℝ → ℝ, (∀ w, HasDerivAt f (f' w) w) ∧ (∀ w, |f w| ≤ 2) ∧ (∀ w, |f' w| ≤ 3) ∧
      (∀ x y, |f' x - f' y| ≤ (2 * l + 3) * |x - y|) ∧ ∀ w, f' w - w * f w = h w - ∫ t, h t ∂gaussianReal 0 1 := by
  have hcont : Continuous h := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨l, hl⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact hL x y
  set c : ℝ := ∫ t, h t ∂gaussianReal 0 1 with hc
  have hhi : Integrable h (gaussianReal 0 1) := Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact h1 t)
  have hc0 : 0 ≤ c := integral_nonneg h0
  have hc1 : c ≤ 1 := by
    refine (integral_mono hhi (integrable_const 1) h1).trans_eq ?_
    simp
  have hzero : ∫ t, (h t - c) * gk t = 0 := by
    have e1 : ∫ t, (h t - c) ∂gaussianReal 0 1 = 0 := by
      rw [integral_sub hhi (integrable_const c), ← hc]; simp
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at e1
    have e2 : ∀ t, gaussianPDFReal 0 1 t • (h t - c) = (√(2 * Real.pi))⁻¹ * ((h t - c) * gk t) := by
      intro t
      rw [gaussianPDFReal, smul_eq_mul]
      unfold gk
      have e3 : -(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) = -(1 / 2) * t ^ 2 := by push_cast; ring
      rw [e3]; push_cast; ring_nf
    simp only [e2] at e1
    rw [integral_const_mul] at e1
    rcases mul_eq_zero.mp e1 with e4 | e4
    · exact absurd e4 (by positivity)
    · exact e4
  have H : StH h c l := ⟨hcont, hl, hL, fun t => by rw [abs_le]; constructor <;> linarith [h0 t, h1 t], hzero⟩
  have b1 : ∀ w, |sol h c w| ≤ 2 := fun w => by
    have h2 := H.sol_le w
    nlinarith [abs_nonneg w, abs_nonneg (sol h c w), mul_nonneg (abs_nonneg w) (abs_nonneg (sol h c w))]
  have b2 : ∀ w, |w * sol h c w| ≤ 2 := fun w => by
    have h2 := H.sol_le w
    rw [abs_mul]
    nlinarith [abs_nonneg w, abs_nonneg (sol h c w), mul_nonneg (abs_nonneg w) (abs_nonneg (sol h c w))]
  have hq : ∀ w, HasDerivAt (fun w => w * sol h c w) (sol h c w + w * (w * sol h c w + (h w - c))) w := fun w => by
    have h2 := (hasDerivAt_id w).mul (H.hasDerivAt_sol w)
    rw [show sol h c w + w * (w * sol h c w + (h w - c)) = 1 * sol h c w + id w * (w * sol h c w + (h w - c)) by rw [one_mul, id]]
    exact h2
  have hq' : ∀ x y, |x * sol h c x - y * sol h c y| ≤ (l + 3) * |x - y| := fun x y => by
    have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ) (f := fun w => w * sol h c w) (C := l + 3)
      (fun w _ => (hq w).hasDerivWithinAt) (fun w _ => by
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        linarith [b1 w, H.deriv_le w]) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using h2
  refine ⟨sol h c, fun w => w * sol h c w + (h w - c), H.hasDerivAt_sol, b1, fun w => ?_, fun x y => ?_, fun w => by ring⟩
  · refine (abs_add_le _ _).trans ?_
    linarith [b2 w, H.near w]
  · have e : x * sol h c x + (h x - c) - (y * sol h c y + (h y - c)) = (x * sol h c x - y * sol h c y) + (h x - h y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (hq' x y) (hL x y)).trans (le_of_eq (by ring)))

end Stein
end CVNet
