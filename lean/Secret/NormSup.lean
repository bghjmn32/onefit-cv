import Secret.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! # A multilinear form is large on a ball of fixed relative size around a near maximiser

This replaces a covering argument: the supremum of a form is controlled by an exponential
integral over a ball, whose expectation under a Gaussian law is explicit. -/

open MeasureTheory Finset Metric
open scoped ENNReal NNReal

namespace Secret
variable {m d : ℕ}

/-- Arguments of an `m`-linear form on Euclidean space, with the largest of the `m` lengths as norm. -/
abbrev Slots (m d : ℕ) := Fin m → EuclideanSpace ℝ (Fin d)

/-- Continuous `m`-linear forms. -/
abbrev MForm (m d : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) ℝ

/-- Radius of the ball on which a form stays above half its norm. -/
noncomputable def rad (m : ℕ) : ℝ := ((m : ℝ) * 2 ^ (m + 1))⁻¹

theorem rad_pos (hm : 1 ≤ m) : 0 < rad m := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rad; positivity

theorem rad_le (hm : 1 ≤ m) : rad m ≤ 1 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
  exact inv_le_one_of_one_le₀ (by nlinarith)

theorem exists_near_max (f : MForm m d) (hf : 0 < ‖f‖) : ∃ v₀ : Slots m d, ‖v₀‖ ≤ 1 ∧ 3 / 4 * ‖f‖ ≤ |f v₀| := by
  by_contra! hcon
  have h : ‖f‖ ≤ 3 / 4 * ‖f‖ := by
    refine f.opNorm_le_bound (by positivity) fun v => ?_
    by_cases h0 : ∃ s, v s = 0
    · obtain ⟨s, hs⟩ := h0
      rw [f.map_coord_zero s hs, norm_zero]
      positivity
    · push Not at h0
      have h1 := hcon (fun s => ‖v s‖⁻¹ • v s) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 s))])
      rw [f.map_smul_univ, smul_eq_mul, abs_mul, Finset.prod_inv_distrib, abs_inv] at h1
      have hp : 0 < ∏ s, ‖v s‖ := Finset.prod_pos fun s _ => norm_pos_iff.2 (h0 s)
      rw [abs_of_pos hp, inv_mul_lt_iff₀ hp] at h1
      rw [Real.norm_eq_abs]
      linarith
  linarith

theorem large_on_ball (hm : 1 ≤ m) (f : MForm m d) {v₀ v : Slots m d} (h0 : ‖v₀‖ ≤ 1) (h1 : 3 / 4 * ‖f‖ ≤ |f v₀|)
    (hv : ‖v - v₀‖ ≤ rad m) : ‖f‖ / 2 ≤ |f v| := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hv2 : ‖v‖ ≤ 2 := by
    have h2 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (v - v₀) v₀
    linarith [rad_le hm]
  have h2 := f.norm_image_sub_le v v₀
  rw [Fintype.card_fin] at h2
  have h3 : max ‖v‖ ‖v₀‖ ^ (m - 1) ≤ 2 ^ (m - 1) := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hv2 (by linarith)) _
  have h4 : ‖f‖ * m * max ‖v‖ ‖v₀‖ ^ (m - 1) * ‖v - v₀‖ ≤ ‖f‖ * m * 2 ^ (m - 1) * rad m := by
    have := norm_nonneg f
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hv (norm_nonneg _) (by positivity)
  have h5 : ‖f‖ * m * 2 ^ (m - 1) * rad m = ‖f‖ / 4 := by
    unfold rad
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h6 : |f v₀| - |f v| ≤ ‖f v - f v₀‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  linarith

theorem lower_int (hm : 1 ≤ m) (f : MForm m d) {l s : ℝ} (hl : 0 ≤ l) (hs : 0 < s) (hsf : s ≤ ‖f‖) :
    ENNReal.ofReal (Real.exp (l * s / 2)) * (ENNReal.ofReal ((rad m / 2) ^ Module.finrank ℝ (Slots m d)) * volume (ball (0 : Slots m d) 2))
      ≤ ∫⁻ v in ball (0 : Slots m d) 2, ENNReal.ofReal (Real.exp (l * f v) + Real.exp (-(l * f v))) := by
  obtain ⟨v₀, h0, h1⟩ := exists_near_max f (hs.trans_le hsf)
  have hr := rad_pos hm
  rw [← Measure.addHaar_ball_mul_of_pos volume v₀ (half_pos hr) 2, div_mul_cancel₀ _ (two_ne_zero' ℝ), ← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_ball fun v hv => ENNReal.ofReal_le_ofReal ?_).trans
    (lintegral_mono_set (ball_subset_ball' ?_))
  · have h2 : ‖f‖ / 2 ≤ |f v| := large_on_ball hm f h0 h1 (by rw [← dist_eq_norm]; exact (mem_ball.1 hv).le)
    have h3 : l * s / 2 ≤ l * |f v| := by nlinarith
    refine (Real.exp_le_exp.2 h3).trans ?_
    rcases abs_cases (f v) with ⟨h4, _⟩ | ⟨h4, _⟩
    · rw [h4]; linarith [Real.exp_pos (-(l * f v))]
    · rw [h4, mul_neg]; linarith [Real.exp_pos (l * f v)]
  · rw [dist_zero_right]; linarith [rad_le hm]

end Secret
