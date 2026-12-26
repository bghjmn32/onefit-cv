import NetPrice.Scale
import NetPrice.Gs
import Ladder.GaussShift
/-! # Comparison of two normal errors on the line -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

theorem gs_unit : (gs Unit).map (fun x => x ()) = gaussianReal 0 1 := (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq

/-- Rescaling a standard normal. -/
theorem tvLe_scale1 {c : ℝ} (hc : 0 ≤ c) : TVLe ((gaussianReal 0 1).map fun x => c * x) (gaussianReal 0 1) (√2 * |c ^ 2 - 1|) := by
  have h := (NetPrice.tvLe_scale (ι := Unit) (fun _ => c) fun _ => hc).map (f := fun x : Unit → ℝ => x ()) (by fun_prop)
  rw [gs_unit, Measure.map_map (by fun_prop) (by fun_prop)] at h
  have e : (gs Unit).map ((fun x : Unit → ℝ => x ()) ∘ fun x i => c * x i) = (gaussianReal 0 1).map fun x => c * x := by
    rw [← gs_unit, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [e] at h
  refine h.mono (le_of_eq ?_)
  rw [Finset.univ_unique, Finset.sum_singleton, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

/-- Two shifted copies of a scaled normal. -/
theorem tvLe_shift2 {S : ℝ} (hS : 0 < S) (m₁ m₂ : ℝ) :
    TVLe ((gaussianReal 0 1).map fun x => m₁ + S * x) ((gaussianReal 0 1).map fun x => m₂ + S * x) (|m₁ - m₂| / S) := by
  have h := (Ladder.Fresh.tvLe_shift1 ((m₁ - m₂) / S)).map (f := fun x => m₂ + S * x) (by fun_prop)
  have e : gaussianReal ((m₁ - m₂) / S) 1 = (gaussianReal 0 1).map fun x => x + (m₁ - m₂) / S := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [e, Measure.map_map (by fun_prop) (by fun_prop)] at h
  have e2 : ((fun x => m₂ + S * x) ∘ fun x => x + (m₁ - m₂) / S) = fun x => m₁ + S * x := by
    funext x; simp only [Function.comp]; field_simp; ring
  rw [e2, abs_div, abs_of_pos hS] at h
  exact h

/-- **One coordinate.** -/
theorem one_dim {d : ℕ} (V : Fin d → ℝ) (m₁ m₂ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hV : 0 < dot V V) :
    TVLe ((gs (Fin d)).map fun g => m₁ - (√(1 + ρ))⁻¹ * dot g V) ((gaussianReal 0 1).map fun ζ => m₂ + √(dot V V) * ζ)
      (√2 * ρ + |m₁ - m₂| / √(dot V V)) := by
  set S := √(dot V V) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 hV
  have hS2 : S * S = dot V V := Real.mul_self_sqrt hV.le
  set c := (√(1 + ρ))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = (1 + ρ)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt (by positivity)]
  have e1 : (gs (Fin d)).map (fun g => m₁ - c * dot g V) = ((gaussianReal 0 1).map fun x => c * x).map fun x => m₁ + S * x := by
    have h1 := NetPrice.map_dot_one (fun i => -S⁻¹ * V i)
    have h2 : dot (fun i => -S⁻¹ * V i) (fun i => -S⁻¹ * V i) = 1 := by
      rw [NetPrice.dot_smul_left, NetPrice.dot_smul_right, ← hS2]; field_simp
    rw [h2, Real.toNNReal_one] at h1
    have h3 : ((gaussianReal 0 1).map fun x => c * x).map (fun x => m₁ + S * x) = (gaussianReal 0 1).map fun x => m₁ + S * (c * x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [h3, ← h1, Measure.map_map (by fun_prop) (NetPrice.measurable_dot _)]
    congr 1
    funext g
    simp only [Function.comp]
    rw [NetPrice.dot_smul_left, dot_comm V g]
    field_simp
    ring
  rw [e1]
  refine (((tvLe_scale1 hc0).map (f := fun x => m₁ + S * x) (by fun_prop)).trans (tvLe_shift2 hS0 m₁ m₂)).mono ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)) le_rfl
  rw [hc2, abs_le]
  have h1 : (1 + ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : 1 - ρ ≤ (1 + ρ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; nlinarith
  constructor <;> linarith

end Secret
