import Secret.NormSup
import Secret.Coef
/-! # Dimension-free tail of the injective norm of a Gaussian tensor -/

open MeasureTheory ProbabilityTheory Finset Metric
open NetPrice (gs dot map_dot_one measurable_dot measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {m d : ℕ}

/-- Exponential moment of a linear functional of a standard normal vector. -/
theorem lintegral_exp_dot {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (dot c y)) ∂gs ι = ENNReal.ofReal (Real.exp (dot c c / 2)) := by
  have h0 : 0 ≤ dot c c := NetPrice.dot_self_nonneg c
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (dot c y)) ∂gs ι
      = ∫⁻ t, ENNReal.ofReal (Real.exp t) ∂(gs ι).map fun y => dot c y := by
    rw [lintegral_map (by fun_prop) (measurable_dot c)]
  have h2 : Integrable (fun t : ℝ => Real.exp t) (gaussianReal 0 (Real.toNNReal (dot c c))) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal (dot c c)) 1
  rw [h1, map_dot_one, ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun t => (Real.exp_pos t).le)]
  congr 1
  have h3 := mgf_gaussianReal (p := gaussianReal 0 (Real.toNNReal (dot c c))) (X := id) (μ := 0) (v := Real.toNNReal (dot c c))
    HasLaw.id 1
  unfold mgf at h3
  simp only [id_eq, one_mul, mul_one, zero_add, one_pow, Real.coe_toNNReal _ h0] at h3
  exact h3

/-- The form with coefficient tensor `Y`. -/
noncomputable def mform (Y : (Fin m → Fin d) → ℝ) : MForm m d :=
  ∑ J, Y J • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap fun s => EuclideanSpace.proj (J s)

theorem mform_apply (Y : (Fin m → Fin d) → ℝ) (v : Slots m d) : mform Y v = dot (ten fun s i => v s i) Y := by
  unfold mform dot ten
  rw [sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul, mul_comm]
  rfl

theorem dot_eq_norm_sq (v : EuclideanSpace ℝ (Fin d)) : dot (fun i => v i) (fun i => v i) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold dot
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; ring

theorem dot_ten_le {v : Slots m d} (hv : v ∈ ball (0 : Slots m d) 2) : dot (ten fun s i => v s i) (ten fun s i => v s i) ≤ 4 ^ m := by
  have h : dot (ten fun s i => v s i) (ten fun s i => v s i) = ∏ s, ‖v s‖ ^ 2 := by
    unfold dot
    rw [sum_ten_mul_ten]
    exact Finset.prod_congr rfl fun s _ => dot_eq_norm_sq (v s)
  rw [h]
  have h2 : ∀ s, ‖v s‖ ≤ 2 := fun s => (norm_le_pi_norm v s).trans (mem_ball_zero_iff.1 hv).le
  calc ∏ s, ‖v s‖ ^ 2 ≤ ∏ _s : Fin m, (4 : ℝ) := Finset.prod_le_prod₀ (fun s _ => by positivity) fun s _ => by
        have := norm_nonneg (v s); nlinarith [h2 s]
    _ = 4 ^ m := by simp

theorem measurable_mform (l : ℝ) : Measurable fun q : ((Fin m → Fin d) → ℝ) × Slots m d => l * mform q.1 q.2 := by
  simp only [mform_apply]
  refine (measurable_dot₂ (Measurable.of_eval fun J => ?_) measurable_fst).const_mul l
  unfold ten
  refine Finset.measurable_fun_prod _ fun s _ => ?_
  have h : Continuous fun v : Slots m d => v s (J s) := by fun_prop
  exact h.measurable.comp measurable_snd

/-- Symmetrised exponential of `l` times the form. -/
noncomputable def ex (l : ℝ) (Y : (Fin m → Fin d) → ℝ) (v : Slots m d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l * mform Y v) + Real.exp (-(l * mform Y v)))

theorem measurable_ex (l : ℝ) : Measurable fun q : ((Fin m → Fin d) → ℝ) × Slots m d => ex l q.1 q.2 := by
  have h := measurable_mform (m := m) (d := d) l
  exact ((Real.measurable_exp.comp h).add (Real.measurable_exp.comp h.neg)).ennreal_ofReal

theorem exp_mform_le (l r : ℝ) (hr : r ^ 2 = l ^ 2) {v : Slots m d} (hv : v ∈ ball (0 : Slots m d) 2) :
    ∫⁻ Y, ENNReal.ofReal (Real.exp (r * mform Y v)) ∂gs (Fin m → Fin d) ≤ ENNReal.ofReal (Real.exp (l ^ 2 * 4 ^ m / 2)) := by
  have h1 : ∀ Y, r * mform Y v = dot (fun J => r * ten (fun s i => v s i) J) Y := fun Y => by
    rw [mform_apply, NetPrice.dot_smul_left]
  simp only [h1]
  rw [lintegral_exp_dot]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [NetPrice.dot_smul_left, NetPrice.dot_smul_right, ← mul_assoc, ← sq, hr]
  have := mul_le_mul_of_nonneg_left (dot_ten_le hv) (sq_nonneg l)
  linarith

theorem ex_int_le (l : ℝ) {v : Slots m d} (hv : v ∈ ball (0 : Slots m d) 2) :
    ∫⁻ Y, ex l Y v ∂gs (Fin m → Fin d) ≤ ENNReal.ofReal (2 * Real.exp (l ^ 2 * 4 ^ m / 2)) := by
  have hm1 : Measurable fun Y : (Fin m → Fin d) → ℝ => l * mform Y v := by
    simp only [mform_apply]
    exact (measurable_dot _).const_mul l
  have e : ∀ Y : (Fin m → Fin d) → ℝ, ex l Y v
      = ENNReal.ofReal (Real.exp (l * mform Y v)) + ENNReal.ofReal (Real.exp (-l * mform Y v)) := fun Y => by
    unfold ex
    rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, neg_mul]
  have hm2 : Measurable fun Y : (Fin m → Fin d) → ℝ => ENNReal.ofReal (Real.exp (l * mform Y v)) :=
    (Real.measurable_exp.comp hm1).ennreal_ofReal
  simp only [e]
  rw [lintegral_add_left hm2]
  refine (add_le_add (exp_mform_le l l rfl hv) (exp_mform_le l (-l) (by ring) hv)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1
  ring

end Secret
