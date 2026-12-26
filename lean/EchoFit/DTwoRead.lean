import CVNet.StableTraining.TwoLayerNetworkInterval
import EchoFit.Defs
/-! # Single readouts of a two-layer network in dimension of order `√n`

The squared operator norm of every single readout is at most of order `√n` outside an event of probability `O(n⁻⁸)`, when the
features are sub-Gaussian and their dimension is at most `C₀ √n`. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace EchoFit

namespace BlkD

/-- Tail of the norm of sub-Gaussian features. -/
theorem prob_norm_sq_gt_le {d : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (Smp d)} [IsProbabilityMeasure P] (hP : SubG C₁ P)
    (s : ℝ) : P.real {z | s < ‖z.1‖ ^ 2} ≤ 2 * 5 ^ d * Real.exp (-(s / (4 * C₁ ^ 2))) := by
  obtain ⟨hi, hle⟩ := feat_op_exp (K := 1) (b := 1) hP
  have hm : MeasurableSet {z : Smp d | s < ‖z.1‖ ^ 2} :=
    measurableSet_lt measurable_const ((measurable_fst.norm).pow_const 2)
  have hmp := measurePreserving_eval (fun _ : Pt 1 1 => P) ((0, 0) : Pt 1 1)
  have e1 : P.real {z | s < ‖z.1‖ ^ 2} = (sampleLaw 1 1 P).real {x | s < ‖(x (0, 0)).1‖ ^ 2} := by
    rw [measureReal_def, ← hmp.measure_preimage hm.nullMeasurableSet]; rfl
  rw [e1]
  have hsub : {x : Pt 1 1 → Smp d | s < ‖(x (0, 0)).1‖ ^ 2}
      ⊆ {x | Real.exp (s / (4 * C₁ ^ 2)) ≤ Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))} := by
    intro x hx
    have hx' : s < ‖(x (0, 0)).1‖ ^ 2 := hx
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    refine hx'.le.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have h1 := stack_le (feat_dot d) x (x (0, 0)).1
    have h2 : ‖(x (0, 0)).1‖ ^ 2 ≤ √(∑ p, ‖feat_dot d (x p) (x (0, 0)).1‖ ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun p => ‖feat_dot d (x p) (x (0, 0)).1‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (0, 0)))
      rw [feat_dot_apply, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
    rcases (norm_nonneg (x (0, 0)).1).eq_or_lt with h0 | h0
    · rw [← h0]; exact feat_op_nonneg x
    · refine le_of_mul_le_mul_right ?_ h0
      calc ‖(x (0, 0)).1‖ * ‖(x (0, 0)).1‖ = ‖(x (0, 0)).1‖ ^ 2 := (sq _).symm
        _ ≤ _ := h2.trans h1
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw 1 1 P)
    (f := fun x : Pt 1 1 → Smp d => Real.exp (feat_op x ^ 2 / (4 * C₁ ^ 2))) (ae_of_all _ fun x => (Real.exp_pos _).le) hi
    (Real.exp (s / (4 * C₁ ^ 2)))
  refine (measureReal_mono hsub).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine hmk.trans (hle.trans (le_of_eq ?_))
  norm_num; ring

/-- The readout of the two-layer network at one sample. -/
theorem norm_twoRead_sq_le {d m : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ^ 2 ≤ R) :
    ‖twoRead d m x‖ ^ 2 ≤ R := by
  have h : ‖twoRead d m x‖ ≤ √R := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun θ => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_twoRead, mul_pow, Real.sq_sqrt (by linarith), norm_sq_twoPar, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    · exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR
  calc ‖twoRead d m x‖ ^ 2 ≤ √R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = R := Real.sq_sqrt (by linarith)

/-- In dimension at most `C₀ √n` all single readouts have squared norm of order `√n`, outside an event of probability `O(n⁻⁸)`. -/
theorem prob_twoRead_gt_le {d K b : ℕ} {C₀ C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (Smp d)} [IsProbabilityMeasure P]
    (hP : SubG C₁ P) (hn : 1 ≤ (K : ℝ) * b) (hd : (d : ℝ) ≤ C₀ * √((K : ℝ) * b)) (m : ℕ) :
    (sampleLaw K b P).real {x | ¬ ∀ p, ‖twoRead d m (x p).1‖ ^ 2 ≤ max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1)) * √((K : ℝ) * b)}
      ≤ 2 * (Nat.factorial 18 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  set n : ℝ := (K : ℝ) * b with hnd
  set y := √n with hy
  have hy1 : 1 ≤ y := Real.one_le_sqrt.2 hn
  have hy2 : y ^ 2 = n := Real.sq_sqrt (by linarith)
  set s : ℝ := 4 * C₁ ^ 2 * (2 * C₀ + 1) * y with hs
  have hsub : {x : Pt K b → Smp d | ¬ ∀ p, ‖twoRead d m (x p).1‖ ^ 2 ≤ max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1)) * y}
      ⊆ ⋃ p ∈ (univ : Finset (Pt K b)), {x | s < ‖(x p).1‖ ^ 2} := by
    intro x hx
    by_contra h
    refine hx fun p => ?_
    have h1 : ‖(x p).1‖ ^ 2 ≤ s := by
      by_contra h2
      exact h (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ p)) (not_le.1 h2))
    refine norm_twoRead_sq_le _ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hy1) (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hone : ∀ p : Pt K b, (sampleLaw K b P).real {x | s < ‖(x p).1‖ ^ 2} ≤ 2 * Real.exp (-y) := by
    intro p
    have hm : MeasurableSet {z : Smp d | s < ‖z.1‖ ^ 2} :=
      measurableSet_lt measurable_const ((measurable_fst.norm).pow_const 2)
    have hmp := measurePreserving_eval (fun _ : Pt K b => P) p
    have e1 : (sampleLaw K b P).real {x | s < ‖(x p).1‖ ^ 2} = P.real {z | s < ‖z.1‖ ^ 2} := by
      rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hm.nullMeasurableSet]; rfl
    rw [e1]
    refine (prob_norm_sq_gt_le hC₁ hP s).trans ?_
    have h5 : (5 : ℝ) ^ d ≤ Real.exp (2 * C₀ * y) := by
      have h1 := Real.exp_one_gt_d9
      have h2 : (5 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [this]; nlinarith
      calc (5 : ℝ) ^ d ≤ Real.exp 2 ^ d := pow_le_pow_left₀ (by norm_num) h2 d
        _ = Real.exp (2 * d) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have e2 : s / (4 * C₁ ^ 2) = 2 * C₀ * y + y := by rw [hs]; field_simp
    rw [e2]
    calc 2 * 5 ^ d * Real.exp (-(2 * C₀ * y + y)) ≤ 2 * Real.exp (2 * C₀ * y) * Real.exp (-(2 * C₀ * y + y)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 2 * Real.exp (-y) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun p _ => hone p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← hnd]
  have h8 := Real.pow_div_factorial_le_exp y (by linarith) 18
  rw [div_le_iff₀ (by positivity)] at h8
  have h9 : y ^ 18 = n ^ 9 := by rw [← hy2]; ring
  rw [h9] at h8
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have hexp := Real.exp_pos y
  calc n * (2 * (Real.exp y)⁻¹) * n ^ 8 = 2 * (n ^ 9 * (Real.exp y)⁻¹) := by ring
    _ ≤ 2 * (Real.exp y * (Nat.factorial 18 : ℝ) * (Real.exp y)⁻¹) := by gcongr
    _ = _ := by field_simp

end BlkD

end EchoFit
