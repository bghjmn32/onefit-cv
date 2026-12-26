import CVNet.Base
/-! # The first four moments of the normal law -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem gauss_moments (v : NNReal) : ∫ t, t ∂gaussianReal 0 v = 0 ∧ ∫ t, t ^ 2 ∂gaussianReal 0 v = v ∧
    ∫ t, t ^ 3 ∂gaussianReal 0 v = 0 ∧ ∫ t, t ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hG : mgf id (gaussianReal 0 v) = fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]; funext t; rw [zero_mul, zero_add]
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; exact Set.mem_univ _
  have key : ∀ n : ℕ, iteratedDeriv n (mgf id (gaussianReal 0 v)) 0 = ∫ t, t ^ n ∂gaussianReal 0 v := fun n => by
    rw [iteratedDeriv_mgf_zero h0 n]; rfl
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) ((v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (v : ℝ) * t ^ 2 / 2) ((v : ℝ) * t) t := by
      have h2 := ((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2
      refine h2.congr_deriv ?_
      push_cast; ring
    exact h1.exp.congr_deriv (mul_comm _ _)
  have hp : ∀ (p : ℝ → ℝ) (p' : ℝ) (t : ℝ), HasDerivAt p p' t →
      HasDerivAt (fun t : ℝ => p t * Real.exp ((v : ℝ) * t ^ 2 / 2)) ((p' + p t * ((v : ℝ) * t)) * Real.exp ((v : ℝ) * t ^ 2 / 2)) t :=
    fun p p' t h => (h.fun_mul (hd t)).congr_deriv (by ring)
  have d1 : deriv (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) = fun t => (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2) :=
    funext fun t => (hd t).deriv
  have d2 : deriv (fun t : ℝ => (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2))
      = fun t => ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * Real.exp ((v : ℝ) * t ^ 2 / 2) := funext fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (v : ℝ) * t) (v : ℝ) t := by simpa using (hasDerivAt_id t).const_mul (v : ℝ)
    rw [(hp _ _ t h1).deriv]; ring
  have d3 : deriv (fun t : ℝ => ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * Real.exp ((v : ℝ) * t ^ 2 / 2))
      = fun t => (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) * Real.exp ((v : ℝ) * t ^ 2 / 2) := funext fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) ((v : ℝ) ^ 2 * (2 * t)) t := by
      refine (((hasDerivAt_pow 2 t).const_mul ((v : ℝ) ^ 2)).const_add (v : ℝ)).congr_deriv ?_
      push_cast; ring
    rw [(hp _ _ t h1).deriv]; ring
  have d4 : deriv (fun t : ℝ => (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) * Real.exp ((v : ℝ) * t ^ 2 / 2))
      = fun t => (3 * (v : ℝ) ^ 2 + 6 * (v : ℝ) ^ 3 * t ^ 2 + (v : ℝ) ^ 4 * t ^ 4) * Real.exp ((v : ℝ) * t ^ 2 / 2) := funext fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) (3 * (v : ℝ) ^ 2 + (v : ℝ) ^ 3 * (3 * t ^ 2)) t := by
      refine (((hasDerivAt_id t).const_mul (3 * (v : ℝ) ^ 2)).fun_add ((hasDerivAt_pow 3 t).const_mul ((v : ℝ) ^ 3))).congr_deriv ?_
      push_cast; ring
    rw [(hp _ _ t h1).deriv]; ring
  have i1 : iteratedDeriv 1 (mgf id (gaussianReal 0 v)) = fun t => (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [iteratedDeriv_one, hG, d1]
  have i2 : iteratedDeriv 2 (mgf id (gaussianReal 0 v)) = fun t => ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, i1, d2]
  have i3 : iteratedDeriv 3 (mgf id (gaussianReal 0 v)) = fun t => (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, i2, d3]
  have i4 : iteratedDeriv 4 (mgf id (gaussianReal 0 v))
      = fun t => (3 * (v : ℝ) ^ 2 + 6 * (v : ℝ) ^ 3 * t ^ 2 + (v : ℝ) ^ 4 * t ^ 4) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, i3, d4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := key 1
    rw [i1] at h
    simp only [pow_one] at h
    rw [← h]; simp
  · rw [← key 2, i2]; simp
  · rw [← key 3, i3]; simp
  · rw [← key 4, i4]; simp

end CVNet
