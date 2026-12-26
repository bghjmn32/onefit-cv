import Secret.CrossFam
/-! # Covariance formula for two different data sets

`dot_cV2` is `dot_cV` with the second fold model trained on a second data set. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

theorem dot_cR2 {e0 : ℝ} (he : 0 ≤ e0) (κ : ℕ) (x x' : Pt K b → Raw d) (k l : Fin K) (p p' : Fin d → ℝ) (η η' : ℝ) :
    dot (cR e0 κ x k p η) (cR e0 κ x' l p' η') = dot (avec x k) (avec x' l) *
      (e0 * dot p p' + ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * dot (mk x k p) (mk x' l p') + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (η * η')) := by
  have h0 : dot (cR e0 κ x k p η) (cR e0 κ x' l p' η')
      = ∑ q : Fin d × Fin d, √e0 * (p q.1 * avec x k q.2) * (√e0 * (p' q.1 * avec x' l q.2))
        + (∑ q : Fin d × Fin d, (κ : ℝ) ^ (-(3 / 4) : ℝ) * (mk x k p q.1 * avec x k q.2) * ((κ : ℝ) ^ (-(3 / 4) : ℝ) * (mk x' l p' q.1 * avec x' l q.2))
          + ∑ i, (κ : ℝ) ^ (3 / 4 : ℝ) * (η * avec x k i) * ((κ : ℝ) ^ (3 / 4 : ℝ) * (η' * avec x' l i))) := by
    unfold dot cR
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ i, (κ : ℝ) ^ (3 / 4 : ℝ) * (η * avec x k i) * ((κ : ℝ) ^ (3 / 4 : ℝ) * (η' * avec x' l i))
      = ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (η * η' * dot (avec x k) (avec x' l)) := by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h0, sum_prod_mul, sum_prod_mul, h1, Real.sq_sqrt he]
  ring

/-- **Covariance formula for two data sets.** -/
theorem dot_cV2 (hard : Bool) {e0 : ℝ} (he : 0 ≤ e0) (he1 : e0 ≤ 1) (κ : ℕ) (x x' : Pt K b → Raw d) (k l : Fin K) (p p' : Fin d → ℝ) (η η' : ℝ) :
    dot (cV hard e0 κ x k p η) (cV hard e0 κ x' l p' η') = (d : ℝ)⁻¹ *
      ((1 - e0) * (dot (avec x k) (avec x' l) ^ (K - 1) * dot p p'
          + if hard then ((K : ℝ) - 1) * (dot (avec x k) (avec x' l) ^ (K - 2) * (dot p (avec x' l) * dot (avec x k) p')) else 0)
        + dot (avec x k) (avec x' l) * (e0 * dot p p' + ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * dot (mk x k p) (mk x' l p')
          + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (η * η'))) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  have h1 : dot (cV hard e0 κ x k p η) (cV hard e0 κ x' l p' η')
      = sc d ^ 2 * ((√(1 - e0) * (√(K : ℝ))⁻¹) ^ 2 * dot (cT (K := K) hard (avec x k) p) (cT hard (avec x' l) p') + dot (cR e0 κ x k p η) (cR e0 κ x' l p' η')) := by
    unfold cV
    rw [NetPrice.dot_smul_left, NetPrice.dot_smul_right, sq, mul_assoc]
    congr 2
    unfold dot
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 : sc d ^ 2 = (d : ℝ)⁻¹ := by unfold sc; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [h1, h2, dot_cT, dot_cR2 he, mul_pow, inv_pow, Real.sq_sqrt hK.le, Real.sq_sqrt (by linarith)]
  congr 2
  field_simp

end Secret
