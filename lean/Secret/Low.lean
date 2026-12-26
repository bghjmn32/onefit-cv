import Secret.Geo
/-! # What a unit of variance on the easy family says about a direction

If the combination `∑_k ⟨P_k, w_k⟩ + …` has variance `N²` on the easy family, then `P_k`, `M_k P_k`
and `⟨u, P_k⟩` are bounded, and hence so is `⟨P_k, g_m⟩` for every block `m`. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Secret

variable {K b d : ℕ}

theorem tensor_nonneg (hK : 0 < (K : ℝ)) (A P : Fin K → Fin d → ℝ) :
    0 ≤ ∑ k, ∑ l, dot (A k) (A l) ^ (K - 1) * dot (P k) (P l) := by
  have h1 : (K : ℝ) * ∑ k, ∑ l, dot (A k) (A l) ^ (K - 1) * dot (P k) (P l)
      = dot (fun q => ∑ k, cT (K := K) false (A k) (P k) q) (fun q => ∑ k, cT (K := K) false (A k) (P k) q) := by
    rw [NetPrice.dot_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [NetPrice.dot_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dot_cT]; simp
  have h2 := dot_self_nonneg (fun q => ∑ k, cT (K := K) false (A k) (P k) q)
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 hK

theorem dot_sum_cV (hard hard' : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (P P' : Fin K → Fin d → ℝ) (η η' : Fin K → ℝ) :
    dot (fun i => ∑ k, cV hard e0 κ x k (P k) (η k) i) (fun i => ∑ k, cV hard' e0 κ x k (P' k) (η' k) i)
      = ∑ k, ∑ l, dot (cV hard e0 κ x k (P k) (η k)) (cV hard' e0 κ x l (P' l) (η' l)) := by
  rw [NetPrice.dot_sum_left]
  exact Finset.sum_congr rfl fun k _ => NetPrice.dot_sum_right _ _ _

/-- Lower bound for the variance on the easy family. -/
theorem var_easy_lower (hK : 2 ≤ K) (hd : 1 ≤ d) {e0 : ℝ} (he : 0 ≤ e0) (he1 : e0 ≤ 1) (κ : ℕ) (x : Pt K b → Raw d) {δ : ℝ}
    (hG : ∀ m p : Fin K, |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ δ) (hδ : K * δ ≤ 1 / 2)
    (P : Fin K → Fin d → ℝ) (η : Fin K → ℝ) (k : Fin K) :
    (2 * ((K : ℝ) - 1))⁻¹ * (e0 * dot (P k) (P k) + ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * dot (mk x k (P k)) (mk x k (P k)) + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * η k ^ 2)
      ≤ d * dot (fun i => ∑ k, cV false e0 κ x k (P k) (η k) i) (fun i => ∑ k, cV false e0 κ x k (P k) (η k) i) := by
  have hd' : (d : ℝ) ≠ 0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                               exact this.ne'
  set c1 := ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 with hc1
  set c2 := ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 with hc2
  have h1 : (d : ℝ) * dot (fun i => ∑ k, cV false e0 κ x k (P k) (η k) i) (fun i => ∑ k, cV false e0 κ x k (P k) (η k) i)
      = (1 - e0) * ∑ k, ∑ l, dot (avec x k) (avec x l) ^ (K - 1) * dot (P k) (P l)
        + (e0 * ∑ k, ∑ l, dot (avec x k) (avec x l) * dot (P k) (P l) + c1 * ∑ k, ∑ l, dot (avec x k) (avec x l) * dot (mk x k (P k)) (mk x l (P l))
          + c2 * ∑ k, ∑ l, dot (avec x k) (avec x l) * dot (fun _ : Fin 1 => η k) (fun _ : Fin 1 => η l)) := by
    rw [dot_sum_cV]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [dot_cV false he he1, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]
    simp only [dot, Finset.univ_unique, Finset.sum_singleton, Bool.false_eq_true, ite_false, add_zero]
    ring
  have t0 := tensor_nonneg (by exact_mod_cast (by omega : 0 < K)) (avec x) P
  have t1 := quad_Q_vec hK x hG hδ P k
  have t2 := quad_Q_vec hK x hG hδ (fun k => mk x k (P k)) k
  have t3 := quad_Q_vec hK x hG hδ (fun k (_ : Fin 1) => η k) k
  have e3 : dot (fun _ : Fin 1 => η k) (fun _ : Fin 1 => η k) = η k ^ 2 := by simp [dot, sq]
  rw [e3] at t3
  have p1 : 0 ≤ c1 := sq_nonneg _
  have p2 : 0 ≤ c2 := sq_nonneg _
  rw [h1]
  have s0 := mul_nonneg (sub_nonneg.2 he1) t0
  have s1 := mul_le_mul_of_nonneg_left t1 he
  have s2 := mul_le_mul_of_nonneg_left t2 p1
  have s3 := mul_le_mul_of_nonneg_left t3 p2
  calc _ = e0 * ((2 * ((K : ℝ) - 1))⁻¹ * dot (P k) (P k)) + c1 * ((2 * ((K : ℝ) - 1))⁻¹ * dot (mk x k (P k)) (mk x k (P k)))
        + c2 * ((2 * ((K : ℝ) - 1))⁻¹ * η k ^ 2) := by ring
    _ ≤ _ := by linarith

/-- Scale facts, with `t = κ^{1/4}`. -/
structure Scale (K b d κ : ℕ) (t : ℝ) : Prop where
  hK : 2 ≤ K
  hb : 1 ≤ b
  ht : 1 ≤ t
  hκ : (κ : ℝ) = t ^ 4
  hd : (d : ℝ) = t ^ 4 * (((K : ℝ) - 1) * b)

namespace Scale
variable {κ : ℕ} {t : ℝ} (S : Scale K b d κ t)
include S

theorem K2 : (2 : ℝ) ≤ K := by exact_mod_cast S.hK
theorem b1 : (1 : ℝ) ≤ b := by exact_mod_cast S.hb
theorem t0 : 0 < t := lt_of_lt_of_le one_pos S.ht
theorem dR : (0 : ℝ) < d := by
  have := S.K2; have := S.b1; have := S.t0
  rw [S.hd]; have : 0 < ((K : ℝ) - 1) := by linarith
  positivity
theorem d1 : 1 ≤ d := by have := S.dR; exact_mod_cast this
theorem neg_pow : ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 = (t ^ 6)⁻¹ := by
  have h := S.t0
  have h0 : t ^ 4 = t ^ (4 : ℝ) := by norm_cast
  rw [S.hκ, h0, ← Real.rpow_mul h.le, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_natCast t 6, ← Real.rpow_neg h.le]
  norm_num
theorem pos_pow : ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = t ^ 6 := by
  have h := S.t0
  have h0 : t ^ 4 = t ^ (4 : ℝ) := by norm_cast
  rw [S.hκ, h0, ← Real.rpow_mul h.le, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_natCast t 6]
  norm_num
/-- `√(b d) ≥ t² b`. -/
theorem sqrt_bd : t ^ 2 * b ≤ √((b : ℝ) * d) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := S.K2; have h2 := S.b1; have h3 := S.t0
  rw [S.hd]
  have : 0 ≤ t ^ 4 * (b : ℝ) ^ 2 * ((K : ℝ) - 2) := by have : 0 ≤ (K : ℝ) - 2 := by linarith
                                                       positivity
  nlinarith
/-- `(θ √(b d))⁻¹ ≤ 2 K t²`. -/
theorem th_inv : (th K b d * √((b : ℝ) * d))⁻¹ ≤ 2 * K * t ^ 2 := by
  have h1 := S.K2; have h2 := S.b1; have h3 := S.t0; have h4 := S.sqrt_bd; have h5 := S.dR
  have h6 : 0 < √((b : ℝ) * d) := lt_of_lt_of_le (by positivity) h4
  unfold th
  rw [mul_inv, inv_inv, ← div_eq_mul_inv, div_le_iff₀ h6]
  have h7 : 1 ≤ t ^ 4 := one_le_pow₀ S.ht
  have h8 : (K : ℝ) * b + d ≤ 2 * K * t ^ 2 * (t ^ 2 * b) := by
    rw [S.hd]
    have e1 : 0 ≤ (K : ℝ) * b * (t ^ 4 - 1) := by have : 0 ≤ t ^ 4 - 1 := by linarith
                                                  positivity
    have e2 : 0 ≤ t ^ 4 * (b : ℝ) := by positivity
    nlinarith
  exact h8.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
/-- `b θ ≤ 1/κ`. -/
theorem bth : (b : ℝ) * th K b d ≤ (t ^ 4)⁻¹ := by
  have h1 := S.K2; have h2 := S.b1; have h3 := S.t0; have h5 := S.dR
  unfold th
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), S.hd]
  have e1 : 0 ≤ (b : ℝ) * t ^ 4 * ((K : ℝ) - 2) := by have : 0 ≤ (K : ℝ) - 2 := by linarith
                                                      positivity
  have e2 : 0 ≤ (K : ℝ) * b := by positivity
  nlinarith
theorem bth0 : 0 ≤ (b : ℝ) * th K b d := by unfold th; positivity
/-- `K b θ ≤ 1`. -/
theorem Kbth : (K : ℝ) * (b * th K b d) ≤ 1 := by
  have h2 := S.b1; have h5 := S.dR; have h1 := S.K2
  unfold th
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith
theorem thd : th K b d * d ≤ 1 := by
  have h2 := S.b1; have h5 := S.dR; have h1 := S.K2
  unfold th
  rw [mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]
  have : 0 ≤ (K : ℝ) * b := by positivity
  linarith
theorem thd0 : 0 ≤ th K b d * d := by unfold th; positivity
/-- `√b ≤ √d / t²`. -/
theorem sqrt_b : √(b : ℝ) ≤ √(d : ℝ) / t ^ 2 := by
  have h1 := S.K2; have h2 := S.b1; have h3 := S.t0
  rw [le_div_iff₀ (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by linarith), S.hd]
  have : 0 ≤ t ^ 4 * (b : ℝ) * ((K : ℝ) - 2) := by have : 0 ≤ (K : ℝ) - 2 := by linarith
                                                   positivity
  nlinarith

end Scale

end Secret
