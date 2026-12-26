import Secret.RawLaw
import Secret.Rep
/-! # Weighted sums of the raw data as families of linear forms, and their second moments -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- Coefficients of `∑_p a_p x_p(j)`. -/
noncomputable def xw (a : Pt K b → ℝ) (j : Fin d) : Ux K b d → ℝ :=
  Sum.elim (fun j' => if j' = j then sc d * ∑ p, a p else 0) fun q => if q.2 = j then a q.1 else 0

/-- Coefficients of `∑_p a_p x'_p(j)`. -/
def yw (a : Pt K b → ℝ) (j : Fin d) : Pt K b × Fin d → ℝ := fun q => if q.2 = j then a q.1 else 0

/-- Covariance of two weighted sums of the first vectors, per coordinate. -/
noncomputable def Gx (d : ℕ) (a c : Pt K b → ℝ) : ℝ := (∑ p, a p) * (∑ p, c p) / d + ∑ p, a p * c p

theorem dot_yw (a : Pt K b → ℝ) (j : Fin d) (y : Pt K b × Fin d → ℝ) : dot (yw a j) y = ∑ p, a p * y (p, j) := by
  unfold dot yw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dot_yw_yw (a c : Pt K b → ℝ) (i j : Fin d) : dot (yw a i) (yw c j) = if i = j then ∑ p, a p * c p else 0 := by
  rw [dot_yw]
  unfold yw
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem dot_xw (a : Pt K b → ℝ) (j : Fin d) (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) :
    dot (xw a j) q.1 = ∑ p, a p * (raw q p).1 j := by
  have h1 : dot (xw a j) q.1 = sc d * (∑ p, a p) * q.1 (Sum.inl j) + ∑ p, a p * q.1 (Sum.inr (p, j)) := by
    unfold dot xw
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact dot_yw a j fun q' => q.1 (Sum.inr q')
  rw [h1]
  unfold raw
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sc_sq (_hd : 1 ≤ d) : sc d * sc d = (d : ℝ)⁻¹ := by
  unfold sc
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]

theorem dot_xw_xw (hd : 1 ≤ d) (a c : Pt K b → ℝ) (i j : Fin d) : dot (xw a i) (xw c j) = if i = j then Gx d a c else 0 := by
  have h1 : dot (xw a i) (xw c j) = (if i = j then sc d * (∑ p, a p) * (sc d * ∑ p, c p) else 0) + dot (yw a i) (yw c j) := by
    unfold dot xw
    rw [Fintype.sum_sum_type]
    congr 1
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, dot_yw_yw]
  split_ifs
  · unfold Gx
    rw [show sc d * (∑ p, a p) * (sc d * ∑ p, c p) = sc d * sc d * ((∑ p, a p) * ∑ p, c p) by ring, sc_sq hd]
    ring
  · ring

theorem lint_sum_sq {ι : Type*} [Fintype ι] (u : Fin d → ι → ℝ) {A : ℝ} (h : ∀ j, dot (u j) (u j) = A) :
    ∫⁻ y, ENNReal.ofReal (∑ j, dot (u j) y ^ 2) ∂gs ι = ENNReal.ofReal (d * A) := by
  have e : ∀ y : ι → ℝ, ENNReal.ofReal (∑ j, dot (u j) y ^ 2) = ∑ j, ENNReal.ofReal (dot (u j) y ^ 2) := fun y =>
    ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _
  simp only [e]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop]
  simp only [lint_sq, h]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by rw [← h j]; exact dot_self_nonneg _]
  simp

/-- A finite sum of nonnegative functions with a common bound on the integrals. -/
theorem lint_sum_le {A J : Type*} [MeasurableSpace A] [Fintype J] (μ : Measure A) {F : J → A → ℝ} (hF : ∀ p, Measurable (F p))
    (h0 : ∀ p a, 0 ≤ F p a) {v : ℝ} (hv : 0 ≤ v) (h : ∀ p, ∫⁻ a, ENNReal.ofReal (F p a) ∂μ ≤ ENNReal.ofReal v) :
    ∫⁻ a, ENNReal.ofReal (∑ p, F p a) ∂μ ≤ ENNReal.ofReal (Fintype.card J * v) := by
  have e : ∀ a, ENNReal.ofReal (∑ p, F p a) = ∑ p, ENNReal.ofReal (F p a) := fun a =>
    ENNReal.ofReal_sum_of_nonneg fun p _ => h0 p a
  simp only [e]
  rw [lintegral_finsetSum _ fun p _ => (hF p).ennreal_ofReal]
  refine (Finset.sum_le_sum fun p _ => h p).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hv]
  simp

theorem lint_cmul {A : Type*} [MeasurableSpace A] (μ : Measure A) {f : A → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ a, ENNReal.ofReal (c * f a) ∂μ = ENNReal.ofReal c * ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  simp only [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul _ hf.ennreal_ofReal

/-- Sizes for the raw-data block. -/
structure Big (K b d κ : ℕ) : Prop where
  hK : 2 ≤ K
  hκ : 1 ≤ κ
  hb : κ ≤ b
  hd : (d : ℝ) = κ * (((K : ℝ) - 1) * b)

namespace Big
variable {κ : ℕ} (S : Big K b d κ)
include S

theorem K2 : (2 : ℝ) ≤ K := by exact_mod_cast S.hK
theorem κ1 : (1 : ℝ) ≤ κ := by exact_mod_cast S.hκ
theorem bκ : (κ : ℝ) ≤ b := by exact_mod_cast S.hb
theorem b1 : (1 : ℝ) ≤ b := S.κ1.trans S.bκ
theorem bd : (κ : ℝ) * b ≤ d := by
  have h1 := S.K2; have h2 := S.κ1; have h3 := S.b1
  rw [S.hd]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
theorem sqd : (κ : ℝ) ^ 2 ≤ d := by
  have h2 := S.κ1; have h3 := S.bκ
  exact le_trans (by nlinarith) S.bd
theorem d1 : (1 : ℝ) ≤ d := by have := S.κ1; exact le_trans (by nlinarith) S.sqd
theorem d1' : 1 ≤ d := by exact_mod_cast S.d1
theorem nd : (κ : ℝ) * (K * b) ≤ 2 * d := by
  have h1 := S.K2; have h2 := S.κ1; have h3 := S.b1
  rw [S.hd, show (2 : ℝ) * (κ * (((K : ℝ) - 1) * b)) = κ * ((2 * ((K : ℝ) - 1)) * b) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)

end Big

end Secret
