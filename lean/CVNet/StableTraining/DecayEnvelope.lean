import CVNet.Base
/-! # Convex training losses with weight decay contract, whatever the number of steps

One linearised step of gradient descent on a convex loss with weight decay `lam` is a symmetric
operator between `0` and `(1 - η lam) I` as soon as the step size resolves the curvature. Products
of such steps decay, and the step sizes weighted by these products sum to at most `1 / lam` by
telescoping. The bound does not involve the number of steps. -/

open Finset

namespace CVNet

section
variable {Θ E : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric operator whose quadratic form lies between `0` and `c ‖v‖²` has norm at most `c`. -/
theorem opNorm_le_of_quadratic_form {T : Θ →L[ℝ] Θ} {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ v w, (inner ℝ (T v) w : ℝ) = inner ℝ v (T w)) (h0 : ∀ v, 0 ≤ (inner ℝ (T v) v : ℝ))
    (h1 : ∀ v, (inner ℝ (T v) v : ℝ) ≤ c * ‖v‖ ^ 2) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  rcases eq_or_ne (T v) 0 with hz | hz
  · rw [hz, norm_zero]; positivity
  have hw : 0 < ‖T v‖ := norm_pos_iff.2 hz
  have key : ∀ r : ℝ, 4 * r * ‖T v‖ ^ 2 ≤ 2 * c * (‖v‖ ^ 2 + r ^ 2 * ‖T v‖ ^ 2) := by
    intro r
    have a1 := h1 (v + r • T v)
    have a2 := h0 (v - r • T v)
    have a3 := h1 (v - r • T v)
    have e1 : (inner ℝ (T (v + r • T v)) (v + r • T v) : ℝ) - inner ℝ (T (v - r • T v)) (v - r • T v)
        = 4 * r * ‖T v‖ ^ 2 := by
      have e2 : (inner ℝ (T (T v)) v : ℝ) = ‖T v‖ ^ 2 := by
        rw [hs, real_inner_self_eq_norm_sq]
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, e2, real_inner_self_eq_norm_sq]
      ring
    have e3 : ‖v + r • T v‖ ^ 2 + ‖v - r • T v‖ ^ 2 = 2 * (‖v‖ ^ 2 + r ^ 2 * ‖T v‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ v (r • T v)
      have e4 : ‖r • T v‖ * ‖r • T v‖ = r ^ 2 * ‖T v‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, ← sq, mul_pow, sq_abs]
      nlinarith
    nlinarith
  have hv := key (‖v‖ / ‖T v‖)
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0, map_zero] at hz; exact absurd rfl hz
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have e5 : 4 * (‖v‖ / ‖T v‖) * ‖T v‖ ^ 2 = 4 * ‖v‖ * ‖T v‖ := by field_simp
  have e6 : (‖v‖ / ‖T v‖) ^ 2 * ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by field_simp
  rw [e5, e6] at hv
  have h7 : ‖v‖ * ‖T v‖ ≤ ‖v‖ * (c * ‖v‖) := by nlinarith
  exact le_of_mul_le_mul_left h7 hvp

variable [CompleteSpace Θ] [CompleteSpace E]

/-- **One linearised step contracts.** `X s` are the readings, `H s` the (weighted) curvatures of the
training losses, symmetric and between `0` and `A`; `∑ ‖X s v‖² ≤ R ‖v‖²`; the step size satisfies
`η (lam + c A R) ≤ 1`, where `c` is the averaging factor of the gradient. -/
theorem norm_decay_step_le {ι : Type*} (S : Finset ι) (X : ι → Θ →L[ℝ] E) (H : ι → E →L[ℝ] E)
    {A R lam η c : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hsym : ∀ s ∈ S, ∀ u v, (inner ℝ (H s u) v : ℝ) = inner ℝ u (H s v))
    (hpos : ∀ s ∈ S, ∀ u, 0 ≤ (inner ℝ (H s u) u : ℝ))
    (hle : ∀ s ∈ S, ∀ u, (inner ℝ (H s u) u : ℝ) ≤ A * ‖u‖ ^ 2)
    (hX : ∀ v, ∑ s ∈ S, ‖X s v‖ ^ 2 ≤ R * ‖v‖ ^ 2) (hstep : η * (lam + c * (A * R)) ≤ 1) :
    ‖(1 - η * lam) • ContinuousLinearMap.id ℝ Θ
      - (η * c) • ∑ s ∈ S, (ContinuousLinearMap.adjoint (X s)).comp ((H s).comp (X s))‖ ≤ 1 - η * lam := by
  set B : Θ →L[ℝ] Θ := ∑ s ∈ S, (ContinuousLinearMap.adjoint (X s)).comp ((H s).comp (X s)) with hB
  have hBv : ∀ v w, (inner ℝ (B v) w : ℝ) = ∑ s ∈ S, inner ℝ (H s (X s v)) (X s w) := by
    intro v w
    rw [hB, sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hBsym : ∀ v w, (inner ℝ (B v) w : ℝ) = inner ℝ v (B w) := by
    intro v w
    rw [hBv, real_inner_comm, hBv]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hsym s hs, real_inner_comm]
  have hB0 : ∀ v, 0 ≤ (inner ℝ (B v) v : ℝ) := fun v => by
    rw [hBv]; exact Finset.sum_nonneg fun s hs => hpos s hs _
  have hB1 : ∀ v, (inner ℝ (B v) v : ℝ) ≤ A * R * ‖v‖ ^ 2 := fun v => by
    rw [hBv]
    refine (Finset.sum_le_sum fun s hs => hle s hs _).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hX v) hA
  have hηc : 0 ≤ η * c := mul_nonneg hη hc
  have hc0 : 0 ≤ 1 - η * lam := by
    have : 0 ≤ η * (c * (A * R)) := by positivity
    nlinarith
  refine opNorm_le_of_quadratic_form hc0 (fun v w => ?_) (fun v => ?_) fun v => ?_
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hBsym]
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 := mul_le_mul_of_nonneg_left (hB1 v) hηc
    have h2 : 0 ≤ (1 - η * (lam + c * (A * R))) * ‖v‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 := mul_nonneg hηc (hB0 v)
    linarith

end

/-- Step size `e` weighted by the decay of the later steps `e < u < t`. -/
noncomputable def decayWeight (η : ℕ → ℝ) (lam : ℝ) (t e : ℕ) : ℝ :=
  η e * ∏ u ∈ Finset.Ico (e + 1) t, (1 - η u * lam)

theorem decayWeight_nonneg {η : ℕ → ℝ} {lam : ℝ} {T t e : ℕ} (hη : ∀ u < T, 0 ≤ η u) (h1 : ∀ u < T, η u * lam ≤ 1)
    (ht : t ≤ T) (he : e < t) : 0 ≤ decayWeight η lam t e := by
  refine mul_nonneg (hη e (by omega)) (Finset.prod_nonneg fun u hu => ?_)
  have := (Finset.mem_Ico.1 hu).2
  linarith [h1 u (by omega)]

theorem decayWeight_succ (η : ℕ → ℝ) (lam : ℝ) {t e : ℕ} (he : e < t) :
    decayWeight η lam (t + 1) e = decayWeight η lam t e * (1 - η t * lam) := by
  unfold decayWeight
  rw [Finset.prod_Ico_succ_top (by omega), mul_assoc]

/-- **Telescoping.** The weighted step sizes sum to at most `1 / lam`, for every number of steps. -/
theorem sum_decayWeight_le {η : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam) {T : ℕ} (h1 : ∀ u < T, η u * lam ≤ 1) :
    ∀ t ≤ T, ∑ e ∈ Finset.range t, decayWeight η lam t e ≤ 1 / lam := by
  intro t
  induction t with
  | zero => intro _; simp; exact hlam.le
  | succ t ih =>
    intro ht
    have h2 := ih (by omega)
    have h3 : 0 ≤ 1 - η t * lam := by linarith [h1 t (by omega)]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun e he => decayWeight_succ η lam (Finset.mem_range.1 he),
      ← Finset.sum_mul]
    have h4 : decayWeight η lam (t + 1) t = η t := by simp [decayWeight]
    rw [h4]
    refine (add_le_add (mul_le_mul_of_nonneg_right h2 h3) le_rfl).trans (le_of_eq ?_)
    field_simp
    ring

end CVNet
