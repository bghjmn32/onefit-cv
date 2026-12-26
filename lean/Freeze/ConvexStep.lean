import Freeze.ConstantStep
/-! # Convex smooth losses with a ridge penalty

Mini-batch gradient descent with a fixed step size `η` on `|batch|⁻¹ ∑ f_i(θ) + (ν / 2) ‖θ‖²`, where the losses `f_i`
of single examples are convex, their gradients are Lipschitz with constant `β`, and `η / (1 - η ν) ≤ 2 / β`. Every
step, also with one example masked, contracts distances by the factor `1 - η ν` and maps the ball of radius `G₀ / ν`
into itself. The bound for `C_n` is then `(4 K / n) (Λ G₀ / ν)²`: batch size, step size and number of steps drop out. -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze
universe u v

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E} {β : ℝ}

/-- The derivative along a line. -/
theorem hasDerivAt_line (hg : ∀ θ, HasGradientAt f (g θ) θ) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (⟪g (x + t • v), v⟫) t := by
  have h1 := (hg (x + t • v)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have h3 := h1.comp_hasDerivAt t h2
  exact h3.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])

/-- A convex differentiable function lies above its tangents. -/
theorem tangent_le (hf : ConvexOn ℝ Set.univ f) (hg : ∀ θ, HasGradientAt f (g θ) θ) (x y : E) :
    f x + ⟪g x, y - x⟫ ≤ f y := by
  have h1 : ConvexOn ℝ Set.univ fun t : ℝ => f (x + t • (y - x)) := by
    refine ⟨convex_univ, fun s _ t _ a c ha hc hac => ?_⟩
    have h2 := hf.2 (Set.mem_univ (x + s • (y - x))) (Set.mem_univ (x + t • (y - x))) ha hc hac
    have e : x + (a • s + c • t) • (y - x) = a • (x + s • (y - x)) + c • (x + t • (y - x)) := by
      obtain rfl : a = 1 - c := by linarith
      simp only [smul_eq_mul]; module
    show f (x + (a • s + c • t) • (y - x)) ≤ _
    rw [e]; exact h2
  have h3 := h1.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_lt_one
    (hasDerivAt_line hg x (y - x) 0)
  simp only [slope, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, inv_one, vsub_eq_sub] at h3
  linarith

/-- The upper bound for a function whose gradient is Lipschitz. -/
theorem descent (hg : ∀ θ, HasGradientAt f (g θ) θ) (hl : ∀ θ θ', ‖g θ - g θ'‖ ≤ β * ‖θ - θ'‖) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + β / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x with hv
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v) - t * ⟪g x, v⟫ - β / 2 * ‖v‖ ^ 2 * t ^ 2)
      (⟪g (x + t • v), v⟫ - ⟪g x, v⟫ - β / 2 * ‖v‖ ^ 2 * (2 * t)) t := by
    intro t
    have h1 := ((hasDerivAt_line hg x v t).sub ((hasDerivAt_id t).mul_const ⟪g x, v⟫)).sub
      (((hasDerivAt_pow 2 t)).const_mul (β / 2 * ‖v‖ ^ 2))
    exact h1.congr_deriv (by simp)
  have h1 : AntitoneOn (fun t : ℝ => f (x + t • v) - t * ⟪g x, v⟫ - β / 2 * ‖v‖ ^ 2 * t ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv, ← inner_sub_left]
    have h2 := real_inner_le_norm (g (x + t • v) - g x) v
    have h3 := hl (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
    nlinarith
  have h2 := h1 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow, mul_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at h2
  have e : x + v = y := by rw [hv]; abel
  rw [e] at h2
  linarith

/-- **The gradient of a convex function with `β`-Lipschitz gradient is co-coercive** (Baillon and Haddad). -/
theorem cocoercive (hβ : 0 < β) (hf : ConvexOn ℝ Set.univ f) (hg : ∀ θ, HasGradientAt f (g θ) θ)
    (hl : ∀ θ θ', ‖g θ - g θ'‖ ≤ β * ‖θ - θ'‖) (x y : E) : ‖g x - g y‖ ^ 2 ≤ β * ⟪g x - g y, x - y⟫ := by
  have key : ∀ x y : E, f x + ⟪g x, y - x⟫ + 1 / (2 * β) * ‖g y - g x‖ ^ 2 ≤ f y := by
    intro x y
    set z := y - β⁻¹ • (g y - g x) with hz
    have h1 := descent hg hl y z
    have h2 := tangent_le hf hg x z
    have e1 : z - y = -(β⁻¹ • (g y - g x)) := by rw [hz]; abel
    have e2 : z - x = (y - x) - β⁻¹ • (g y - g x) := by rw [hz]; abel
    rw [e1, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)] at h1
    rw [e2, inner_sub_right, real_inner_smul_right] at h2
    have e3 : ⟪g y, g y - g x⟫ - ⟪g x, g y - g x⟫ = ‖g y - g x‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have e4 : β / 2 * (β⁻¹ * ‖g y - g x‖) ^ 2 = 1 / (2 * β) * ‖g y - g x‖ ^ 2 := by field_simp
    have e5 : β⁻¹ * ⟪g y, g y - g x⟫ - β⁻¹ * ⟪g x, g y - g x⟫ = 2 * (1 / (2 * β) * ‖g y - g x‖ ^ 2) := by
      rw [← mul_sub, e3]; field_simp
    rw [e4] at h1
    linarith
  have h1 := key x y
  have h2 := key y x
  have e1 : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
    rw [inner_sub_left, ← neg_sub x y, inner_neg_right]; ring
  have e2 : ‖g y - g x‖ = ‖g x - g y‖ := norm_sub_rev _ _
  rw [e2] at h1
  have h3 : 1 / β * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫ := by
    have : 1 / β * ‖g x - g y‖ ^ 2 = 1 / (2 * β) * ‖g x - g y‖ ^ 2 + 1 / (2 * β) * ‖g x - g y‖ ^ 2 := by field_simp; ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hβ.le
  rwa [← mul_assoc, mul_one_div_cancel hβ.ne', one_mul] at h4

end Smooth

section Step
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The average, with denominator `m`, of at most `m` co-coercive maps is co-coercive. -/
theorem cocoercive_mean {β : ℝ} (G : ι → E → E)
    (hG : ∀ i x y, ‖G i x - G i y‖ ^ 2 ≤ β * ⟪G i x - G i y, x - y⟫) (S : Finset ι) {m : ℕ} (hS : S.card ≤ m) (x y : E) :
    ‖(m : ℝ)⁻¹ • ∑ i ∈ S, G i x - (m : ℝ)⁻¹ • ∑ i ∈ S, G i y‖ ^ 2
      ≤ β * ⟪(m : ℝ)⁻¹ • ∑ i ∈ S, G i x - (m : ℝ)⁻¹ • ∑ i ∈ S, G i y, x - y⟫ := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, mul_pow, real_inner_smul_left, sum_inner, Real.norm_eq_abs, sq_abs]
  have h1 : ‖∑ i ∈ S, (G i x - G i y)‖ ^ 2 ≤ m * ∑ i ∈ S, ‖G i x - G i y‖ ^ 2 := by
    have h2 : ‖∑ i ∈ S, (G i x - G i y)‖ ≤ ∑ i ∈ S, ‖G i x - G i y‖ := norm_sum_le _ _
    have h3 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => ‖G i x - G i y‖)
    have h4 : (S.card : ℝ) ≤ m := by exact_mod_cast hS
    calc _ ≤ (∑ i ∈ S, ‖G i x - G i y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h5 : ∑ i ∈ S, ‖G i x - G i y‖ ^ 2 ≤ β * ∑ i ∈ S, ⟪G i x - G i y, x - y⟫ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hG i x y
  calc (m : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ S, (G i x - G i y)‖ ^ 2 ≤ (m : ℝ)⁻¹ ^ 2 * (m * (β * ∑ i ∈ S, ⟪G i x - G i y, x - y⟫)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h5 hm0.le)) (by positivity)
    _ = _ := by field_simp

/-- One step of gradient descent with a ridge penalty contracts distances by the factor `1 - η ν`. -/
theorem ridge_contracts {β η ν : ℝ} (hη : 0 ≤ η) (hην : η * ν < 1) (hstep : η * β ≤ 2 * (1 - η * ν))
    {h : E → E} (hh : ∀ x y, ‖h x - h y‖ ^ 2 ≤ β * ⟪h x - h y, x - y⟫) (hmono : ∀ x y, 0 ≤ ⟪h x - h y, x - y⟫) (x y : E) :
    ‖((1 - η * ν) • x - η • h x) - ((1 - η * ν) • y - η • h y)‖ ≤ (1 - η * ν) * ‖x - y‖ := by
  have hc : 0 < 1 - η * ν := by linarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e : ((1 - η * ν) • x - η • h x) - ((1 - η * ν) • y - η • h y) = (1 - η * ν) • (x - y) - η • (h x - h y) := by
    module
  rw [e, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hc, abs_of_nonneg hη, real_inner_comm]
  have h1 := hh x y
  have h2 := hmono x y
  have h3 : η ^ 2 * ‖h x - h y‖ ^ 2 ≤ 2 * (1 - η * ν) * η * ⟪h x - h y, x - y⟫ := by
    calc η ^ 2 * ‖h x - h y‖ ^ 2 ≤ η ^ 2 * (β * ⟪h x - h y, x - y⟫) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = η * (η * β) * ⟪h x - h y, x - y⟫ := by ring
      _ ≤ η * (2 * (1 - η * ν)) * ⟪h x - h y, x - y⟫ := by gcongr
      _ = _ := by ring
  rw [mul_pow, mul_pow]
  linarith

end Step

end Freeze
