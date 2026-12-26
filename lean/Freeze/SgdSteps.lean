import Freeze.ConstantStep
/-! # Mini-batch gradient steps with a ridge penalty: facts used in the examples

`θ ← θ - η (|batch|⁻¹ ∑_{i ∈ S} g (x i) θ + ν θ)`, where `S` is the batch or the batch without a masked example. The
ball of radius `G₀ / ν` is mapped into itself when the gradients of single examples have norm at most `G₀` on it. -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze
universe u v

section Steps
variable {Z : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K b : ℕ}

/-- One step of mini-batch gradient descent with a ridge penalty. The gradient terms of the examples in `S` are kept;
the denominator is the size of the batch. -/
noncomputable def sgdStep (η ν : ℝ) (g : Z → E → E) (batch : Fin K → ℕ → Finset (Pt K b)) (k : Fin K) (t : ℕ)
    (S : Finset (Pt K b)) (x : Pt K b → Z) (θ : E) : E :=
  θ - η • (((batch k t).card : ℝ)⁻¹ • ∑ i ∈ S, g (x i) θ + ν • θ)

variable {η ν G₀ : ℝ} {g : Z → E → E} {batch : Fin K → ℕ → Finset (Pt K b)}

theorem sgdStep_eq (k : Fin K) (t : ℕ) (S : Finset (Pt K b)) (x : Pt K b → Z) (θ : E) :
    sgdStep η ν g batch k t S x θ = (1 - η * ν) • θ - η • (((batch k t).card : ℝ)⁻¹ • ∑ i ∈ S, g (x i) θ) := by
  unfold sgdStep; module

theorem sgdStep_reads (k : Fin K) (t : ℕ) (S : Finset (Pt K b)) (x x' : Pt K b → Z) (hx : ∀ p ∈ S, x p = x' p) :
    sgdStep η ν g batch k t S x = sgdStep η ν g batch k t S x' := by
  funext θ
  unfold sgdStep
  rw [Finset.sum_congr rfl fun i hi => by rw [hx i hi]]

theorem measurable_sgdStep [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hgm : Measurable fun q : Z × E => g q.1 q.2) (k : Fin K) (t : ℕ) (S : Finset (Pt K b)) :
    Measurable fun q : (Pt K b → Z) × E => sgdStep η ν g batch k t S q.1 q.2 := by
  unfold sgdStep
  refine measurable_snd.sub (Measurable.const_smul (Measurable.add (Measurable.const_smul ?_ _)
    (measurable_snd.const_smul ν)) η)
  refine Finset.measurable_sum S fun i _ => ?_
  have hp : Measurable fun q : (Pt K b → Z) × E => (q.1 i, q.2) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact hgm.comp hp

theorem sgdStep_maps (hη : 0 ≤ η) (hν : 0 < ν) (hην : η * ν ≤ 1) (hG : 0 ≤ G₀)
    (hgG : ∀ z θ, ‖θ‖ ≤ G₀ / ν → ‖g z θ‖ ≤ G₀) (k : Fin K) (t : ℕ) {S : Finset (Pt K b)} (hS : S.card ≤ (batch k t).card)
    (x : Pt K b → Z) {θ : E} (hθ : ‖θ‖ ≤ G₀ / ν) : ‖sgdStep η ν g batch k t S x θ‖ ≤ G₀ / ν := by
  have hc : 0 ≤ 1 - η * ν := by linarith
  rw [sgdStep_eq]
  have h1 : ‖((batch k t).card : ℝ)⁻¹ • ∑ i ∈ S, g (x i) θ‖ ≤ G₀ := by
    rw [norm_smul, norm_inv, Real.norm_natCast]
    have h2 : ‖∑ i ∈ S, g (x i) θ‖ ≤ (batch k t).card * G₀ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ G₀ fun i _ => hgG (x i) θ hθ).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hG
    rcases Nat.eq_zero_or_pos (batch k t).card with h0 | h0
    · rw [h0]; simpa using hG
    · have h3 : (0 : ℝ) < (batch k t).card := by exact_mod_cast h0
      rw [inv_mul_le_iff₀ h3]; exact h2
  have h4 : ‖(1 - η * ν) • θ‖ ≤ (1 - η * ν) * (G₀ / ν) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hθ hc
  have h5 : ‖η • (((batch k t).card : ℝ)⁻¹ • ∑ i ∈ S, g (x i) θ)‖ ≤ η * G₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left h1 hη
  refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
  field_simp; ring

theorem sgdStep_mask (hη : 0 ≤ η) (hgG : ∀ z θ, ‖θ‖ ≤ G₀ / ν → ‖g z θ‖ ≤ G₀) (k : Fin K) (t : ℕ) (x : Pt K b → Z)
    {j : Pt K b} (hj : j ∈ batch k t) {θ : E} (hθ : ‖θ‖ ≤ G₀ / ν) :
    dist (sgdStep η ν g batch k t (batch k t) x θ) (sgdStep η ν g batch k t (batch k t \ {j}) x θ)
      ≤ η * G₀ / (batch k t).card := by
  rw [dist_eq_norm, sgdStep_eq, sgdStep_eq]
  have e : ((1 - η * ν) • θ - η • (((batch k t).card : ℝ)⁻¹ • ∑ i ∈ batch k t, g (x i) θ))
      - ((1 - η * ν) • θ - η • (((batch k t).card : ℝ)⁻¹ • ∑ i ∈ batch k t \ {j}, g (x i) θ))
      = -((η * ((batch k t).card : ℝ)⁻¹) • g (x j) θ) := by
    rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ hj]; module
  have h0 : 0 ≤ η * ((batch k t).card : ℝ)⁻¹ := by positivity
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, div_eq_mul_inv]
  calc η * ((batch k t).card : ℝ)⁻¹ * ‖g (x j) θ‖ ≤ η * ((batch k t).card : ℝ)⁻¹ * G₀ :=
        mul_le_mul_of_nonneg_left (hgG (x j) θ hθ) h0
    _ = _ := by ring

end Steps

section Hessian
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric operator whose quadratic form lies between `0` and `c ‖v‖²` has norm at most `c`. -/
theorem norm_le_of_quadratic {A : E →L[ℝ] E} (hs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ v, 0 ≤ ⟪A v, v⟫) (h1 : ∀ v, ⟪A v, v⟫ ≤ c * ‖v‖ ^ 2) (v : E) : ‖A v‖ ≤ c * ‖v‖ := by
  set w := A v with hw
  have key : ∀ t : ℝ, 2 * t * ‖w‖ ^ 2 ≤ c * ‖v‖ ^ 2 + t ^ 2 * (c * ‖w‖ ^ 2) := by
    intro t
    have h2 := h0 (v - t • w)
    have e1 : ⟪A w, v⟫ = ‖w‖ ^ 2 := by rw [hs w v, ← hw, real_inner_self_eq_norm_sq]
    have e2 : ⟪A v, w⟫ = ‖w‖ ^ 2 := by rw [← hw, real_inner_self_eq_norm_sq]
    have e3 : ⟪A (v - t • w), v - t • w⟫ = ⟪A v, v⟫ - 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪A w, w⟫ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, e1, e2]
      ring
    rw [e3] at h2
    have h3 := mul_le_mul_of_nonneg_left (h1 w) (sq_nonneg t)
    linarith [h1 v]
  have h2 : ‖w‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rcases hc.eq_or_lt with h3 | h3
    · have h4 := key 1
      rw [← h3] at h4 ⊢
      nlinarith
    · have h4 := key (1 / c)
      have e1 : (1 / c) ^ 2 * (c * ‖w‖ ^ 2) = 1 / c * ‖w‖ ^ 2 := by field_simp
      rw [e1] at h4
      have h5 : 1 / c * ‖w‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 h3.le
      rw [← mul_assoc, mul_one_div_cancel h3.ne', one_mul] at h6
      calc ‖w‖ ^ 2 ≤ c * (c * ‖v‖ ^ 2) := h6
        _ = _ := by ring
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

variable {Z : Type u} {K b : ℕ} {η ν β βm : ℝ} {g : Z → E → E} {H : Z → E → E →L[ℝ] E}
  {batch : Fin K → ℕ → Finset (Pt K b)}

/-- A gradient step whose single-example Hessians lie in `[-βm, β]` on a convex set contracts distances there by the
factor `1 - η (ν - βm)`, also with some gradient terms removed. -/
theorem sgdStep_contracts (hη : 0 ≤ η) (hβ : 0 ≤ β) (hβm : 0 ≤ βm) (hstep : η * (ν + β) ≤ 1) {s : Set E}
    (hs : Convex ℝ s) (hH : ∀ z, ∀ θ ∈ s, HasFDerivWithinAt (g z) (H z θ) s θ)
    (hsym : ∀ z, ∀ θ ∈ s, ∀ v w, ⟪H z θ v, w⟫ = ⟪v, H z θ w⟫)
    (hlo : ∀ z, ∀ θ ∈ s, ∀ v, -βm * ‖v‖ ^ 2 ≤ ⟪H z θ v, v⟫) (hhi : ∀ z, ∀ θ ∈ s, ∀ v, ⟪H z θ v, v⟫ ≤ β * ‖v‖ ^ 2)
    (k : Fin K) (t : ℕ) {S : Finset (Pt K b)} (hS : S.card ≤ (batch k t).card) (x : Pt K b → Z) {θ θ' : E}
    (hθ : θ ∈ s) (hθ' : θ' ∈ s) :
    ‖sgdStep η ν g batch k t S x θ - sgdStep η ν g batch k t S x θ'‖ ≤ (1 - η * (ν - βm)) * ‖θ - θ'‖ := by
  set m : ℝ := ((batch k t).card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hSm : (S.card : ℝ) ≤ m := by rw [hm]; exact_mod_cast hS
  have hrate : 0 ≤ 1 - η * (ν - βm) := by nlinarith [mul_nonneg hη hβ, mul_nonneg hη hβm]
  set A : E → E →L[ℝ] E := fun θ => (1 - η * ν) • ContinuousLinearMap.id ℝ E - η • (m⁻¹ • ∑ i ∈ S, H (x i) θ) with hA
  have hAv : ∀ θ v, A θ v = (1 - η * ν) • v - η • (m⁻¹ • ∑ i ∈ S, H (x i) θ v) := by
    intro θ v
    simp [hA]
  have hd : ∀ θ ∈ s, HasFDerivWithinAt (sgdStep η ν g batch k t S x) (A θ) s θ := by
    intro θ hθ
    have h1 : HasFDerivWithinAt (fun θ => ∑ i ∈ S, g (x i) θ) (∑ i ∈ S, H (x i) θ) s θ :=
      HasFDerivWithinAt.fun_sum fun i _ => hH (x i) θ hθ
    have h2 := ((hasFDerivWithinAt_id θ s).const_smul (1 - η * ν)).sub ((h1.const_smul m⁻¹).const_smul η)
    refine h2.congr (fun θ _ => ?_) ?_
    · exact sgdStep_eq k t S x θ
    · exact sgdStep_eq k t S x θ
  have hq : ∀ θ v, ⟪A θ v, v⟫ = (1 - η * ν) * ‖v‖ ^ 2 - η * (m⁻¹ * ∑ i ∈ S, ⟪H (x i) θ v, v⟫) := by
    intro θ v
    rw [hAv, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, sum_inner,
      real_inner_self_eq_norm_sq]
  have hmean : ∀ a B : ℝ, 0 ≤ B → a ≤ S.card * B → m⁻¹ * a ≤ B := by
    intro a B hB ha
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hB
    · rw [inv_mul_le_iff₀ h0]; exact ha.trans (mul_le_mul_of_nonneg_right hSm hB)
  have hbound : ∀ θ ∈ s, ‖A θ‖ ≤ 1 - η * (ν - βm) := by
    intro θ hθ
    refine ContinuousLinearMap.opNorm_le_bound _ hrate (norm_le_of_quadratic ?_ hrate ?_ ?_)
    · intro v w
      rw [hAv, hAv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, sum_inner, inner_sum]
      rw [Finset.sum_congr rfl fun i _ => hsym (x i) θ hθ v w]
    · intro v
      have h1 : m⁻¹ * ∑ i ∈ S, ⟪H (x i) θ v, v⟫ ≤ β * ‖v‖ ^ 2 :=
        hmean _ _ (by positivity) ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hhi (x i) θ hθ v).trans
          (le_of_eq (nsmul_eq_mul _ _)))
      rw [hq]
      nlinarith [mul_le_mul_of_nonneg_left h1 hη, sq_nonneg ‖v‖]
    · intro v
      have h1 : m⁻¹ * ∑ i ∈ S, -⟪H (x i) θ v, v⟫ ≤ βm * ‖v‖ ^ 2 :=
        hmean _ _ (by positivity) ((Finset.sum_le_card_nsmul _ _ _ fun i _ => by
          have := hlo (x i) θ hθ v
          linarith : ∑ i ∈ S, -⟪H (x i) θ v, v⟫ ≤ S.card • (βm * ‖v‖ ^ 2)).trans (le_of_eq (nsmul_eq_mul _ _)))
      rw [Finset.sum_neg_distrib, mul_neg] at h1
      rw [hq]
      nlinarith [mul_le_mul_of_nonneg_left h1 hη]
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbound hθ' hθ

end Hessian

end Freeze
