import CVNet.NetSmooth
import CVNet.Multistep.Switch
/-! # Growth of the squared loss -/

open MeasureTheory Finset

namespace CVNet

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem iter_const_sub_le {g : E → ℝ} (hg : ContDiff ℝ 3 g) (y : ℝ) {i : ℕ} (hi : i ≤ 3) (e : E) :
    ‖iteratedFDeriv ℝ i (fun e => y - g e) e‖ ≤ |y| + ‖iteratedFDeriv ℝ i g e‖ := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_sub _ _
  · have h1 : iteratedFDeriv ℝ i ((fun _ : E => y) - g) e = iteratedFDeriv ℝ i (fun _ : E => y) e - iteratedFDeriv ℝ i g e :=
      iteratedFDeriv_sub_apply contDiff_const.contDiffAt (hg.of_le (by exact_mod_cast hi)).contDiffAt
    have h2 : (fun e => y - g e) = (fun _ : E => y) - g := rfl
    rw [h2, h1, iteratedFDeriv_const_of_ne h0.ne', Pi.zero_apply, zero_sub, norm_neg]
    linarith [abs_nonneg y]

theorem gradient_sq {N : E → ℝ} {e : E} (h : DifferentiableAt ℝ N e) (y : ℝ) :
    gradient (fun e => (y - N e) ^ 2) e = (-2 * (y - N e)) • gradient N e := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt N (InnerProductSpace.toDual ℝ E (gradient N e)) e := h.hasGradientAt.hasFDerivAt
  refine ((h1.const_sub y).pow 2).congr_fderiv ?_
  rw [map_smul, smul_neg, ← neg_smul]
  congr 1
  simp

omit [CompleteSpace E] in
theorem sq_growth {N : E → ℝ} {G : E → E} (hN : ContDiff ℝ 3 N) (hG : ContDiff ℝ 3 G) {C₁ C₂ : ℝ} {c₁ c₂ : ℕ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂)
    (bN : ∀ e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i N e‖ ≤ C₁ * (1 + ‖e‖) ^ c₁)
    (bG : ∀ e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i G e‖ ≤ C₂ * (1 + ‖e‖) ^ c₂) (y : ℝ) (e : E) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun e => (y - N e) ^ 2) e‖ ≤ (32 * C₁ ^ 2 + 32 * C₁ * C₂) * (1 + |y| + ‖e‖) ^ (2 * (c₁ + 1) + c₂) ∧
    ‖iteratedFDeriv ℝ i (fun e => (-2 * (y - N e)) • G e) e‖ ≤ (32 * C₁ ^ 2 + 32 * C₁ * C₂) * (1 + |y| + ‖e‖) ^ (2 * (c₁ + 1) + c₂) := by
  have hr : (1 : ℝ) ≤ 1 + |y| + ‖e‖ := by linarith [abs_nonneg y, norm_nonneg e]
  have hR : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun e => y - N e) e‖ ≤ 2 * C₁ * (1 + |y| + ‖e‖) ^ (c₁ + 1) := by
    intro i hi
    have a1 : |y| ≤ C₁ * (1 + |y| + ‖e‖) ^ (c₁ + 1) := by
      have : |y| ≤ (1 + |y| + ‖e‖) ^ (c₁ + 1) := (by linarith [norm_nonneg e] : |y| ≤ 1 + |y| + ‖e‖).trans (le_self_pow₀ hr (Nat.succ_ne_zero _))
      exact this.trans (le_mul_of_one_le_left (by positivity) h1)
    have a2 : C₁ * (1 + ‖e‖) ^ c₁ ≤ C₁ * (1 + |y| + ‖e‖) ^ (c₁ + 1) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg y]) _).trans (pow_le_pow_right₀ hr (Nat.le_succ _)))
        (by linarith)
    have a3 := iter_const_sub_le hN y hi e
    have a4 := bN e i hi
    linarith
  have hd : ContDiff ℝ 3 fun e => y - N e := contDiff_const.sub hN
  constructor
  · have h3 : (fun e => (y - N e) ^ 2) = fun e => (y - N e) • (y - N e) := by
      funext e; rw [smul_eq_mul, sq]
    rw [h3]
    refine (poly_smul hd hd hR hR hi).trans ?_
    calc 8 * (2 * C₁ * (1 + |y| + ‖e‖) ^ (c₁ + 1) * (2 * C₁ * (1 + |y| + ‖e‖) ^ (c₁ + 1)))
        = 32 * C₁ ^ 2 * (1 + |y| + ‖e‖) ^ (2 * (c₁ + 1)) := by rw [two_mul (c₁ + 1), pow_add]; ring
      _ ≤ (32 * C₁ ^ 2 + 32 * C₁ * C₂) * (1 + |y| + ‖e‖) ^ (2 * (c₁ + 1) + c₂) :=
          mul_le_mul (by nlinarith) (pow_le_pow_right₀ hr (Nat.le_add_right _ _)) (by positivity) (by positivity)
  · have h3 : (fun e => (-2 * (y - N e)) • G e) = fun e => (y - N e) • ((-2 : ℝ) • G) e := by
      funext e; rw [Pi.smul_apply, smul_smul, mul_comm]
    rw [h3]
    have hG2 : ContDiff ℝ 3 ((-2 : ℝ) • G) := contDiff_const.smul hG
    have hG' : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i ((-2 : ℝ) • G) e‖ ≤ 2 * (C₂ * (1 + |y| + ‖e‖) ^ c₂) := by
      intro i hi
      have h4 : iteratedFDeriv ℝ i ((-2 : ℝ) • G) e = (-2 : ℝ) • iteratedFDeriv ℝ i G e :=
        iteratedFDeriv_const_smul_apply (hG.of_le (by exact_mod_cast hi)).contDiffAt
      rw [h4, norm_smul, Real.norm_eq_abs, abs_neg, abs_two]
      refine mul_le_mul_of_nonneg_left ((bG e i hi).trans ?_) zero_le_two
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg y]) _) (by linarith)
    refine (poly_smul hd hG2 hR hG' hi).trans ?_
    calc 8 * (2 * C₁ * (1 + |y| + ‖e‖) ^ (c₁ + 1) * (2 * (C₂ * (1 + |y| + ‖e‖) ^ c₂)))
        = 32 * C₁ * C₂ * (1 + |y| + ‖e‖) ^ (c₁ + 1 + c₂) := by rw [pow_add _ (c₁ + 1)]; ring
      _ ≤ (32 * C₁ ^ 2 + 32 * C₁ * C₂) * (1 + |y| + ‖e‖) ^ (2 * (c₁ + 1) + c₂) :=
          mul_le_mul (by nlinarith) (pow_le_pow_right₀ hr (by omega)) (by positivity) (by positivity)

end

/-- Squared loss as a function of the readout. -/
noncomputable def sqLoss {m H : ℕ} (y : ℝ) (e : Rd m H) : ℝ := (y - netOut e) ^ 2

section
variable {m H : ℕ}

theorem netOut_contDiff : ContDiff ℝ 3 fun e : Rd m H => netOut e := by exact_mod_cast contDiff_infty.1 tg_temperate_netOut.1 3

theorem netOutGrad_contDiff : ContDiff ℝ 3 (gradient fun e : Rd m H => netOut e) := by
  exact_mod_cast contDiff_infty.1 (tg_temperate_gradient tg_temperate_netOut).1 3

theorem sqLoss_contDiff (y : ℝ) : ContDiff ℝ 3 (sqLoss (m := m) (H := H) y) := (contDiff_const.sub netOut_contDiff).pow 2

theorem sqLoss_gradient (y : ℝ) : gradient (sqLoss (m := m) (H := H) y)
    = fun e => (-2 * (y - netOut e)) • gradient (fun e : Rd m H => netOut e) e :=
  funext fun e => gradient_sq (netOut_contDiff.differentiable (by norm_num) e) y

theorem sqLoss_grad_contDiff (y : ℝ) : ContDiff ℝ 3 (gradient (sqLoss (m := m) (H := H) y)) := by
  rw [sqLoss_gradient]
  exact (contDiff_const.mul (contDiff_const.sub netOut_contDiff)).smul netOutGrad_contDiff

theorem sqLoss_growth (m H : ℕ) : ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ (∀ (y : ℝ) (e : Rd m H), ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (sqLoss y) e‖ ≤ C * (1 + |y| + ‖e‖) ^ c) ∧ ∀ (y : ℝ) (e : Rd m H), ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (gradient (sqLoss (m := m) (H := H) y)) e‖ ≤ C * (1 + |y| + ‖e‖) ^ c := by
  obtain ⟨C₁, c₁, h1, hN⟩ := tg_uniform_bound (fun (_ : Bool) (e : Rd m H) => netOut e) (fun _ => tg_temperate_netOut) 3
  obtain ⟨C₂, c₂, h2, hG⟩ := tg_uniform_bound (fun (_ : Bool) => gradient fun e : Rd m H => netOut e)
    (fun _ => tg_temperate_gradient tg_temperate_netOut) 3
  have key := fun (y : ℝ) (e : Rd m H) (i : ℕ) (hi : i ≤ 3) =>
    sq_growth netOut_contDiff netOutGrad_contDiff h1 h2 (hN true) (hG true) y e hi
  refine ⟨32 * C₁ ^ 2 + 32 * C₁ * C₂, 2 * (c₁ + 1) + c₂, by nlinarith, fun y e i hi => (key y e i hi).1, fun y e i hi => ?_⟩
  rw [sqLoss_gradient]
  exact (key y e i hi).2

end
end CVNet
