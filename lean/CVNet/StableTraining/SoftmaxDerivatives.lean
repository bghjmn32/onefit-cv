import CVNet.StableTraining.BoundedDerivatives
import CVNet.Transformer.Multiclass
/-! # Softmax: bounded derivatives, gradient of the cross-entropy, convexity

A bounded solution of a smooth autonomous differential equation has bounded derivatives. The softmax map solves such an equation, so
the gradient of the cross-entropy and the multiclass Brier score are bounded together with their derivatives; the Hessian of the
cross-entropy in the logits is symmetric and positive semidefinite. -/

open Finset

namespace CVNet

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A bounded solution of `φ' = G(φ)` with smooth `G` has bounded derivatives. -/
theorem BoundedC3.of_ode {φ : E → F} {G : F → E →L[ℝ] F} {R : ℝ} (hs : ContDiff ℝ 3 φ) (hG : ContDiff ℝ 3 G)
    (hb : ∀ x, ‖φ x‖ ≤ R) (h : ∀ x, HasFDerivAt φ (G (φ x)) x) : BoundedC3 φ := by
  let ψ : ContDiffBump (0 : F) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hG' : BoundedC3 fun p => ψ p • G p :=
    BoundedC3.of_hasCompactSupport (ψ.contDiff.smul hG) ψ.hasCompactSupport.smul_right
  obtain ⟨C, hC1, hC⟩ := hG'.exists_ge
  have hd : fderiv ℝ φ = fun x => ψ (φ x) • G (φ x) := by
    funext x
    have h1 : ψ (φ x) = 1 := ψ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      show ‖φ x‖ ≤ |R| + 1
      linarith [hb x, le_abs_self R])
    rw [(h x).fderiv, h1, one_smul]
  have key : ∀ i : ℕ, i ≤ 3 → ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ i, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ D := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨max 1 R, le_max_left _ _, fun j hj x => ?_⟩
      obtain rfl : j = 0 := by omega
      rw [norm_iteratedFDeriv_zero]; exact (hb x).trans (le_max_right _ _)
    | succ i ih =>
      intro hi
      obtain ⟨D, hD1, hD⟩ := ih (by omega)
      have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : i ≤ 3)
      refine ⟨max D (6 * C * D ^ 3), hD1.trans (le_max_left _ _), fun j hj x => ?_⟩
      rcases Nat.lt_or_ge j (i + 1) with h1 | h1
      · exact (hD j (by omega) x).trans (le_max_left _ _)
      · obtain rfl : j = i + 1 := by omega
        refine le_trans ?_ (le_max_right _ _)
        rw [← norm_iteratedFDeriv_fderiv, hd]
        refine (norm_iteratedFDeriv_comp_le hG'.smooth hs hi3 x (C := C) (D := D) (fun k hk => hC k (by omega) _)
          fun k hk1 hk => (hD k (by omega) x).trans (le_self_pow₀ hD1 (by omega))).trans ?_
        have h2 : ((i.factorial : ℕ) : ℝ) ≤ 6 := by
          have h3 : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le (by omega)
          have h4 : (3 : ℕ).factorial = 6 := rfl
          rw [h4] at h3; exact_mod_cast h3
        have hC0 : 0 ≤ C := by linarith
        have hD0 : 0 ≤ D := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hC0) (pow_le_pow_right₀ hD1 (by omega)) (by positivity) (by positivity)
  obtain ⟨D, -, hD⟩ := key 3 le_rfl
  exact ⟨hs, D, hD⟩

end

section softmax
variable {C : ℕ}

/-- Logits, or probabilities, of `C` classes. -/
abbrev Logits (C : ℕ) := EuclideanSpace ℝ (Fin C)

/-- The softmax map. -/
noncomputable def softProb (e : Logits C) : Logits C := WithLp.toLp 2 fun a => smax univ (fun j => e j) a

theorem softProb_apply (e : Logits C) (a : Fin C) : softProb e a = Real.exp (e a) / ∑ j, Real.exp (e j) := by
  show smax univ (fun j => e j) a = _
  unfold smax; rw [ite_eq_left (mem_univ a)]

theorem softProb_nonneg (e : Logits C) (a : Fin C) : 0 ≤ softProb e a := tok_smax_nonneg _ _ a

theorem sum_softProb [Nonempty (Fin C)] (e : Logits C) : ∑ a, softProb e a = 1 := tok_sum_smax univ_nonempty _

theorem norm_softProb_le [Nonempty (Fin C)] (e : Logits C) : ‖softProb e‖ ≤ 1 := by
  have h1 := sum_softProb e
  have h2 : ∀ a, softProb e a ≤ 1 := fun a => by
    rw [← h1]; exact single_le_sum (f := fun a => softProb e a) (fun a _ => softProb_nonneg e a) (mem_univ a)
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [EuclideanSpace.norm_sq_eq, one_pow, ← h1]
  refine sum_le_sum fun a _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_of_le_one_left (softProb_nonneg e a) (h2 a)

/-- The matrix unit `v ↦ v_j • ε_a`. -/
noncomputable def matUnit (a j : Fin C) : Logits C →L[ℝ] Logits C :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single a (1 : ℝ))) ∘L (EuclideanSpace.proj j : Logits C →L[ℝ] ℝ)

theorem matUnit_apply (a j : Fin C) (v : Logits C) (i : Fin C) : matUnit a j v i = if i = a then v j else 0 := by
  simp [matUnit, ContinuousLinearMap.toSpanSingleton_apply]

/-- Derivative of the softmax map as a function of the probabilities: `diag p - p pᵀ`. -/
noncomputable def softDeriv (p : Logits C) : Logits C →L[ℝ] Logits C :=
  ∑ a, p a • matUnit a a - ∑ a, ∑ j, (p a * p j) • matUnit a j

theorem softDeriv_apply (p v : Logits C) (i : Fin C) : softDeriv p v i = p i * v i - p i * ∑ j, p j * v j := by
  unfold softDeriv
  simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, matUnit_apply, smul_eq_mul, mul_ite, mul_zero]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    simp [Finset.mul_sum, mul_assoc]

theorem contDiff_softDeriv : ContDiff ℝ 3 (softDeriv (C := C)) := by
  have h : ∀ a : Fin C, ContDiff ℝ 3 fun p : Logits C => p a := fun a => (EuclideanSpace.proj a : Logits C →L[ℝ] ℝ).contDiff
  unfold softDeriv
  exact (ContDiff.sum fun a _ => (h a).smul contDiff_const).sub
    (ContDiff.sum fun a _ => ContDiff.sum fun j _ => ((h a).mul (h j)).smul contDiff_const)

theorem hasFDerivAt_sum_exp (e : Logits C) : HasFDerivAt (fun e : Logits C => ∑ j, Real.exp (e j))
    (∑ j, Real.exp (e j) • (EuclideanSpace.proj j : Logits C →L[ℝ] ℝ)) e :=
  HasFDerivAt.fun_sum fun j _ => ((EuclideanSpace.proj j : Logits C →L[ℝ] ℝ).hasFDerivAt (x := e)).exp

theorem hasFDerivAt_softProb [Nonempty (Fin C)] (e : Logits C) : HasFDerivAt softProb (softDeriv (softProb e)) e := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro a
  rw [hasFDerivWithinAt_univ]
  have hS : ∀ e : Logits C, 0 < ∑ j, Real.exp (e j) := fun e => Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have h3 := (((EuclideanSpace.proj a : Logits C →L[ℝ] ℝ).hasFDerivAt (x := e)).sub ((hasFDerivAt_sum_exp e).log (hS e).ne')).exp
  have e1 : (fun e : Logits C => softProb e a)
      = fun e => Real.exp ((EuclideanSpace.proj a : Logits C →L[ℝ] ℝ) e - Real.log (∑ j, Real.exp (e j))) := by
    funext e'
    rw [softProb_apply, Real.exp_sub, Real.exp_log (hS e')]; rfl
  rw [e1]
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have e2 : Real.exp ((EuclideanSpace.proj a : Logits C →L[ℝ] ℝ) e - Real.log (∑ j, Real.exp (e j))) = softProb e a := by
    rw [softProb_apply, Real.exp_sub, Real.exp_log (hS e)]; rfl
  show Real.exp ((EuclideanSpace.proj a : Logits C →L[ℝ] ℝ) e - Real.log (∑ j, Real.exp (e j)))
      * (v a - (∑ j, Real.exp (e j))⁻¹ * ((∑ j, Real.exp (e j) • (EuclideanSpace.proj j : Logits C →L[ℝ] ℝ)) v))
    = softDeriv (softProb e) v a
  rw [e2, softDeriv_apply, mul_sub, _root_.sum_apply]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [softProb_apply, div_eq_mul_inv]
  show (∑ j, Real.exp (e j))⁻¹ * (Real.exp (e j) * v j) = _
  ring

theorem contDiff_softProb [Nonempty (Fin C)] : ContDiff ℝ 3 (softProb (C := C)) := by
  have hS : ∀ e : Logits C, ∑ j, Real.exp (e j) ≠ 0 := fun e => (Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
  have h : ∀ a : Fin C, ContDiff ℝ 3 fun p : Logits C => Real.exp (p a) :=
    fun a => (EuclideanSpace.proj a : Logits C →L[ℝ] ℝ).contDiff.exp
  rw [contDiff_euclidean]
  intro a
  have e1 : (fun e : Logits C => softProb e a) = fun e => Real.exp (e a) / ∑ j, Real.exp (e j) := funext fun e => softProb_apply e a
  rw [e1]
  exact (h a).div (ContDiff.sum fun j _ => h j) hS

/-- **The softmax map is bounded together with its derivatives.** -/
theorem boundedC3_softProb [Nonempty (Fin C)] : BoundedC3 (softProb (C := C)) :=
  BoundedC3.of_ode contDiff_softProb contDiff_softDeriv norm_softProb_le hasFDerivAt_softProb

/-- Gradient of the softmax cross-entropy in the logits: probabilities minus the one-hot label. -/
noncomputable def softGrad (y : Fin C) (e : Logits C) : Logits C := softProb e + -EuclideanSpace.single y (1 : ℝ)

theorem softGrad_apply (y : Fin C) (e : Logits C) (a : Fin C) : softGrad y e a = softProb e a - if a = y then 1 else 0 := by
  simp [softGrad, sub_eq_add_neg]

/-- `softGrad` is the gradient of the cross-entropy. -/
theorem hasGradientAt_softGrad (y : Fin C) (e : Logits C) : HasGradientAt (fun e : Logits C => ceLoss y fun a => e a) (softGrad y e) e := by
  have : Nonempty (Fin C) := ⟨y⟩
  have hS : 0 < ∑ j, Real.exp (e j) := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_sum_exp e).log hS.ne').sub ((EuclideanSpace.proj y : Logits C →L[ℝ] ℝ).hasFDerivAt (x := e))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  show (∑ j, Real.exp (e j))⁻¹ * ((∑ j, Real.exp (e j) • (EuclideanSpace.proj j : Logits C →L[ℝ] ℝ)) v) - v y = inner ℝ (softGrad y e) v
  rw [PiLp.inner_apply, _root_.sum_apply]
  simp only [softGrad_apply, RCLike.inner_apply, conj_trivial, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' univ y fun a => v a, ite_eq_left (mem_univ y), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [softProb_apply, div_eq_mul_inv]
  show (∑ j, Real.exp (e j))⁻¹ * (Real.exp (e j) * v j) = _
  ring

theorem boundedC3_softGrad (y : Fin C) : BoundedC3 (softGrad y) := by
  have : Nonempty (Fin C) := ⟨y⟩
  exact boundedC3_softProb.add (BoundedC3.const _)

/-- Multiclass Brier score of the probabilities belonging to the logits `e`. -/
noncomputable def softScore (y : Fin C) (e : Logits C) : ℝ := brierC y fun a => e a

theorem boundedC3_softScore (y : Fin C) : BoundedC3 (softScore y) := by
  have : Nonempty (Fin C) := ⟨y⟩
  show BoundedC3 fun e : Logits C => brierC y fun a => e a
  unfold brierC
  exact BoundedC3.sum univ fun a _ => ((BoundedC3.clm_comp (EuclideanSpace.proj a : Logits C →L[ℝ] ℝ) boundedC3_softProb).sub
    (BoundedC3.const _)).pow_two

/-- One bound for the gradient and the score, for all labels. -/
theorem exists_softmax_bound (C : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (y : Fin C) (e : Logits C), ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (softGrad y) e‖ ≤ A ∧ ‖iteratedFDeriv ℝ i (softScore y) e‖ ≤ A := by
  choose A₁ h1 h1' using fun y : Fin C => (boundedC3_softGrad y).exists_ge
  choose A₂ h2 h2' using fun y : Fin C => (boundedC3_softScore y).exists_ge
  have p1 : ∀ y, 0 ≤ A₁ y := fun y => zero_le_one.trans (h1 y)
  have p2 : ∀ y, 0 ≤ A₂ y := fun y => zero_le_one.trans (h2 y)
  refine ⟨∑ y, A₁ y + ∑ y, A₂ y, add_nonneg (sum_nonneg fun y _ => p1 y) (sum_nonneg fun y _ => p2 y), fun y e i hi => ⟨?_, ?_⟩⟩
  · exact (h1' y i hi e).trans ((single_le_sum (f := A₁) (fun y _ => p1 y) (mem_univ y)).trans
      (le_add_of_nonneg_right (sum_nonneg fun y _ => p2 y)))
  · exact (h2' y i hi e).trans ((single_le_sum (f := A₂) (fun y _ => p2 y) (mem_univ y)).trans
      (le_add_of_nonneg_left (sum_nonneg fun y _ => p1 y)))

theorem fderiv_softGrad (y : Fin C) (e : Logits C) : fderiv ℝ (softGrad y) e = softDeriv (softProb e) := by
  have : Nonempty (Fin C) := ⟨y⟩
  exact ((hasFDerivAt_softProb e).add_const (-EuclideanSpace.single y (1 : ℝ))).fderiv

theorem inner_softDeriv (p u v : Logits C) :
    (inner ℝ (softDeriv p u) v : ℝ) = ∑ a, p a * u a * v a - (∑ j, p j * u j) * ∑ a, p a * v a := by
  rw [PiLp.inner_apply]
  simp only [softDeriv_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The Hessian of the cross-entropy is symmetric. -/
theorem softDeriv_symm (p u v : Logits C) : (inner ℝ (softDeriv p u) v : ℝ) = inner ℝ u (softDeriv p v) := by
  rw [real_inner_comm (softDeriv p v) u, inner_softDeriv, inner_softDeriv, mul_comm (∑ j, p j * u j)]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The Hessian of the cross-entropy is positive semidefinite: it is the variance of a class drawn from the probabilities. -/
theorem softDeriv_psd {p : Logits C} (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (u : Logits C) : 0 ≤ (inner ℝ (softDeriv p u) u : ℝ) := by
  have h3 : ∀ M : ℝ, ∑ a, p a * (u a - M) ^ 2 = ∑ a, p a * u a * u a - 2 * M * (∑ a, p a * u a) + M ^ 2 * ∑ a, p a := by
    intro M
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : 0 ≤ ∑ a, p a * (u a - ∑ j, p j * u j) ^ 2 := Finset.sum_nonneg fun a _ => mul_nonneg (h0 a) (sq_nonneg _)
  rw [h3, h1] at h2
  rw [inner_softDeriv]
  linarith [show 2 * (∑ j, p j * u j) * (∑ j, p j * u j) = 2 * (∑ j, p j * u j) ^ 2 by ring,
    show (∑ j, p j * u j) * (∑ j, p j * u j) = (∑ j, p j * u j) ^ 2 by ring]

end softmax
end CVNet
