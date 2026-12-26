import CVNet.SmoothOptimizer
/-! # Training with a smooth optimizer is a linear history method on the register of gradients

`TrainSetup.spec` (in `SmoothOptimizer`) describes training on the register that stores the initial parameters and the average gradient of every step. This file proves that the two
descriptions give the same objects, entry by entry and with no error term:
* `spec_state`: the optimizer state of every deletion run;
* `spec_phi`: the scores of every deletion run, hence the same `K`-fold procedure;
* `spec_tangent`: the derivative of training; `spec_dfold`: the table of readings. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

namespace TrainSetup

section spec
variable {Z Θ V : Type*} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ}

/-- Batch weights: averaging over the batch, with the divisor of the linear history method cancelled. -/
theorem sum_batch_wt {E : Type*} [AddCommGroup E] [Module ℝ E] {L : ℝ} (hL : L ≠ 0) (A B : Finset (Pt K b)) (f : Pt K b → E) :
    L⁻¹ • ∑ p ∈ A, (if p ∈ B then L / (B.card : ℝ) else 0) • f p = (B.card : ℝ)⁻¹ • ∑ p ∈ A with p ∈ B, f p := by
  rw [smul_sum, smul_sum, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hL]
  · rw [zero_smul, smul_zero]

variable {U : TrainSetup Z Θ V K b} {T : ℕ} (h : U.Regular T) (hL : ((K : ℝ) - 1) * b ≠ 0)

theorem spec_pgrad (t : ℕ) (z : Z) (r : Reg T Θ) :
    (U.spec h).pgrad t z r = -Reg.put (t + 1) (gradient (U.loss z) (U.opt.param (U.opt.regState r t))) := by
  unfold LSpec.pgrad
  have h1 : (U.spec h).read z = ContinuousLinearMap.id ℝ (Reg T Θ) := rfl
  rw [h1, ContinuousLinearMap.adjoint_id]
  rfl

theorem spec_query (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : (U.spec h).query x k D t = (U.spec h).theta x k D t := by
  have h1 : (U.spec h).query x k D t = ∑ u ∈ range (t + 1), (if u = t then (1 : ℝ) else 0) • (U.spec h).theta x k D u := rfl
  rw [h1, sum_ite_last, one_smul]

include hL in
/-- One step of training on the register: write the average batch gradient into the slot of this step. -/
theorem spec_theta_succ (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (U.spec h).theta x k D (t + 1) = (U.spec h).theta x k D t
      + Reg.put (t + 1) (U.batchGrad x k D t (U.opt.param (U.opt.regState ((U.spec h).theta x k D t) t))) := by
  set S := U.spec h with hS
  have hA : ∑ τ ∈ range (t + 1), S.α t τ • S.theta x k D τ = S.theta x k D t := by
    have h1 : ∑ τ ∈ range (t + 1), S.α t τ • S.theta x k D τ = ∑ τ ∈ range (t + 1), (if τ = t then (1 : ℝ) else 0) • S.theta x k D τ := rfl
    rw [h1, sum_ite_last, one_smul]
  have hB : ∑ τ ∈ range (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ p ∈ GDSpec.trainPts k D, S.wt k τ p • S.pgrad τ (x p) (S.query x k D τ)
      = -Reg.put (t + 1) (U.batchGrad x k D t (U.opt.param (U.opt.regState (S.theta x k D t) t))) := by
    rw [Finset.sum_eq_single t]
    · have h1 : S.β t t = 1 := ite_eq_left rfl
      have h2 : ∀ p, S.wt k t p • S.pgrad t (x p) (S.query x k D t)
          = -Reg.put (t + 1) ((if p ∈ U.batch k t then ((K : ℝ) - 1) * b / ((U.batch k t).card : ℝ) else 0)
              • gradient (U.loss (x p)) (U.opt.param (U.opt.regState (S.theta x k D t) t))) := fun p => by
        rw [spec_pgrad, spec_query, smul_neg, map_smul]
        rfl
      simp only [h1, h2]
      rw [sum_neg_distrib, ← map_sum, smul_neg, ← map_smul, one_div, sum_batch_wt hL]
      rfl
    · intro τ _ hτ
      have h1 : S.β t τ = 0 := ite_eq_right hτ
      rw [h1, zero_div, zero_smul]
    · intro h1
      exact absurd (mem_range.2 (Nat.lt_succ_self t)) h1
  rw [LSpec.theta_succ, hA, hB, sub_neg_eq_add]

include hL in
/-- **The register along training**: the initial parameters, then the gradients fed so far, then zeros. -/
theorem spec_theta_slots (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) :
    Reg.slot 0 ((U.spec h).theta x k D t) = U.init k ∧
      (∀ τ < t, Reg.slot (τ + 1) ((U.spec h).theta x k D t) = U.batchGrad x k D τ (U.theta x k D τ)) ∧
      (∀ τ, t ≤ τ → Reg.slot (τ + 1) ((U.spec h).theta x k D t) = 0) := by
  induction t with
  | zero =>
    have h0 : (U.spec h).theta x k D 0 = Reg.put 0 (U.init k) := LSpec.theta_zero _ x k D
    refine ⟨?_, fun τ hτ => absurd hτ (Nat.not_lt_zero _), fun τ _ => ?_⟩
    · rw [h0, Reg.slot_put _ (Nat.succ_pos _), ite_eq_left rfl]
    · rw [h0, Reg.slot_put _ (Nat.succ_pos _), ite_eq_right (Nat.succ_ne_zero _)]
  | succ t ih =>
    obtain ⟨i0, i1, i2⟩ := ih (Nat.le_of_succ_le ht)
    have hs : U.opt.regState ((U.spec h).theta x k D t) t = U.state x k D t := by
      rw [state_eq_unroll]
      unfold Optimizer.regState
      rw [i0]
      exact U.opt.unroll_congr _ i1
    have h1 := spec_theta_succ h hL x k D t
    rw [hs] at h1
    have ht' : t + 1 < T + 1 := Nat.succ_lt_succ ht
    refine ⟨?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · rw [h1, map_add, i0, Reg.slot_put _ ht', ite_eq_right (Nat.succ_ne_zero _).symm, add_zero]
    · rw [h1, map_add, Reg.slot_put _ ht']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hτ with h2 | rfl
      · rw [i1 τ h2, ite_eq_right (by omega), add_zero]
      · rw [i2 τ le_rfl, ite_eq_left rfl, zero_add]
        rfl
    · rw [h1, map_add, Reg.slot_put _ ht', i2 τ (by omega), ite_eq_right (by omega), add_zero]

include hL in
/-- **Same training run**: the optimizer state computed from the register is the state of the run, for every deletion set. -/
theorem spec_state (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) :
    U.opt.regState ((U.spec h).theta x k D t) t = U.state x k D t := by
  obtain ⟨i0, i1, -⟩ := spec_theta_slots h hL x k D ht
  rw [state_eq_unroll]
  unfold Optimizer.regState
  rw [i0]
  exact U.opt.unroll_congr _ i1

include hL in
/-- **Same `K`-fold procedure.** -/
theorem spec_phi : (U.spec h).phi T = U.phi T := by
  funext x k D ζ
  show U.score ζ (U.opt.param (U.opt.regState ((U.spec h).theta x k D T) T)) = _
  rw [spec_state h hL x k D le_rfl]
  rfl

/-! ### Tangents -/

omit [BorelSpace Θ] in
include h in
theorem regState_diff {t : ℕ} (ht : t ≤ T) : Differentiable ℝ fun r : Reg T Θ => U.opt.regState r t := (h.state_smooth t ht).differentiable (by simp)

omit [BorelSpace Θ] in
include h in
theorem start_diff : Differentiable ℝ U.opt.start := by
  have h1 : U.opt.start = (fun r : Reg T Θ => U.opt.regState r 0) ∘ Reg.put 0 := by
    funext θ
    show _ = U.opt.start (Reg.slot 0 (Reg.put 0 θ))
    rw [Reg.slot_put _ (Nat.succ_pos _), ite_eq_left rfl]
  rw [h1]
  exact (regState_diff h (Nat.zero_le _)).comp (Reg.put 0).differentiable

omit [BorelSpace Θ] in
include h in
/-- The derivative of the state with respect to the register obeys the optimizer's own update. -/
theorem fderiv_regState_succ {t : ℕ} (ht : t < T) (r d : Reg T Θ) :
    fderiv ℝ (fun r : Reg T Θ => U.opt.regState r (t + 1)) r d
      = fderiv ℝ (fun p : V × Θ => U.opt.step t p.1 p.2) (U.opt.regState r t, Reg.slot (t + 1) r)
          (fderiv ℝ (fun r : Reg T Θ => U.opt.regState r t) r d, Reg.slot (t + 1) d) := by
  have h1 : HasFDerivAt (fun r : Reg T Θ => (U.opt.regState r t, Reg.slot (t + 1) r))
      ((fderiv ℝ (fun r : Reg T Θ => U.opt.regState r t) r).prod (Reg.slot (t + 1))) r :=
    ((regState_diff h ht.le r).hasFDerivAt).prodMk (Reg.slot (t + 1)).hasFDerivAt
  have h2 := (h.step_diff t ht r).hasFDerivAt.comp r h1
  have h3 : (fun r : Reg T Θ => U.opt.regState r (t + 1)) = (fun p : V × Θ => U.opt.step t p.1 p.2) ∘ fun r : Reg T Θ => (U.opt.regState r t, Reg.slot (t + 1) r) := rfl
  rw [h3, h2.fderiv]
  rfl

omit [BorelSpace Θ] in
include h in
theorem fderiv_regState_zero (r d : Reg T Θ) (hd : Reg.slot 0 d = 0) : fderiv ℝ (fun r : Reg T Θ => U.opt.regState r 0) r d = 0 := by
  have h1 : (fun r : Reg T Θ => U.opt.regState r 0) = U.opt.start ∘ Reg.slot 0 := rfl
  have h2 := (start_diff h (Reg.slot 0 r)).hasFDerivAt.comp r (Reg.slot (T := T) (Θ := Θ) 0).hasFDerivAt
  rw [h1, h2.fderiv, ContinuousLinearMap.comp_apply, hd, map_zero]

theorem spec_hess {t : ℕ} (ht : t < T) (z : Z) (r d : Reg T Θ) :
    (U.spec h).hess t z r d = -Reg.put (t + 1) (fderiv ℝ (gradient (U.loss z)) (U.opt.param (U.opt.regState r t))
      (U.opt.param (fderiv ℝ (fun r : Reg T Θ => U.opt.regState r t) r d))) := by
  have hg : Differentiable ℝ (gradient (U.loss z)) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ (U.loss z)) := (contDiff_infty_iff_fderiv.1 (h.loss_smooth z)).2
    exact ((InnerProductSpace.toDual ℝ Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable).comp (h1.differentiable (by simp))
  have h1 : (U.spec h).pgrad t z = (-Reg.put (T := T) (Θ := Θ) (t + 1)) ∘ gradient (U.loss z) ∘ U.opt.param ∘ fun r : Reg T Θ => U.opt.regState r t := by
    funext r
    rw [spec_pgrad]
    rfl
  have h2 := (-Reg.put (T := T) (Θ := Θ) (t + 1)).hasFDerivAt.comp r ((hg _).hasFDerivAt.comp r
    (U.opt.param.hasFDerivAt.comp r (regState_diff h ht.le r).hasFDerivAt))
  unfold LSpec.hess
  rw [h1, h2.fderiv]
  rfl

include hL in
/-- One step of the tangent on the register. -/
theorem spec_tan_succ (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) {t : ℕ} (ht : t < T) :
    (U.spec h).tan x k R j (t + 1) = (U.spec h).tan x k R j t
      + Reg.put (t + 1) (U.batchTan x k R j t
          (U.opt.param (fderiv ℝ (fun r : Reg T Θ => U.opt.regState r t) ((U.spec h).theta x k ∅ t) ((U.spec h).tan x k R j t)))) := by
  set S := U.spec h with hS
  have hs : U.opt.param (U.opt.regState (S.theta x k ∅ t) t) = U.theta x k ∅ t := by rw [spec_state h hL x k ∅ ht.le]; rfl
  have hA : ∑ r ∈ range (t + 1), S.α t r • S.tan x k R j r = S.tan x k R j t := by
    have h1 : ∑ τ ∈ range (t + 1), S.α t τ • S.tan x k R j τ = ∑ τ ∈ range (t + 1), (if τ = t then (1 : ℝ) else 0) • S.tan x k R j τ := rfl
    rw [h1, sum_ite_last, one_smul]
  have hG : ∑ u ∈ range (t + 1), S.γ t u • S.tan x k R j u = S.tan x k R j t := by
    have h1 : ∑ τ ∈ range (t + 1), S.γ t τ • S.tan x k R j τ = ∑ τ ∈ range (t + 1), (if τ = t then (1 : ℝ) else 0) • S.tan x k R j τ := rfl
    rw [h1, sum_ite_last, one_smul]
  rw [LSpec.tan_succ, hA, Finset.sum_eq_single t]
  · have h1 : S.β t t = 1 := ite_eq_left rfl
    set ϑ := U.opt.param (fderiv ℝ (fun r : Reg T Θ => U.opt.regState r t) (S.theta x k ∅ t) (S.tan x k R j t)) with hϑ
    have h2 : ∀ p, S.wt k t p • S.hess t (x p) (S.query x k ∅ t) (∑ u ∈ range (t + 1), S.γ t u • S.tan x k R j u)
        = -Reg.put (t + 1) ((if p ∈ U.batch k t then ((K : ℝ) - 1) * b / ((U.batch k t).card : ℝ) else 0)
            • fderiv ℝ (gradient (U.loss (x p))) (U.theta x k ∅ t) ϑ) := fun p => by
      rw [hG, spec_query, spec_hess h ht, hs, smul_neg, map_smul]
      rfl
    have h3 : S.wt k t j • S.pgrad t (x j) (S.query x k ∅ t)
        = -Reg.put (t + 1) ((if j ∈ U.batch k t then ((K : ℝ) - 1) * b / ((U.batch k t).card : ℝ) else 0) • gradient (U.loss (x j)) (U.theta x k ∅ t)) := by
      rw [spec_query, spec_pgrad, hs, smul_neg, map_smul]
      rfl
    simp only [h1, h2, h3]
    rw [sum_neg_distrib, ← map_sum, ← neg_add, ← map_add, smul_neg, ← map_smul, sub_neg_eq_add, one_div, smul_add, sum_batch_wt hL]
    congr 2
    unfold batchTan
    rw [smul_add]
    congr 1
    split_ifs
    · rw [smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hL]
    · rw [zero_smul, smul_zero, smul_zero]
  · intro τ _ hτ
    have h1 : S.β t τ = 0 := ite_eq_right hτ
    rw [h1, zero_div, zero_smul]
  · intro h1
    exact absurd (mem_range.2 (Nat.lt_succ_self t)) h1

omit [BorelSpace Θ] in
include h in
/-- If a register and a direction carry the run and its derivative up to step `t`, the state and its derivative are those of the run. -/
theorem fderiv_regState_eq_tangent (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) {r d : Reg T Θ}
    (hr0 : Reg.slot 0 r = U.init k) (hd0 : Reg.slot 0 d = 0) {t : ℕ} (ht : t ≤ T)
    (hr : ∀ τ < t, Reg.slot (τ + 1) r = U.batchGrad x k ∅ τ (U.theta x k ∅ τ))
    (hd : ∀ τ < t, Reg.slot (τ + 1) d = U.batchTan x k R j τ (U.opt.param (U.tangent x k R j τ))) :
    fderiv ℝ (fun r : Reg T Θ => U.opt.regState r t) r d = U.tangent x k R j t := by
  induction t with
  | zero => exact fderiv_regState_zero h r d hd0
  | succ t ih =>
    have h1 : U.opt.regState r t = U.state x k ∅ t := by
      rw [state_eq_unroll]
      unfold Optimizer.regState
      rw [hr0]
      exact U.opt.unroll_congr _ fun τ hτ => hr τ (hτ.trans (Nat.lt_succ_self t))
    rw [fderiv_regState_succ h ht, ih (Nat.le_of_succ_le ht) (fun τ hτ => hr τ (hτ.trans (Nat.lt_succ_self t)))
      (fun τ hτ => hd τ (hτ.trans (Nat.lt_succ_self t))), h1, hr t (Nat.lt_succ_self t), hd t (Nat.lt_succ_self t), tangent_succ]

include hL in
/-- **The tangent on the register**: nothing in the slot of the initial parameters, then the derivatives of the gradients fed so far, then zeros. -/
theorem spec_tan_slots (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) {t : ℕ} (ht : t ≤ T) :
    Reg.slot 0 ((U.spec h).tan x k R j t) = 0 ∧
      (∀ τ < t, Reg.slot (τ + 1) ((U.spec h).tan x k R j t) = U.batchTan x k R j τ (U.opt.param (U.tangent x k R j τ))) ∧
      (∀ τ, t ≤ τ → Reg.slot (τ + 1) ((U.spec h).tan x k R j t) = 0) := by
  induction t with
  | zero =>
    have h0 : (U.spec h).tan x k R j 0 = 0 := LSpec.tan_zero _ x k R j
    exact ⟨by rw [h0, map_zero], fun τ hτ => absurd hτ (Nat.not_lt_zero _), fun τ _ => by rw [h0, map_zero]⟩
  | succ t ih =>
    obtain ⟨i0, i1, i2⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨j0, j1, -⟩ := spec_theta_slots h hL x k ∅ (Nat.le_of_succ_le ht)
    have h1 := spec_tan_succ h hL x k R j (Nat.lt_of_succ_le ht)
    rw [fderiv_regState_eq_tangent h x k R j j0 i0 (Nat.le_of_succ_le ht) j1 i1] at h1
    have ht' : t + 1 < T + 1 := Nat.succ_lt_succ ht
    refine ⟨?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · rw [h1, map_add, i0, Reg.slot_put _ ht', ite_eq_right (Nat.succ_ne_zero _).symm, add_zero]
    · rw [h1, map_add, Reg.slot_put _ ht']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hτ with h2 | rfl
      · rw [i1 τ h2, ite_eq_right (by omega), add_zero]
      · rw [i2 τ le_rfl, ite_eq_left rfl, zero_add]
    · rw [h1, map_add, Reg.slot_put _ ht', i2 τ (by omega), ite_eq_right (by omega), add_zero]

include hL in
/-- **Same tangent**: the derivative of the state along the register tangent is the tangent propagated through the optimizer. -/
theorem spec_tangent (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) :
    fderiv ℝ (fun r : Reg T Θ => U.opt.regState r T) ((U.spec h).theta x k ∅ T) ((U.spec h).tan x k R j T) = U.tangent x k R j T := by
  obtain ⟨i0, i1, -⟩ := spec_tan_slots h hL x k R j le_rfl
  obtain ⟨j0, j1, -⟩ := spec_theta_slots h hL x k ∅ le_rfl
  exact fderiv_regState_eq_tangent h x k R j j0 i0 le_rfl j1 i1

include hL in
/-- **Same table of readings, entry by entry.** -/
theorem spec_dfold : (U.spec h).dfold T = U.table T := by
  funext x a i j
  unfold LSpec.dfold table
  by_cases hij : i.1 = j.1
  · simp only [hij, ite_true]
  · simp only [hij, ite_false]
    set r := (U.spec h).theta x i.1 ∅ T with hr
    set R := univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1
    have h0 : U.opt.param (U.opt.regState r T) = U.theta x i.1 ∅ T := by rw [hr, spec_state h hL x i.1 ∅ le_rfl]; rfl
    have hsd : Differentiable ℝ (U.score (x i)) := (h.score_smooth (x i)).differentiable (by simp)
    have h1 : HasFDerivAt ((U.spec h).loss (x i)) ((fderiv ℝ (U.score (x i)) (U.opt.param (U.opt.regState r T))).comp
        (U.opt.param.comp (fderiv ℝ (fun r : Reg T Θ => U.opt.regState r T) r))) r :=
      (hsd _).hasFDerivAt.comp r (U.opt.param.hasFDerivAt.comp r (regState_diff h le_rfl r).hasFDerivAt)
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply, h1.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, spec_tangent h hL, h0]

end spec

end TrainSetup

end CVNet
