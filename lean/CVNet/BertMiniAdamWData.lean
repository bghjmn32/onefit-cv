import CVNet.BertMiniAdamWExample
/-! # In the BERT-Mini example the trained model depends on the data

The example of `BertMiniAdamWExample` is not a model that ignores its training set. `bert_mini_example_learns`: after one full-batch AdamW step with a positive learning rate, the bias of class `0` is larger when all labels are `0`
than when all labels are `1`. -/

open MeasureTheory Finset Function

namespace CVNet

/-- A coordinate of the gradient is the derivative along the coordinate axis. -/
theorem gradient_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {F : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι} (hF : DifferentiableAt ℝ F θ) (i : ι) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (θ + t • EuclideanSpace.single i 1)) d 0) : gradient F θ i = d := by
  have h1 : HasDerivAt (fun t : ℝ => θ + t • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add θ
  have h2 : HasFDerivAt F (fderiv ℝ F θ) (θ + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact hF.hasFDerivAt
  have h3 := (h2.comp_hasDerivAt (0 : ℝ) h1).unique h
  rw [← h3]
  have h4 : gradient F θ i = inner ℝ (gradient F θ) (EuclideanSpace.single i (1 : ℝ)) := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [h4]
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-- At the checkpoint, the derivative of the cross-entropy with respect to the bias of class `0` is `3/4 - 1` for label `0` and `3/4` for label `1`: predicted probability minus indicator. -/
theorem coinInit_grad_bias (N : ℕ) (ce : Bool) (s : TfSide (bertMini N 2)) (y : Fin 2) :
    gradient ((tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).loss (bertMiniBase N 2) (s, y)) (coinInit N) (biasIx N) = 3 / 4 - if y.1 = 0 then 1 else 0 := by
  classical
  refine gradient_coord ((((tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).loss_temp.1 (bertMiniBase N 2, (s, y))).differentiable (by simp)) _) (biasIx N) ?_
  have h1 : ∀ t : ℝ, (tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).loss (bertMiniBase N 2) (s, y) (coinInit N + t • EuclideanSpace.single (biasIx N) 1)
      = Real.log (3 * Real.exp t + 1) - if y.1 = 0 then Real.log 3 + t else 0 := fun t => by
    have h2 : ∀ a : Fin 2, tfScores (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (coinInit N + t • EuclideanSpace.single (biasIx N) 1) s a = if a.1 = 0 then Real.log 3 + t else 0 := fun a => by
      rw [bertMini_scores_of_headW N _ (fun a i => ?_) s a]
      · by_cases ha : a.1 = 0
        · have e : (.inr (.inr (.inl (.headB a))) : (bertMiniPlan N 2).Ix) = biasIx N := congrArg (fun a : Fin 2 => (.inr (.inr (.inl (.headB a))) : (bertMiniPlan N 2).Ix)) (Fin.ext ha)
          rw [e, PiLp.add_apply, PiLp.smul_apply, coinInit_bias, PiLp.single_apply, ite_eq_left rfl, ite_eq_left ha, smul_eq_mul, mul_one]
        · have e : (.inr (.inr (.inl (.headB a))) : (bertMiniPlan N 2).Ix) ≠ biasIx N := fun h => ha (by
            have h3 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
            have h4 := TfIx.headB.inj h3
            exact congrArg Fin.val h4)
          rw [PiLp.add_apply, PiLp.smul_apply, coinInit_zero N _ e, PiLp.single_apply, ite_eq_right e, ite_eq_right ha, smul_zero, add_zero]
      · have e : (.inr (.inr (.inl (.headW a i))) : (bertMiniPlan N 2).Ix) ≠ biasIx N := fun h => by
          have h3 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
          cases h3
        rw [PiLp.add_apply, PiLp.smul_apply, coinInit_zero N _ e, PiLp.single_apply, ite_eq_right e, smul_zero, add_zero]
    show ceLoss y (tfScores (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (coinInit N + t • EuclideanSpace.single (biasIx N) 1) s) = _
    have h3 : tfScores (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (coinInit N + t • EuclideanSpace.single (biasIx N) 1) s = fun a : Fin 2 => if a.1 = 0 then Real.log 3 + t else 0 := funext h2
    rw [h3]
    unfold ceLoss lse
    congr 1
    show Real.log (∑ a : Fin 2, Real.exp (if a.1 = 0 then Real.log 3 + t else 0)) = _
    rw [Fin.sum_univ_two]
    have h4 : Real.exp (Real.log 3 + t) = 3 * Real.exp t := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    simp [h4]
  have h5 : HasDerivAt (fun t : ℝ => Real.log (3 * Real.exp t + 1)) (3 / 4) 0 := by
    have h6 : HasDerivAt (fun t : ℝ => 3 * Real.exp t + 1) (3 * Real.exp 0) 0 := ((Real.hasDerivAt_exp 0).const_mul 3).add_const 1
    have h7 := h6.log (by positivity)
    convert h7 using 1
    rw [Real.exp_zero]
    norm_num
  have h8 : HasDerivAt (fun t : ℝ => if y.1 = 0 then Real.log 3 + t else 0) (if y.1 = 0 then 1 else 0) 0 := by
    split_ifs
    · exact (hasDerivAt_id (0 : ℝ)).const_add (Real.log 3)
    · exact hasDerivAt_const _ _
  exact (h5.sub h8).congr_of_eventuallyEq (Filter.Eventually.of_forall h1)

/-- **The trained model depends on the data.** One full-batch AdamW step from the checkpoint with a positive learning rate: the bias of class `0` is smaller when all labels are `1` than when all labels are `0`. -/
theorem bert_mini_example_learns (N : ℕ) (s : TfSide (bertMini N 2)) (ce : Bool) {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) (q : AdamWHP (bertMiniPlan N 2).Ix) (hlr : 0 < q.lr 0) (h₁ : q.β₁ < 1)
    (h₂ : q.β₂ < 1) (k : Fin K) :
    let U := tfAdamW (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) ε q (fun _ => coinInit N) (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅)
    U.theta (fun _ => (s, (1 : Fin 2))) k ∅ 1 (biasIx N) < U.theta (fun _ => (s, (0 : Fin 2))) k ∅ 1 (biasIx N) := by
  intro U
  have hcard : (0 : ℝ) < (GDSpec.trainPts k (∅ : Finset (Pt K b))).card := by
    rw [card_trainPts_empty]
    have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have step : ∀ y : Fin 2, U.theta (fun _ => (s, y)) k ∅ 1 (biasIx N) = Real.log 3 - q.lr 0 * ((3 / 4 - if y.1 = 0 then 1 else 0) / √((3 / 4 - if y.1 = 0 then 1 else 0) ^ 2 + ε ^ 2)
      + q.wd 0 * q.mask (biasIx N) * Real.log 3) := fun y => by
    have run := (tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).adamW_run_deleted (bertMiniBase N 2) (ε := ε) (q := q) (fun _ => coinInit N)
      (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅) (T := 1) (fun _ => (s, y)) k ∅
    have hg : U.batchGrad (fun _ => (s, y)) k ∅ 0 (coinInit N) (biasIx N) = 3 / 4 - if y.1 = 0 then 1 else 0 := by
      have h1 : U.batchGrad (fun _ => (s, y)) k ∅ 0 (coinInit N) = gradient ((tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).loss (bertMiniBase N 2) (s, y)) (coinInit N) := by
        show ((GDSpec.trainPts k (∅ : Finset (Pt K b))).card : ℝ)⁻¹ • ∑ p ∈ GDSpec.trainPts k ∅ with p ∈ GDSpec.trainPts k (∅ : Finset (Pt K b)), gradient (U.loss (s, y)) (coinInit N) = _
        rw [filter_trainPts_of_subset Subset.rfl, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul]
        rfl
      rw [h1]
      exact coinInit_grad_bias N ce s y
    have e0 := run.theta_zero
    have em := run.m_succ 0 one_pos (biasIx N)
    have ev := run.v_succ 0 one_pos (biasIx N)
    have eθ := run.theta_succ 0 one_pos (biasIx N)
    simp only [run.m_zero, run.v_zero, e0] at em ev eθ
    have hg' : ((tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).adamW (bertMiniBase N 2) ε q (fun _ => coinInit N) (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅)).batchGrad
        (fun _ => (s, y)) k ∅ 0 (coinInit N) (biasIx N) = 3 / 4 - if y.1 = 0 then 1 else 0 := hg
    rw [hg'] at em ev
    rw [em, ev, coinInit_bias] at eθ
    refine eθ.trans ?_
    have b1 : (1 : ℝ) - q.β₁ ≠ 0 := by linarith
    have b2 : (1 : ℝ) - q.β₂ ≠ 0 := by linarith
    have z1 : (0 : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (biasIx N) = 0 := rfl
    rw [z1, zero_add, pow_one, pow_one, mul_zero, mul_zero, zero_add, zero_add, mul_div_cancel_left₀ _ b1, mul_div_cancel_left₀ _ b2]
  rw [step 1, step 0]
  have p1 : 0 < (3 / 4 : ℝ) / √((3 / 4) ^ 2 + ε ^ 2) := by positivity
  have p0 : ((3 / 4 : ℝ) - 1) / √((3 / 4 - 1) ^ 2 + ε ^ 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have c1 : (if ((1 : Fin 2)).1 = 0 then (1 : ℝ) else 0) = 0 := rfl
  have c0 : (if ((0 : Fin 2)).1 = 0 then (1 : ℝ) else 0) = 1 := rfl
  rw [c1, c0, sub_zero]
  have h9 := mul_lt_mul_of_pos_left (p0.trans p1) hlr
  rw [mul_add, mul_add]
  linarith

end CVNet
