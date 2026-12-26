import PubRecord.TangP
/-! # The table of the difference is the difference of the tables -/
open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

section
variable {Z Θ₁ E₁ Θ₂ E₂ : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ₁] [InnerProductSpace ℝ Θ₁] [FiniteDimensional ℝ Θ₁] [MeasurableSpace Θ₁] [BorelSpace Θ₁]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup Θ₂] [InnerProductSpace ℝ Θ₂] [FiniteDimensional ℝ Θ₂] [MeasurableSpace Θ₂] [BorelSpace Θ₂]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {K b : ℕ}
variable (S₁ : GDSpec Z Θ₁ E₁ K b) (S₂ : GDSpec Z Θ₂ E₂ K b) (T₁ : ℕ) (H : Z → WithLp 2 (E₁ × E₂) → ℝ)
  (hH : Measurable (Function.uncurry H)) (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b)

/-- Tangent of the source `j` after putting both rules side by side. -/
noncomputable abbrev pTan (t : ℕ) : WithLp 2 (Θ₁ × Θ₂) :=
  tpt (pairM S₁ S₂ T₁ H hH) w x k G (fun t => mforce (pairM S₁ S₂ T₁ H hH) x k t j) t

lemma pTan_eq (t : ℕ) : pTan S₁ S₂ T₁ H hH w x k G j t
    = ∑ r ∈ range t, (pairM S₁ S₂ T₁ H hH).coef t r • (w • mcurv (pairM S₁ S₂ T₁ H hH) x k G r (pTan S₁ S₂ T₁ H hH w x k G j r)
        + mforce (pairM S₁ S₂ T₁ H hH) x k r j) :=
  tpt_eq _ _ _ _ _ _ _

variable (h₁ : ∀ z, Differentiable ℝ (S₁.grad z)) (h₂ : ∀ z, Differentiable ℝ (S₂.grad z))

include h₁ in
lemma pTan_step_lt {r : ℕ} (hr : r < T₁) (ϑ : WithLp 2 (Θ₁ × Θ₂)) :
    w • mcurv (pairM S₁ S₂ T₁ H hH) x k G r ϑ + mforce (pairM S₁ S₂ T₁ H hH) x k r j
      = Two.inl Θ₁ Θ₂ (w • S₁.curv x k G r ϑ.fst + S₁.force x k r j) := by
  rw [pair_curv_lt S₁ S₂ T₁ H hH x k G h₁ hr, pair_force_lt S₁ S₂ T₁ H hH x k hr, map_add, map_smul]
include h₂ in
lemma pTan_step_ge (i : ℕ) (ϑ : WithLp 2 (Θ₁ × Θ₂)) :
    w • mcurv (pairM S₁ S₂ T₁ H hH) x k G (T₁ + i) ϑ + mforce (pairM S₁ S₂ T₁ H hH) x k (T₁ + i) j
      = Two.inr Θ₁ Θ₂ (w • S₂.curv x k G i ϑ.snd + S₂.force x k i j) := by
  rw [pair_curv_ge S₁ S₂ T₁ H hH x k G h₂ i, pair_force_ge S₁ S₂ T₁ H hH x k i, map_add, map_smul]

include h₁ in
theorem pTan_fst {t : ℕ} (ht : t ≤ T₁) : (pTan S₁ S₂ T₁ H hH w x k G j t).fst = (S₁.tan w x k G j t).1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [pTan_eq, tan_unroll S₁, Two.fst_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr1 : r < t := mem_range.mp hr
    have hr2 : r < T₁ := lt_of_lt_of_le hr1 ht
    rw [pTan_step_lt S₁ S₂ T₁ H hH w x k G j h₁ hr2]
    show (pairM S₁ S₂ T₁ H hH).coef t r • (w • S₁.curv x k G r (pTan S₁ S₂ T₁ H hH w x k G j r).fst + S₁.force x k r j) = _
    rw [ih r hr1 hr2.le]
    simp only [pairM, hr2, ite_true, min_eq_left ht]

include h₁ h₂ in
theorem pTan_snd (m : ℕ) : (pTan S₁ S₂ T₁ H hH w x k G j (T₁ + m)).snd = (S₂.tan w x k G j m).1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [pTan_eq, tan_unroll S₂, Two.snd_sum, sum_range_add]
    have h2 : ∑ r ∈ range T₁, ((pairM S₁ S₂ T₁ H hH).coef (T₁ + m) r •
        (w • mcurv (pairM S₁ S₂ T₁ H hH) x k G r (pTan S₁ S₂ T₁ H hH w x k G j r) + mforce (pairM S₁ S₂ T₁ H hH) x k r j)).snd = 0 := by
      refine sum_eq_zero fun r hr => ?_
      rw [pTan_step_lt S₁ S₂ T₁ H hH w x k G j h₁ (mem_range.mp hr)]
      exact smul_zero _
    rw [h2, zero_add]
    refine sum_congr rfl fun r hr => ?_
    rw [pTan_step_ge S₁ S₂ T₁ H hH w x k G j h₂]
    show (pairM S₁ S₂ T₁ H hH).coef (T₁ + m) (T₁ + r) •
      (w • S₂.curv x k G r (pTan S₁ S₂ T₁ H hH w x k G j (T₁ + r)).snd + S₂.force x k r j) = _
    rw [ih r (mem_range.mp hr)]
    have h3 : ¬ T₁ + r < T₁ := by omega
    simp only [pairM, h3, ite_false, Nat.add_sub_cancel_left]

include h₁ h₂ in
theorem pTan_fst_after (m : ℕ) : (pTan S₁ S₂ T₁ H hH w x k G j (T₁ + m)).fst = (S₁.tan w x k G j T₁).1 := by
  rw [pTan_eq, tan_unroll S₁, Two.fst_sum, sum_range_add]
  have hmin : min (T₁ + m) T₁ = T₁ := min_eq_right (Nat.le_add_right _ _)
  have h2 : ∑ r ∈ range m, ((pairM S₁ S₂ T₁ H hH).coef (T₁ + m) (T₁ + r) •
      (w • mcurv (pairM S₁ S₂ T₁ H hH) x k G (T₁ + r) (pTan S₁ S₂ T₁ H hH w x k G j (T₁ + r))
        + mforce (pairM S₁ S₂ T₁ H hH) x k (T₁ + r) j)).fst = 0 := by
    refine sum_eq_zero fun r _ => ?_
    rw [pTan_step_ge S₁ S₂ T₁ H hH w x k G j h₂]
    exact smul_zero _
  rw [h2, add_zero]
  refine sum_congr rfl fun r hr => ?_
  have hr2 : r < T₁ := mem_range.mp hr
  rw [pTan_step_lt S₁ S₂ T₁ H hH w x k G j h₁ hr2]
  show (pairM S₁ S₂ T₁ H hH).coef (T₁ + m) r • (w • S₁.curv x k G r (pTan S₁ S₂ T₁ H hH w x k G j r).fst + S₁.force x k r j) = _
  rw [pTan_fst S₁ S₂ T₁ H hH w x k G j h₁ hr2.le]
  simp only [pairM, hr2, ite_true, hmin]
end

theorem fderiv_sub_two {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {f : E₁ → ℝ} {g : E₂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (e v : WithLp 2 (E₁ × E₂)) :
    fderiv ℝ (fun e : WithLp 2 (E₁ × E₂) => f e.fst - g e.snd) e v = fderiv ℝ f e.fst v.fst - fderiv ℝ g e.snd v.snd := by
  have h1 : HasFDerivAt (fun e : WithLp 2 (E₁ × E₂) => f (Two.fstL E₁ E₂ e))
      ((fderiv ℝ f (Two.fstL E₁ E₂ e)).comp (Two.fstL E₁ E₂)) e := (hf _).hasFDerivAt.comp _ (Two.fstL E₁ E₂).hasFDerivAt
  have h2 : HasFDerivAt (fun e : WithLp 2 (E₁ × E₂) => g (Two.sndL E₁ E₂ e))
      ((fderiv ℝ g (Two.sndL E₁ E₂ e)).comp (Two.sndL E₁ E₂)) e := (hg _).hasFDerivAt.comp _ (Two.sndL E₁ E₂).hasFDerivAt
  have h3 := (h1.sub h2).fderiv
  exact congrArg (fun L : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ => L v) h3

universe u
theorem diff_dtil {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) (w : ℝ) (all : Bool) (x : Pt κ₁.K J.b → J.Z)
    (a : Fin κ₁.K → Finset (Fin J.b)) (i j : Pt κ₁.K J.b) :
    J.toInstDiff.S.dtil (κ₁.duel κ₂).T w all x a i j
      = J.S.dtil κ₁.T w all x a i j - J.S'.dtil κ₂.T w all x a i j := by
  have g1 : ∀ z, Differentiable ℝ (J.S.grad z) := fun z => (J.hyp.grad_smooth z).differentiable (by norm_num)
  have g2 : ∀ z, Differentiable ℝ (J.S'.grad z) := fun z => (J.hyp'.grad_smooth z).differentiable (by norm_num)
  have s1 : ∀ z, Differentiable ℝ (J.S.score z) := fun z => (J.hyp.score_smooth z).differentiable (by norm_num)
  have s2 : ∀ z, Differentiable ℝ (J.S'.score z) := fun z => (J.hyp'.score_smooth z).differentiable (by norm_num)
  have hs : ∀ z, Differentiable ℝ (J.subScore z) := fun z => (J.subScore_hyp.smooth z).differentiable (by norm_num)
  have h0 : J.toInstDiff.S.dtil (κ₁.duel κ₂).T w all x a i j
      = ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).toGD (κ₁.T + κ₂.T) (swt (κ₁.T + κ₂.T)) (swt_meas (κ₁.T + κ₂.T))).dtil
          (κ₁.T + κ₂.T) w all x a i j := rfl
  rw [h0, toGD_dtil (pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas) (swt_meas (κ₁.T + κ₂.T)) (swt_switch (κ₁.T + κ₂.T))
    (fun r => (swt_smooth (κ₁.T + κ₂.T) r).differentiable (by norm_num))
    (fun t z => pair_grad_diff J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas g1 g2 t z) hs w all x a i j]
  unfold GDSpec.dtil
  by_cases hij : i.1 = j.1
  · simp only [hij, ite_true, sub_zero]
  · simp only [hij, ite_false]
    refine (fderiv_sub_two (s1 (x i)) (s2 (x i)) _ _).trans ?_
    have e1 : ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).read (x i)
        ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).pt x i.1 ∅ (κ₁.T + κ₂.T))).fst = J.S.read (x i) (J.S.par x i.1 ∅ κ₁.T) := by
      show J.S.read (x i) ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).pt x i.1 ∅ (κ₁.T + κ₂.T)).fst = _
      rw [pairM_pt_fst_after]
    have e2 : ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).read (x i)
        ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).pt x i.1 ∅ (κ₁.T + κ₂.T))).snd = J.S'.read (x i) (J.S'.par x i.1 ∅ κ₂.T) := by
      show J.S'.read (x i) ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).pt x i.1 ∅ (κ₁.T + κ₂.T)).snd = _
      rw [pairM_pt_snd]
    have e3 : ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).read (x i)
        (pTan J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas w x i.1 (remSet all a j.1) j (κ₁.T + κ₂.T))).fst
        = J.S.read (x i) (J.S.tan w x i.1 (remSet all a j.1) j κ₁.T).1 := by
      show J.S.read (x i) (pTan J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas w x i.1 (remSet all a j.1) j (κ₁.T + κ₂.T)).fst = _
      rw [pTan_fst_after _ _ _ _ _ _ _ _ _ _ g1 g2]
    have e4 : ((pairM J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas).read (x i)
        (pTan J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas w x i.1 (remSet all a j.1) j (κ₁.T + κ₂.T))).snd
        = J.S'.read (x i) (J.S'.tan w x i.1 (remSet all a j.1) j κ₂.T).1 := by
      show J.S'.read (x i) (pTan J.S J.S' κ₁.T J.subScore J.subScore_hyp.meas w x i.1 (remSet all a j.1) j (κ₁.T + κ₂.T)).snd = _
      rw [pTan_snd _ _ _ _ _ _ _ _ _ _ g1 g2]
    rw [e1, e2, e3, e4]

end PubRecord
