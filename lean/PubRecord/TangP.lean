import PubRecord.TangG
/-! # Tangents of two runs side by side -/
open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ}

theorem tanF_unroll (S : GDSpec Z Θ E K b) (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ) :
    S.tanF w x k G f t = (∑ r ∈ range t, S.chi t r • (w • S.curv x k G r (S.tanF w x k G f r).1 + f r),
      ∑ r ∈ range t, S.muc t r • (w • S.curv x k G r (S.tanF w x k G f r).1 + f r)) := by
  induction t with
  | zero => simp [GDSpec.tanF]
  | succ t ih =>
    set g : ℕ → Θ := fun r => w • S.curv x k G r (S.tanF w x k G f r).1 + f r with hg
    have h0 : S.tanF w x k G f (t + 1) = (S.keep t • (S.tanF w x k G f t).1 - S.lr t • (S.mom t • (S.tanF w x k G f t).2 + g t)
        - S.ext t • g t, S.mom t • (S.tanF w x k G f t).2 + g t) := rfl
    have hm : S.mom t • (S.tanF w x k G f t).2 + g t = ∑ r ∈ range (t + 1), S.muc (t + 1) r • g r := by
      rw [ih, sum_range_succ, smul_sum]
      congr 1
      · refine sum_congr rfl fun r hr => ?_
        have h1 : r ≠ t := (mem_range.mp hr).ne
        simp only [GDSpec.muc, h1, ite_false, add_zero, smul_smul]
        rfl
      · simp only [GDSpec.muc, S.muc_zero_of_le le_rfl, ite_true, mul_zero, zero_add, one_smul]
    rw [h0, hm]
    refine Prod.ext ?_ rfl
    show S.keep t • (S.tanF w x k G f t).1 - S.lr t • ∑ r ∈ range (t + 1), S.muc (t + 1) r • g r - S.ext t • g t
      = ∑ r ∈ range (t + 1), S.chi (t + 1) r • g r
    rw [ih]
    have h3 : ∀ r ∈ range (t + 1), S.chi (t + 1) r • g r
        = S.keep t • (S.chi t r • g r) - S.lr t • (S.muc (t + 1) r • g r) - (S.ext t * (if r = t then 1 else 0)) • g r := by
      intro r _
      simp only [GDSpec.chi, sub_smul, mul_smul]
    rw [sum_congr rfl h3, sum_sub_distrib, sum_sub_distrib, ← smul_sum, ← smul_sum, sum_range_succ (fun r => S.chi t r • g r),
      S.chi_zero_of_le le_rfl, zero_smul, add_zero]
    congr 1
    rw [sum_eq_single t]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self t)) h

theorem tan_unroll (S : GDSpec Z Θ E K b) (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    (S.tan w x k G j t).1 = ∑ r ∈ range t, S.chi t r • (w • S.curv x k G r (S.tan w x k G j r).1 + S.force x k r j) :=
  congrArg Prod.fst (tanF_unroll S w x k G (fun t => S.force x k t j) t)

end

section
variable {Z Θ₁ E₁ Θ₂ E₂ : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ₁] [InnerProductSpace ℝ Θ₁] [FiniteDimensional ℝ Θ₁] [MeasurableSpace Θ₁] [BorelSpace Θ₁]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup Θ₂] [InnerProductSpace ℝ Θ₂] [FiniteDimensional ℝ Θ₂] [MeasurableSpace Θ₂] [BorelSpace Θ₂]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {K b : ℕ}

lemma adjoint_map_inl (L₁ : Θ₁ →L[ℝ] E₁) (L₂ : Θ₂ →L[ℝ] E₂) (v : E₁) :
    ContinuousLinearMap.adjoint (Two.map L₁ L₂) (Two.inl E₁ E₂ v) = Two.inl Θ₁ Θ₂ (ContinuousLinearMap.adjoint L₁ v) := by
  rw [Two.adjoint_map]
  refine Two.ext' rfl ?_
  show (ContinuousLinearMap.adjoint L₂) 0 = 0
  rw [map_zero]
lemma adjoint_map_inr (L₁ : Θ₁ →L[ℝ] E₁) (L₂ : Θ₂ →L[ℝ] E₂) (v : E₂) :
    ContinuousLinearMap.adjoint (Two.map L₁ L₂) (Two.inr E₁ E₂ v) = Two.inr Θ₁ Θ₂ (ContinuousLinearMap.adjoint L₂ v) := by
  rw [Two.adjoint_map]
  refine Two.ext' ?_ rfl
  show (ContinuousLinearMap.adjoint L₁) 0 = 0
  rw [map_zero]

variable (S₁ : GDSpec Z Θ₁ E₁ K b) (S₂ : GDSpec Z Θ₂ E₂ K b) (T₁ : ℕ) (H : Z → WithLp 2 (E₁ × E₂) → ℝ)
  (hH : Measurable (Function.uncurry H))

lemma pair_grad_lt {t : ℕ} (ht : t < T₁) (z : Z) :
    (pairM S₁ S₂ T₁ H hH).grad t z = fun e => Two.inl E₁ E₂ (S₁.grad z (Two.fstL E₁ E₂ e)) := by
  funext e; simp only [pairM, ht, ite_true]
lemma pair_grad_ge (i : ℕ) (z : Z) :
    (pairM S₁ S₂ T₁ H hH).grad (T₁ + i) z = fun e => Two.inr E₁ E₂ (S₂.grad z (Two.sndL E₁ E₂ e)) := by
  have ht : ¬ T₁ + i < T₁ := by omega
  funext e; simp only [pairM, ht, ite_false]
lemma pair_wt_lt {t : ℕ} (ht : t < T₁) (k : Fin K) (s : Pt K b) : (pairM S₁ S₂ T₁ H hH).wt k t s = S₁.wt k t s := by
  simp only [pairM, ht, ite_true]
lemma pair_wt_ge (i : ℕ) (k : Fin K) (s : Pt K b) : (pairM S₁ S₂ T₁ H hH).wt k (T₁ + i) s = S₂.wt k i s := by
  have ht : ¬ T₁ + i < T₁ := by omega
  simp only [pairM, ht, ite_false, Nat.add_sub_cancel_left]

lemma pair_grad_diff (h₁ : ∀ z, Differentiable ℝ (S₁.grad z)) (h₂ : ∀ z, Differentiable ℝ (S₂.grad z)) (t : ℕ) (z : Z) :
    Differentiable ℝ ((pairM S₁ S₂ T₁ H hH).grad t z) := by
  by_cases ht : t < T₁
  · rw [pair_grad_lt S₁ S₂ T₁ H hH ht]
    exact (Two.inl E₁ E₂).differentiable.comp ((h₁ z).comp (Two.fstL E₁ E₂).differentiable)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 ht)
    rw [pair_grad_ge S₁ S₂ T₁ H hH i]
    exact (Two.inr E₁ E₂).differentiable.comp ((h₂ z).comp (Two.sndL E₁ E₂).differentiable)

variable (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b))

theorem pair_curv_lt (h₁ : ∀ z, Differentiable ℝ (S₁.grad z)) {t : ℕ} (ht : t < T₁) (ϑ : WithLp 2 (Θ₁ × Θ₂)) :
    mcurv (pairM S₁ S₂ T₁ H hH) x k G t ϑ = Two.inl Θ₁ Θ₂ (S₁.curv x k G t ϑ.fst) := by
  have h : ∀ s : Pt K b, (pairM S₁ S₂ T₁ H hH).wt k t s • (ContinuousLinearMap.adjoint ((pairM S₁ S₂ T₁ H hH).read (x s)))
        (fderiv ℝ ((pairM S₁ S₂ T₁ H hH).grad t (x s)) ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ t))
          ((pairM S₁ S₂ T₁ H hH).read (x s) ϑ))
      = Two.inl Θ₁ Θ₂ (S₁.wt k t s • (ContinuousLinearMap.adjoint (S₁.read (x s)))
        (fderiv ℝ (S₁.grad (x s)) (S₁.read (x s) (S₁.par x k ∅ t)) (S₁.read (x s) ϑ.fst))) := by
    intro s
    have d : HasFDerivAt (fun e : WithLp 2 (E₁ × E₂) => Two.inl E₁ E₂ (S₁.grad (x s) (Two.fstL E₁ E₂ e)))
        ((Two.inl E₁ E₂).comp ((fderiv ℝ (S₁.grad (x s)) (Two.fstL E₁ E₂ ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ t)))).comp
          (Two.fstL E₁ E₂))) ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ t)) :=
      (Two.inl E₁ E₂).hasFDerivAt.comp _ (((h₁ (x s)) _).hasFDerivAt.comp _ (Two.fstL E₁ E₂).hasFDerivAt)
    rw [pair_wt_lt S₁ S₂ T₁ H hH ht, pair_grad_lt S₁ S₂ T₁ H hH ht, d.fderiv, (Two.inl Θ₁ Θ₂).map_smul]
    refine congrArg (fun u => S₁.wt k t s • u) ?_
    have e1 : Two.fstL E₁ E₂ ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ t)) = S₁.read (x s) (S₁.par x k ∅ t) := by
      show S₁.read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ t).fst = _
      rw [pairM_pt_fst S₁ S₂ T₁ H hH x k ∅ ht.le]
    rw [e1]
    exact adjoint_map_inl (S₁.read (x s)) (S₂.read (x s)) _
  unfold mcurv GDSpec.curv
  simp only [h, map_smul, map_sum]

theorem pair_curv_ge (h₂ : ∀ z, Differentiable ℝ (S₂.grad z)) (i : ℕ) (ϑ : WithLp 2 (Θ₁ × Θ₂)) :
    mcurv (pairM S₁ S₂ T₁ H hH) x k G (T₁ + i) ϑ = Two.inr Θ₁ Θ₂ (S₂.curv x k G i ϑ.snd) := by
  have h : ∀ s : Pt K b, (pairM S₁ S₂ T₁ H hH).wt k (T₁ + i) s • (ContinuousLinearMap.adjoint ((pairM S₁ S₂ T₁ H hH).read (x s)))
        (fderiv ℝ ((pairM S₁ S₂ T₁ H hH).grad (T₁ + i) (x s)) ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ (T₁ + i)))
          ((pairM S₁ S₂ T₁ H hH).read (x s) ϑ))
      = Two.inr Θ₁ Θ₂ (S₂.wt k i s • (ContinuousLinearMap.adjoint (S₂.read (x s)))
        (fderiv ℝ (S₂.grad (x s)) (S₂.read (x s) (S₂.par x k ∅ i)) (S₂.read (x s) ϑ.snd))) := by
    intro s
    have d : HasFDerivAt (fun e : WithLp 2 (E₁ × E₂) => Two.inr E₁ E₂ (S₂.grad (x s) (Two.sndL E₁ E₂ e)))
        ((Two.inr E₁ E₂).comp ((fderiv ℝ (S₂.grad (x s)) (Two.sndL E₁ E₂ ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ (T₁ + i))))).comp
          (Two.sndL E₁ E₂))) ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ (T₁ + i))) :=
      (Two.inr E₁ E₂).hasFDerivAt.comp _ (((h₂ (x s)) _).hasFDerivAt.comp _ (Two.sndL E₁ E₂).hasFDerivAt)
    rw [pair_wt_ge S₁ S₂ T₁ H hH, pair_grad_ge S₁ S₂ T₁ H hH, d.fderiv, (Two.inr Θ₁ Θ₂).map_smul]
    refine congrArg (fun u => S₂.wt k i s • u) ?_
    have e1 : Two.sndL E₁ E₂ ((pairM S₁ S₂ T₁ H hH).read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ (T₁ + i))) = S₂.read (x s) (S₂.par x k ∅ i) := by
      show S₂.read (x s) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ (T₁ + i)).snd = _
      rw [pairM_pt_snd S₁ S₂ T₁ H hH x k ∅ i]
    rw [e1]
    exact adjoint_map_inr (S₁.read (x s)) (S₂.read (x s)) _
  unfold mcurv GDSpec.curv
  simp only [h, map_smul, map_sum]

theorem pair_force_lt {t : ℕ} (ht : t < T₁) (j : Pt K b) :
    mforce (pairM S₁ S₂ T₁ H hH) x k t j = Two.inl Θ₁ Θ₂ (S₁.force x k t j) := by
  unfold mforce GDSpec.force
  rw [pair_wt_lt S₁ S₂ T₁ H hH ht, pair_grad_lt S₁ S₂ T₁ H hH ht, (Two.inl Θ₁ Θ₂).map_smul, (Two.inl Θ₁ Θ₂).map_smul]
  refine congrArg (fun u => (((K : ℝ) - 1) * b)⁻¹ • S₁.wt k t j • u) ?_
  have e1 : Two.fstL E₁ E₂ ((pairM S₁ S₂ T₁ H hH).read (x j) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ t)) = S₁.read (x j) (S₁.par x k ∅ t) := by
    show S₁.read (x j) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ t).fst = _
    rw [pairM_pt_fst S₁ S₂ T₁ H hH x k ∅ ht.le]
  beta_reduce
  rw [e1]
  exact adjoint_map_inl (S₁.read (x j)) (S₂.read (x j)) _

theorem pair_force_ge (i : ℕ) (j : Pt K b) :
    mforce (pairM S₁ S₂ T₁ H hH) x k (T₁ + i) j = Two.inr Θ₁ Θ₂ (S₂.force x k i j) := by
  unfold mforce GDSpec.force
  rw [pair_wt_ge S₁ S₂ T₁ H hH, pair_grad_ge S₁ S₂ T₁ H hH, (Two.inr Θ₁ Θ₂).map_smul, (Two.inr Θ₁ Θ₂).map_smul]
  refine congrArg (fun u => (((K : ℝ) - 1) * b)⁻¹ • S₂.wt k i j • u) ?_
  have e1 : Two.sndL E₁ E₂ ((pairM S₁ S₂ T₁ H hH).read (x j) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ (T₁ + i))) = S₂.read (x j) (S₂.par x k ∅ i) := by
    show S₂.read (x j) ((pairM S₁ S₂ T₁ H hH).pt x k ∅ (T₁ + i)).snd = _
    rw [pairM_pt_snd S₁ S₂ T₁ H hH x k ∅ i]
  beta_reduce
  rw [e1]
  exact adjoint_map_inr (S₁.read (x j)) (S₂.read (x j)) _

end
end PubRecord
