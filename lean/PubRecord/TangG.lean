import PubRecord.TangM
/-! # The tangent trajectory after the embedding -/
open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ} (M : MSpec Z Θ E K b) {T : ℕ} {ρ : ℕ → ℝ → ℝ} (hρ : ∀ r, Measurable (ρ r))

lemma adjoint_spread {n : ℕ} (L : Θ →L[ℝ] E) (c : Fin n → ℝ) (v : E) :
    ContinuousLinearMap.adjoint (Blk.lift n L) ((Blk.spread c : E →L[ℝ] Blk n E) v)
      = (Blk.spread c : Θ →L[ℝ] Blk n Θ) (ContinuousLinearMap.adjoint L v) := by
  rw [Blk.adjoint_lift]
  exact Blk.ext' (fun j => by simp only [Blk.lift_fst, Blk.spread_fst, map_smul]) rfl

lemma toGD_par (hsw : MSpec.IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) :
    (M.toGD T ρ hρ).par x k B t = Blk.mk (fun j => ((2 : ℝ) ^ t)⁻¹ • M.acc x k B t j) (((2 : ℝ) ^ t)⁻¹) :=
  M.toGD_run hρ hsw x k B ht

theorem toGD_curv (hsw : MSpec.IsSwitch T ρ) (hd : ∀ r, Differentiable ℝ (ρ r)) (hg : ∀ t z, Differentiable ℝ (M.grad t z))
    (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) {t : ℕ} (ht : t < T) (ϑ : Blk (T + 1) Θ) (hϑ : ϑ.snd = 0) :
    (M.toGD T ρ hρ).curv x k G t ϑ
      = (Blk.spread (M.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) (mcurv M x k G t ((2 : ℝ) ^ t • ϑ.fst (Fin.castSucc ⟨t, ht⟩))) := by
  have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
  have h1 : ∀ s : Pt K b, (M.toGD T ρ hρ).wt k t s • (ContinuousLinearMap.adjoint ((M.toGD T ρ hρ).read (x s)))
        (fderiv ℝ ((M.toGD T ρ hρ).grad (x s)) ((M.toGD T ρ hρ).read (x s) ((M.toGD T ρ hρ).par x k ∅ t)) ((M.toGD T ρ hρ).read (x s) ϑ))
      = (Blk.spread (M.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) (M.wt k t s • (ContinuousLinearMap.adjoint (M.read (x s)))
        (fderiv ℝ (M.grad t (x s)) (M.read (x s) (M.pt x k ∅ t)) (M.read (x s) ((2 : ℝ) ^ t • ϑ.fst (Fin.castSucc ⟨t, ht⟩))))) := by
    intro s
    rw [toGD_par M hρ hsw x k ∅ ht.le, toGD_grad_deriv M hρ hsw hd hg ht (x s) _ _ rfl hϑ]
    have e1 : (2 : ℝ) ^ t • ((M.toGD T ρ hρ).read (x s) (Blk.mk (fun j => ((2 : ℝ) ^ t)⁻¹ • M.acc x k ∅ t j) (((2 : ℝ) ^ t)⁻¹))).fst
        (Fin.castSucc ⟨t, ht⟩) = M.read (x s) (M.pt x k ∅ t) := by
      show (2 : ℝ) ^ t • M.read (x s) (((2 : ℝ) ^ t)⁻¹ • M.acc x k ∅ t t) = _
      rw [← map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
    have e2 : (2 : ℝ) ^ t • ((M.toGD T ρ hρ).read (x s) ϑ).fst (Fin.castSucc ⟨t, ht⟩)
        = M.read (x s) ((2 : ℝ) ^ t • ϑ.fst (Fin.castSucc ⟨t, ht⟩)) := by
      rw [map_smul]; rfl
    rw [e1, e2, (Blk.spread (M.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ).map_smul]
    exact congrArg (fun u => M.wt k t s • u) (adjoint_spread (M.read (x s)) (M.cf T t) _)
  unfold GDSpec.curv mcurv
  simp only [h1, map_smul, map_sum]

theorem toGD_force (hsw : MSpec.IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) {t : ℕ} (ht : t < T) (j : Pt K b) :
    (M.toGD T ρ hρ).force x k t j = (Blk.spread (M.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) (mforce M x k t j) := by
  have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
  have h1 : (M.toGD T ρ hρ).grad (x j) ((M.toGD T ρ hρ).read (x j) ((M.toGD T ρ hρ).par x k ∅ t))
      = (Blk.spread (M.cf T t) : E →L[ℝ] Blk (T + 1) E) (M.grad t (x j) (M.read (x j) (M.pt x k ∅ t))) := by
    rw [toGD_par M hρ hsw x k ∅ ht.le]
    show ∑ r : Fin T, Blk.spread (M.cf T r) (ρ r (((2 : ℝ) ^ t)⁻¹) • M.grad r (x j) ((2 : ℝ) ^ (r : ℕ)
      • M.read (x j) (((2 : ℝ) ^ t)⁻¹ • M.acc x k ∅ t r))) = _
    rw [sum_eq_single (⟨t, ht⟩ : Fin T)]
    · rw [hsw t ht t ht, ite_eq_left rfl, one_smul, ← map_smul (M.read (x j)), smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
    · intro r _ hr
      have hr' : (r : ℕ) ≠ t := fun h => hr (Fin.ext h)
      rw [hsw r r.isLt t ht, ite_eq_right hr', zero_smul, map_zero]
    · intro h; exact absurd (mem_univ _) h
  unfold GDSpec.force mforce
  rw [h1, map_smul, map_smul]
  congr 2
  exact adjoint_spread (M.read (x j)) (M.cf T t) _

theorem toGD_tan (hsw : MSpec.IsSwitch T ρ) (hd : ∀ r, Differentiable ℝ (ρ r)) (hg : ∀ t z, Differentiable ℝ (M.grad t z))
    (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) {t : ℕ} (ht : t ≤ T) :
    ((M.toGD T ρ hρ).tan w x k G j t).1
      = Blk.mk (fun i => ((2 : ℝ) ^ t)⁻¹ • tacc M w x k G (fun t => mforce M x k t j) t i) 0 := by
  induction t with
  | zero => exact Blk.ext' (fun i => by simp [GDSpec.tan, GDSpec.tanF, tacc]) (by simp [GDSpec.tan, GDSpec.tanF])
  | succ t ih =>
    have htT : t < T := ht
    have h1 := ih htT.le
    have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
    have h5 : ((M.toGD T ρ hρ).tan w x k G j (t + 1)).1
        = (1 / 2 : ℝ) • ((M.toGD T ρ hρ).tan w x k G j t).1
          - (1 : ℝ) • ((0 : ℝ) • ((M.toGD T ρ hρ).tan w x k G j t).2
            + (w • (M.toGD T ρ hρ).curv x k G t ((M.toGD T ρ hρ).tan w x k G j t).1 + (M.toGD T ρ hρ).force x k t j))
          - (0 : ℝ) • (w • (M.toGD T ρ hρ).curv x k G t ((M.toGD T ρ hρ).tan w x k G j t).1 + (M.toGD T ρ hρ).force x k t j) := rfl
    have h3 := toGD_curv M hρ hsw hd hg x k G htT ((M.toGD T ρ hρ).tan w x k G j t).1 (by rw [h1]; rfl)
    have h4 : (2 : ℝ) ^ t • ((M.toGD T ρ hρ).tan w x k G j t).1.fst (Fin.castSucc ⟨t, htT⟩)
        = tacc M w x k G (fun t => mforce M x k t j) t t := by
      rw [h1, Blk.mk_fst, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
    rw [h4] at h3
    rw [h5, h3, toGD_force M hρ hsw x k htT j, h1, zero_smul, zero_smul, sub_zero, zero_add, one_smul, ← map_smul, ← map_add]
    refine Blk.ext' (fun i => ?_) ?_
    · show (1 / 2 : ℝ) • ((2 : ℝ) ^ t)⁻¹ • tacc M w x k G (fun t => mforce M x k t j) t i
          - M.cf T t i • (w • mcurv M x k G t (tacc M w x k G (fun t => mforce M x k t j) t t) + mforce M x k t j)
        = ((2 : ℝ) ^ (t + 1))⁻¹ • (tacc M w x k G (fun t => mforce M x k t j) t i + (if t < (i : ℕ) then M.coef i t else 0)
          • (w • mcurv M x k G t (tacc M w x k G (fun t => mforce M x k t j) t t) + mforce M x k t j))
      have h6 : M.cf T t i = -(((2 : ℝ) ^ (t + 1))⁻¹ * (if t < (i : ℕ) then M.coef i t else 0)) := by
        unfold MSpec.cf; split_ifs <;> simp
      have h7 : (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ = ((2 : ℝ) ^ (t + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
      rw [h6, smul_smul, h7, neg_smul, sub_neg_eq_add, mul_smul, ← smul_add]
    · show (1 / 2 : ℝ) * 0 - 0 = 0
      ring

theorem toGD_dtil (hsw : MSpec.IsSwitch T ρ) (hd : ∀ r, Differentiable ℝ (ρ r)) (hg : ∀ t z, Differentiable ℝ (M.grad t z))
    (hs : ∀ z, Differentiable ℝ (M.score z)) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (i j : Pt K b) :
    (M.toGD T ρ hρ).dtil T w all x a i j = if i.1 = j.1 then 0 else
      fderiv ℝ (M.score (x i)) (M.read (x i) (M.pt x i.1 ∅ T))
        (M.read (x i) (tpt M w x i.1 (remSet all a j.1) (fun t => mforce M x i.1 t j) T)) := by
  unfold GDSpec.dtil
  split_ifs with hij
  · rfl
  have h2 : (2 : ℝ) ^ T ≠ 0 := by positivity
  rw [toGD_par M hρ hsw x i.1 ∅ le_rfl, toGD_tan M hρ hsw hd hg w x i.1 _ j le_rfl]
  have h1 : ∀ e v : Blk (T + 1) E, fderiv ℝ ((M.toGD T ρ hρ).score (x i)) e v
      = fderiv ℝ (M.score (x i)) ((2 : ℝ) ^ T • e.fst (Fin.last T)) ((2 : ℝ) ^ T • v.fst (Fin.last T)) := fun e v => by
    have h3 : HasFDerivAt (fun e : Blk (T + 1) E => M.score (x i) (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) e))
        ((fderiv ℝ (M.score (x i)) (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) e)).comp
          (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) : Blk (T + 1) E →L[ℝ] E)) e :=
      ((hs (x i)) _).hasFDerivAt.comp e (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) : Blk (T + 1) E →L[ℝ] E).hasFDerivAt
    exact congrArg (fun L : Blk (T + 1) E →L[ℝ] ℝ => L v) h3.fderiv
  rw [h1]
  have e1 : ∀ u : Θ, (2 : ℝ) ^ T • M.read (x i) (((2 : ℝ) ^ T)⁻¹ • u) = M.read (x i) u := fun u => by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]
  show fderiv ℝ (M.score (x i)) ((2 : ℝ) ^ T • M.read (x i) (((2 : ℝ) ^ T)⁻¹ • M.acc x i.1 ∅ T T))
    ((2 : ℝ) ^ T • M.read (x i) (((2 : ℝ) ^ T)⁻¹ • tacc M w x i.1 (remSet all a j.1) (fun t => mforce M x i.1 t j) T T)) = _
  rw [e1, e1]
  rfl

end
end PubRecord
