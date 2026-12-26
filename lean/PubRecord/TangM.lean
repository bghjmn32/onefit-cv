import CVNet.Compare.Corollaries
import CVNet.TraceDef
/-! # Tangent readings under the embedding of linear multistep methods -/
open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ}

section
variable (M : MSpec Z Θ E K b)

/-- Curvature at step `t` after removing `G`, evaluated along the full training trajectory. -/
noncomputable def mcurv (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k G, M.wt k t s • (ContinuousLinearMap.adjoint (M.read (x s)))
    (fderiv ℝ (M.grad t (x s)) (M.read (x s) (M.pt x k ∅ t)) (M.read (x s) ϑ))

/-- Forcing of the source `j` at step `t`. -/
noncomputable def mforce (x : Pt K b → Z) (k : Fin K) (t : ℕ) (j : Pt K b) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • M.wt k t j • (ContinuousLinearMap.adjoint (M.read (x j)))
    (M.grad t (x j) (M.read (x j) (M.pt x k ∅ t)))

/-- At time `t`, the tangent prepared for step `i`. -/
noncomputable def tacc (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) : ℕ → ℕ → Θ
  | 0 => fun _ => 0
  | t + 1 => fun i => tacc w x k G f t i
      + (if t < i then M.coef i t else 0) • (w • mcurv M x k G t (tacc w x k G f t t) + f t)

/-- The tangent at step `t`. -/
noncomputable def tpt (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ) : Θ := tacc M w x k G f t t

theorem tacc_eq (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) (t i : ℕ) :
    tacc M w x k G f t i
      = ∑ r ∈ range t, (if r < i then M.coef i r else 0) • (w • mcurv M x k G r (tpt M w x k G f r) + f r) := by
  induction t with
  | zero => simp [tacc]
  | succ t ih => rw [sum_range_succ, ← ih]; rfl

theorem tpt_eq (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ) :
    tpt M w x k G f t = ∑ r ∈ range t, M.coef t r • (w • mcurv M x k G r (tpt M w x k G f r) + f r) := by
  rw [tpt, tacc_eq]
  refine sum_congr rfl fun r hr => ?_
  rw [ite_eq_left (mem_range.mp hr)]

end

section
variable (M : MSpec Z Θ E K b) {T : ℕ} {ρ : ℕ → ℝ → ℝ} (hρ : ∀ r, Measurable (ρ r))

theorem toGD_grad_deriv (hsw : MSpec.IsSwitch T ρ) (hd : ∀ r, Differentiable ℝ (ρ r)) (hg : ∀ t z, Differentiable ℝ (M.grad t z))
    {t : ℕ} (ht : t < T) (z : Z) (e v : Blk (T + 1) E) (he : e.snd = ((2 : ℝ) ^ t)⁻¹) (hv : v.snd = 0) :
    fderiv ℝ ((M.toGD T ρ hρ).grad z) e v
      = (Blk.spread (M.cf T t) : E →L[ℝ] Blk (T + 1) E)
          (fderiv ℝ (M.grad t z) ((2 : ℝ) ^ t • e.fst (Fin.castSucc ⟨t, ht⟩)) ((2 : ℝ) ^ t • v.fst (Fin.castSucc ⟨t, ht⟩))) := by
  have h1 : ∀ r : Fin T, HasFDerivAt (fun e : Blk (T + 1) E => (Blk.spread (M.cf T r) : E →L[ℝ] Blk (T + 1) E)
        (ρ r (Blk.clk (T + 1) E e) • M.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e)))
      ((Blk.spread (M.cf T r) : E →L[ℝ] Blk (T + 1) E).comp
        (ρ r (Blk.clk (T + 1) E e) • ((fderiv ℝ (M.grad r z) (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e)).comp
            (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc : Blk (T + 1) E →L[ℝ] E))
          + ((fderiv ℝ (ρ r) (Blk.clk (T + 1) E e)).comp (Blk.clk (T + 1) E)).smulRight
            (M.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e)))) e := fun r => by
    have a1 : HasFDerivAt (fun e : Blk (T + 1) E => ρ r (Blk.clk (T + 1) E e))
        ((fderiv ℝ (ρ r) (Blk.clk (T + 1) E e)).comp (Blk.clk (T + 1) E)) e :=
      ((hd r) _).hasFDerivAt.comp e (Blk.clk (T + 1) E).hasFDerivAt
    have a2 : HasFDerivAt (fun e : Blk (T + 1) E => M.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e))
        ((fderiv ℝ (M.grad r z) (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e)).comp
          (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc : Blk (T + 1) E →L[ℝ] E)) e :=
      ((hg r z) _).hasFDerivAt.comp e (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc : Blk (T + 1) E →L[ℝ] E).hasFDerivAt
    exact (Blk.spread (M.cf T r) : E →L[ℝ] Blk (T + 1) E).hasFDerivAt.comp e (a1.smul a2)
  have h2 := (HasFDerivAt.fun_sum (u := (univ : Finset (Fin T))) fun r _ => h1 r).fderiv
  have h3 := congrArg (fun L : Blk (T + 1) E →L[ℝ] Blk (T + 1) E => L v) h2
  refine h3.trans ?_
  show (∑ r : Fin T, _ : Blk (T + 1) E →L[ℝ] Blk (T + 1) E) v = _
  rw [_root_.sum_apply, sum_eq_single (⟨t, ht⟩ : Fin T)]
  · simp [he, hv, hsw t ht t ht]
  · intro r _ hr
    have hr' : (r : ℕ) ≠ t := fun h => hr (Fin.ext h)
    simp [he, hv, hsw r r.isLt t ht, hr']
  · intro h; exact absurd (mem_univ _) h

end
end
end PubRecord
