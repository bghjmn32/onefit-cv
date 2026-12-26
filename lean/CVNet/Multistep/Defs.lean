import CVNet.Compare.Blocks
/-! # Linear multistep methods as instances of the general training rule -/

open MeasureTheory Finset

namespace CVNet
universe u

/-- A general linear multistep method with a fixed number of steps. `base k j` is the
data-independent part of the point at which fold `k` evaluates the gradient at step `j`; `coef j
r` is the coefficient there of the gradient of step `r`; `grad t z` is the gradient map of step
`t` (it may change with the step); `wt k t s` are the sample weights. -/
structure MSpec (Z Θ E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K b : ℕ) where
  read : Z → Θ →L[ℝ] E
  grad : ℕ → Z → E → E
  score : Z → E → ℝ
  base : Fin K → ℕ → Θ
  coef : ℕ → ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ
  meas_read : ∀ ϑ : Θ, Measurable fun z => read z ϑ
  meas_grad : ∀ t, Measurable (Function.uncurry (grad t))
  meas_score : Measurable (Function.uncurry score)

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace MSpec
variable (S : MSpec Z Θ E K b)

/-- Weighted gradient of step `t` with denominator `L = (K-1) b`; deletion removes the
corresponding terms. -/
noncomputable def gsum (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) (θ : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B,
    S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad t (x s) (S.read (x s) θ))

/-- At time `t`, the evaluation point prepared for step `j` (the gradients of the first `min t j`
steps are already included). -/
noncomputable def acc (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : ℕ → ℕ → Θ
  | 0 => fun j => S.base k j
  | t + 1 => fun j => acc x k B t j + (if t < j then S.coef j t else 0) • S.gsum x k B t (acc x k B t t)

/-- The point at which step `t` evaluates the gradient; for `t = T` it is the final parameter. -/
noncomputable def pt (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) : Θ := S.acc x k B t t

theorem acc_eq (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t j : ℕ) :
    S.acc x k B t j = S.base k j
      + ∑ r ∈ range t, (if r < j then S.coef j r else 0) • S.gsum x k B r (S.pt x k B r) := by
  induction t with
  | zero => simp [acc]
  | succ t ih => rw [sum_range_succ, ← add_assoc, ← ih]; rfl

theorem pt_eq (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    S.pt x k B t = S.base k t + ∑ r ∈ range t, S.coef t r • S.gsum x k B r (S.pt x k B r) := by
  rw [pt, acc_eq]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [ite_eq_left (mem_range.mp hr)]

/-- Loss at the test point of the model trained for `T` steps. -/
noncomputable def phi (T : ℕ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) : ℝ :=
  S.score ζ (S.read ζ (S.pt x k B T))

/-- Coefficient with which the gradient of step `r` enters copy `j` (the rescaling due to `keep =
1/2` is included). -/
noncomputable def cf (T : ℕ) (r : ℕ) (j : Fin (T + 1)) : ℝ :=
  if r < (j : ℕ) then -(((2 : ℝ) ^ (r + 1))⁻¹ * S.coef j r) else 0

/-- The enlarged training rule; `ρ r` are the switches of the clock. -/
noncomputable def toGD (T : ℕ) (ρ : ℕ → ℝ → ℝ) (hρ : ∀ r, Measurable (ρ r)) :
    GDSpec Z (Blk (T + 1) Θ) (Blk (T + 1) E) K b where
  read z := Blk.lift (T + 1) (S.read z)
  grad z e := ∑ r : Fin T, Blk.spread (S.cf T r) (ρ r (Blk.clk (T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e))
  score z e := S.score z (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) e)
  init k := Blk.mk (fun j => S.base k j) 1
  keep _ := 1 / 2
  mom _ := 0
  lr _ := 1
  ext _ := 0
  wt := S.wt
  meas_read ϑ := by
    have h1 : (fun z => Blk.lift (T + 1) (S.read z) ϑ)
        = fun z => WithLp.toLp 2 (WithLp.toLp 2 (fun j => S.read z (ϑ.fst j)), ϑ.snd) := rfl
    rw [h1]
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.prodMk ?_ measurable_const)
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j => S.meas_read _)
  meas_grad := by
    refine Finset.measurable_fun_sum _ fun r _ => ?_
    refine (Blk.spread (S.cf T r) : E →L[ℝ] Blk (T + 1) E).continuous.measurable.comp ?_
    refine Measurable.smul ?_ ?_
    · exact (hρ r).comp ((Blk.clk (T + 1) E).continuous.measurable.comp measurable_snd)
    · exact (S.meas_grad r).comp (measurable_fst.prodMk ((Blk.proj _ _ : Blk (T + 1) E →L[ℝ] E).continuous.measurable.comp measurable_snd))
  meas_score := S.meas_score.comp (measurable_fst.prodMk ((Blk.proj _ _ : Blk (T + 1) E →L[ℝ] E).continuous.measurable.comp measurable_snd))

variable {T : ℕ} {ρ : ℕ → ℝ → ℝ} (hρ : ∀ r, Measurable (ρ r))

/-- A switch: at time `2^{-t}` only step `t` is on. -/
def IsSwitch (T : ℕ) (ρ : ℕ → ℝ → ℝ) : Prop :=
  ∀ r < T, ∀ t < T, ρ r (((2 : ℝ) ^ t)⁻¹) = if r = t then 1 else 0

theorem toGD_gsum (hsw : IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t < T)
    (a : Blk (T + 1) Θ) (ha : a.snd = ((2 : ℝ) ^ t)⁻¹) :
    (S.toGD T ρ hρ).gsum x k B t a
      = (Blk.spread (S.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) (S.gsum x k B t ((2 : ℝ) ^ t • a.fst (Fin.castSucc ⟨t, ht⟩))) := by
  have h1 : ∀ s : Pt K b, (S.toGD T ρ hρ).grad (x s) ((S.toGD T ρ hρ).read (x s) a)
      = (Blk.spread (S.cf T t) : E →L[ℝ] Blk (T + 1) E)
          (S.grad t (x s) (S.read (x s) ((2 : ℝ) ^ t • a.fst (Fin.castSucc ⟨t, ht⟩)))) := by
    intro s
    simp only [toGD, Blk.clk_apply, Blk.lift_snd, Blk.proj_apply, Blk.lift_fst, ha]
    rw [sum_eq_single (⟨t, ht⟩ : Fin T)]
    · rw [hsw t ht t ht, ite_eq_left rfl, one_smul, map_smul]
    · intro r _ hr
      have hr' : (r : ℕ) ≠ t := fun h => hr (Fin.ext h)
      rw [hsw r r.isLt t ht, ite_eq_right hr', zero_smul, map_zero]
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∀ (s : Pt K b) (v : E),
      ContinuousLinearMap.adjoint ((S.toGD T ρ hρ).read (x s)) ((Blk.spread (S.cf T t) : E →L[ℝ] Blk (T + 1) E) v)
      = (Blk.spread (S.cf T t) : Θ →L[ℝ] Blk (T + 1) Θ) (ContinuousLinearMap.adjoint (S.read (x s)) v) := by
    intro s v
    show ContinuousLinearMap.adjoint (Blk.lift (T + 1) (S.read (x s))) _ = _
    rw [Blk.adjoint_lift]
    exact Blk.ext' (fun j => by simp only [Blk.lift_fst, Blk.spread_fst, map_smul]) rfl
  unfold GDSpec.gsum gsum
  simp only [h1, h2, map_smul, map_sum]
  rfl

theorem toGD_run (hsw : IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) :
    ((S.toGD T ρ hρ).run x k B t).1 = Blk.mk (fun j => ((2 : ℝ) ^ t)⁻¹ • S.acc x k B t j) (((2 : ℝ) ^ t)⁻¹) := by
  induction t with
  | zero => exact Blk.ext' (fun j => by simp [GDSpec.run, toGD, acc]) (by simp [GDSpec.run, toGD])
  | succ t ih =>
    have htT : t < T := ht
    have h1 := ih htT.le
    have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
    have h3 := S.toGD_gsum hρ hsw x k B htT ((S.toGD T ρ hρ).run x k B t).1 (by rw [h1]; rfl)
    have h4 : (2 : ℝ) ^ t • ((S.toGD T ρ hρ).run x k B t).1.fst (Fin.castSucc ⟨t, htT⟩) = S.acc x k B t t := by
      rw [h1, Blk.mk_fst, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
    rw [h4] at h3
    have h5 : ((S.toGD T ρ hρ).run x k B (t + 1)).1
        = (1 / 2 : ℝ) • ((S.toGD T ρ hρ).run x k B t).1
          - (1 : ℝ) • ((0 : ℝ) • ((S.toGD T ρ hρ).run x k B t).2
            + (S.toGD T ρ hρ).gsum x k B t ((S.toGD T ρ hρ).run x k B t).1)
          - (0 : ℝ) • (S.toGD T ρ hρ).gsum x k B t ((S.toGD T ρ hρ).run x k B t).1 := rfl
    rw [h5, h3, h1, zero_smul, zero_smul, sub_zero, zero_add, one_smul]
    refine Blk.ext' (fun j => ?_) ?_
    · show (1 / 2 : ℝ) • ((2 : ℝ) ^ t)⁻¹ • S.acc x k B t j - S.cf T t j • S.gsum x k B t (S.acc x k B t t)
        = ((2 : ℝ) ^ (t + 1))⁻¹ • (S.acc x k B t j + (if t < (j : ℕ) then S.coef j t else 0) • S.gsum x k B t (S.acc x k B t t))
      have h6 : S.cf T t j = -(((2 : ℝ) ^ (t + 1))⁻¹ * (if t < (j : ℕ) then S.coef j t else 0)) := by
        unfold cf; split_ifs <;> simp
      have h7 : (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ = ((2 : ℝ) ^ (t + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
      rw [h6, smul_smul, h7, neg_smul, sub_neg_eq_add, smul_add, smul_smul]
    · show (1 / 2 : ℝ) * ((2 : ℝ) ^ t)⁻¹ - 0 = ((2 : ℝ) ^ (t + 1))⁻¹
      rw [pow_succ, mul_inv]; ring

theorem toGD_phi (hsw : IsSwitch T ρ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) :
    ((S.toGD T ρ hρ).toCV T).φ x k B ζ = S.phi T x k B ζ := by
  show (S.toGD T ρ hρ).score ζ ((S.toGD T ρ hρ).read ζ ((S.toGD T ρ hρ).run x k B T).1) = _
  rw [S.toGD_run hρ hsw x k B le_rfl]
  show S.score ζ ((2 : ℝ) ^ T • S.read ζ (((2 : ℝ) ^ T)⁻¹ • S.acc x k B T T)) = S.score ζ (S.read ζ (S.acc x k B T T))
  rw [map_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

end MSpec
end
end CVNet
