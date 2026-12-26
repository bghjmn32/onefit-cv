import CVNet.AdamWBars
/-! # Other members of the Adam family

`adamFamily ε q` has, besides the hyperparameters of AdamW, a coupled weight decay `l2` (added to the gradient before the moment estimates) and a switch for the bias correction:

* `adamFamily_adamW`: with `l2 = 0` and bias correction it is AdamW;
* `adamFamily_adamL2`: with `wd = 0` it is Adam with an L2 penalty;
* `adamFamily_rmsprop`: with `β₁ = 0`, no bias correction and no decay it is RMSProp.

`adamFamily_smooth`: all of them are smooth optimizers, uniformly over the hyperparameters; `adam_family_bars`: the error bars. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

/-- Hyperparameters of the Adam family: those of AdamW, a coupled weight decay `l2`, and whether the bias correction is used. -/
structure AdamHP (ι : Type*) extends AdamWHP ι where
  l2 : ℕ → ℝ
  corrected : Bool

/-- Bias-correction factor of step `t + 1` for the decay rate `β`: `1 - β^{t+1}`, or `1` without correction. -/
noncomputable def biasCorr (corrected : Bool) (β : ℝ) (t : ℕ) : ℝ := if corrected then 1 - β ^ (t + 1) else 1

section
variable {ι : Type*} [Fintype ι]

/-- **The Adam family**, state `(θ, m, v)`. Step `t` with gradient `g`, for every coordinate: `g' = g + l2_t · mask · θ`, `m ← β₁ m + (1 - β₁) g'`, `v ← β₂ v + (1 - β₂) g'²`,
`θ ← θ - lr_t (m̂ / √(v̂ + ε²) + wd_t · mask · θ)`, with or without bias correction in `m̂` and `v̂`. -/
noncomputable def adamFamily (ε : ℝ) (q : AdamHP ι) : Optimizer (EuclideanSpace ℝ ι) (AdamState ι) where
  start θ₀ := (θ₀, 0, 0)
  step t s g :=
    let g' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => g i + q.l2 t * q.mask i * s.1 i
    let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => q.β₁ * s.2.1 i + (1 - q.β₁) * g' i
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => q.β₂ * s.2.2 i + (1 - q.β₂) * g' i ^ 2
    (WithLp.toLp 2 fun i => s.1 i - q.lr t *
      (m i / biasCorr q.corrected q.β₁ t / √(v i / biasCorr q.corrected q.β₂ t + ε ^ 2) + q.wd t * q.mask i * s.1 i), m, v)
  param := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)

/-- AdamW: no coupled decay, with bias correction. -/
theorem adamFamily_adamW (ε : ℝ) (q : AdamWHP ι) : adamFamily ε { q with l2 := fun _ => 0, corrected := true } = adamW ε q := by
  unfold adamFamily adamW biasCorr
  simp only [zero_mul, add_zero, ite_true]

/-- Adam with an L2 penalty: one step for one coordinate, with `g' = g + λ θ`. -/
theorem adamFamily_adamL2 (ε : ℝ) (lr l2 : ℕ → ℝ) (β₁ β₂ : ℝ) (t : ℕ) (s : AdamState ι) (g : EuclideanSpace ℝ ι) (i : ι) :
    let q : AdamHP ι := { lr := lr, wd := fun _ => 0, mask := fun _ => 1, β₁ := β₁, β₂ := β₂, l2 := l2, corrected := true }
    ((adamFamily ε q).step t s g).1 i = s.1 i - lr t * ((β₁ * s.2.1 i + (1 - β₁) * (g i + l2 t * s.1 i)) / (1 - β₁ ^ (t + 1))
      / √((β₂ * s.2.2 i + (1 - β₂) * (g i + l2 t * s.1 i) ^ 2) / (1 - β₂ ^ (t + 1)) + ε ^ 2)) := by
  simp [adamFamily, biasCorr]

/-- RMSProp: one step for one coordinate. -/
theorem adamFamily_rmsprop (ε : ℝ) (lr : ℕ → ℝ) (β : ℝ) (t : ℕ) (s : AdamState ι) (g : EuclideanSpace ℝ ι) (i : ι) :
    let q : AdamHP ι := { lr := lr, wd := fun _ => 0, mask := fun _ => 0, β₁ := 0, β₂ := β, l2 := fun _ => 0, corrected := false }
    ((adamFamily ε q).step t s g).2.2 i = β * s.2.2 i + (1 - β) * g i ^ 2 ∧
    ((adamFamily ε q).step t s g).1 i = s.1 i - lr t * (g i / √(β * s.2.2 i + (1 - β) * g i ^ 2 + ε ^ 2)) := by
  simp [adamFamily, biasCorr]

/-- The hyperparameters lie in a bounded family. -/
structure AdamHP.BddFamily (q : AdamHP ι) (T : ℕ) (A : ℝ) : Prop where
  base : q.toAdamWHP.Bdd T A
  l2_le : ∀ t < T, |q.l2 t| ≤ A

variable {T : ℕ} (ε : ℝ) (q : AdamHP ι)

/-- The gradient of step `τ` with the coupled decay, as a function of the register. -/
noncomputable def decayedGrad (r : Reg T (EuclideanSpace ℝ ι)) (τ : ℕ) (i : ι) : ℝ := Reg.slot (τ + 1) r i + q.l2 τ * q.mask i * ((adamFamily ε q).regState r τ).1 i

theorem adamFamily_m (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((adamFamily ε q).regState r t).2.1 i = ∑ τ ∈ range t, (1 - q.β₁) * q.β₁ ^ (t - 1 - τ) * decayedGrad ε q r τ i :=
  ema_eq_sum q.β₁ (fun τ => decayedGrad ε q r τ i) (fun t => ((adamFamily ε q).regState r t).2.1 i) rfl (fun _ => rfl) t

theorem adamFamily_v (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((adamFamily ε q).regState r t).2.2 i = ∑ τ ∈ range t, (1 - q.β₂) * q.β₂ ^ (t - 1 - τ) * decayedGrad ε q r τ i ^ 2 :=
  ema_eq_sum q.β₂ (fun τ => decayedGrad ε q r τ i ^ 2) (fun t => ((adamFamily ε q).regState r t).2.2 i) rfl (fun _ => rfl) t

theorem adamFamily_v_nonneg (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) : 0 ≤ ((adamFamily ε q).regState r t).2.2 i := by
  rw [adamFamily_v]
  exact sum_nonneg fun τ _ => mul_nonneg (mul_nonneg (by linarith) (pow_nonneg h0 _)) (sq_nonneg _)

/-- With or without bias correction every weight of the moment estimates lies in `[0, 1]`. -/
theorem corr_wt (c : Bool) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {k t : ℕ} (hk : k ≤ t) :
    0 ≤ (1 - β) * β ^ k / biasCorr c β t ∧ (1 - β) * β ^ k / biasCorr c β t ≤ 1 := by
  cases c
  · have h2 := ema_wt_bdd h0 h1 k
    have h3 : 0 ≤ (1 - β) * β ^ k := mul_nonneg (by linarith) (pow_nonneg h0 k)
    rw [abs_of_nonneg h3] at h2
    simpa [biasCorr] using And.intro h3 h2
  · simpa [biasCorr] using ema_corr_wt h0 h1 hk

theorem biasCorr_pos (c : Bool) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (t : ℕ) : 0 < biasCorr c β t := by
  cases c
  · simp [biasCorr]
  · simpa [biasCorr] using pow_lt_one₀ h0 h1 (Nat.succ_ne_zero t)

theorem adamFamily_theta_succ (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((adamFamily ε q).regState r (t + 1)).1 i = ((adamFamily ε q).regState r t).1 i - q.lr t *
      ((∑ τ ∈ range (t + 1), (1 - q.β₁) * q.β₁ ^ (t - τ) / biasCorr q.corrected q.β₁ t * decayedGrad ε q r τ i)
          * (√(ε ^ 2 + ∑ τ : Fin (t + 1), (√((1 - q.β₂) * q.β₂ ^ (t - (τ : ℕ)) / biasCorr q.corrected q.β₂ t) * decayedGrad ε q r τ i) ^ 2))⁻¹
        + q.wd t * q.mask i * ((adamFamily ε q).regState r t).1 i) := by
  have hm : ((adamFamily ε q).regState r (t + 1)).2.1 i / biasCorr q.corrected q.β₁ t
      = ∑ τ ∈ range (t + 1), (1 - q.β₁) * q.β₁ ^ (t - τ) / biasCorr q.corrected q.β₁ t * decayedGrad ε q r τ i := by
    rw [adamFamily_m, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [Nat.add_sub_cancel]
    ring
  have hv : ((adamFamily ε q).regState r (t + 1)).2.2 i / biasCorr q.corrected q.β₂ t + ε ^ 2
      = ε ^ 2 + ∑ τ : Fin (t + 1), (√((1 - q.β₂) * q.β₂ ^ (t - (τ : ℕ)) / biasCorr q.corrected q.β₂ t) * decayedGrad ε q r τ i) ^ 2 := by
    rw [adamFamily_v, sum_div, add_comm]
    congr 1
    rw [Finset.sum_range]
    refine sum_congr rfl fun τ _ => ?_
    rw [Nat.add_sub_cancel, mul_pow, Real.sq_sqrt (corr_wt q.corrected h0 h1 (Nat.sub_le _ _)).1]
    ring
  rw [← hm, ← hv, ← div_eq_mul_inv]
  rfl

/-- **Every member of the Adam family is a smooth optimizer, uniformly over the hyperparameters.** -/
theorem adamFamily_smooth {ε : ℝ} (hε : 0 < ε) (T : ℕ) (A : ℝ) : SmoothFamily T fun h : {q : AdamHP ι // q.BddFamily T A} => adamFamily ε h.1 := by
  -- the parameters, by strong induction on the number of steps
  have hθ : ∀ t ≤ T, ∀ i : ι, UTemp fun (h : {q : AdamHP ι // q.BddFamily T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamFamily ε h.1).regState r t).1 i := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht i
      cases t with
      | zero => exact utemp_slot 0 i
      | succ t =>
        have e : (fun (h : {q : AdamHP ι // q.BddFamily T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamFamily ε h.1).regState r (t + 1)).1 i) = fun h r => _ :=
          funext fun h => funext fun r => adamFamily_theta_succ ε h.1 h.2.base.β₂_nonneg h.2.base.β₂_lt r t i
        rw [e]
        have hg : ∀ τ ≤ t, UTemp fun (h : {q : AdamHP ι // q.BddFamily T A}) (r : Reg T (EuclideanSpace ℝ ι)) => decayedGrad ε h.1 r τ i := fun τ hτ =>
          (utemp_slot (τ + 1) i).add ((UTemp.const_bdd (C := A) fun h => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (h.2.base.mask_le i)).trans (h.2.l2_le τ (by omega))).mul (ih τ (by omega) (by omega) i))
        have i1 := ih t (Nat.lt_succ_self t) (Nat.le_of_succ_le ht) i
        have c1 : UTemp fun (h : {q : AdamHP ι // q.BddFamily T A}) (_ : Reg T (EuclideanSpace ℝ ι)) => h.1.lr t := UTemp.const_bdd (C := A) fun h => h.2.base.lr_le t ht
        have c2 : UTemp fun (h : {q : AdamHP ι // q.BddFamily T A}) (_ : Reg T (EuclideanSpace ℝ ι)) => h.1.wd t * h.1.mask i :=
          UTemp.const_bdd (C := A) fun h => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (h.2.base.mask_le i)).trans (h.2.base.wd_le t ht)
        refine i1.sub (c1.mul (UTemp.add (UTemp.mul ?_ ?_) (c2.mul i1)))
        · refine UTemp.sum _ fun τ hτ => (UTemp.const_bdd (C := 1) fun h => ?_).mul (hg τ (by have := mem_range.1 hτ; omega))
          have h1 := corr_wt h.1.corrected h.2.base.β₁_nonneg h.2.base.β₁_lt (Nat.sub_le t τ)
          rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
          exact h1.2
        · refine UTemp.inv_sqrt (by positivity) fun τ => (UTemp.const_bdd (C := 1) fun h => ?_).mul (hg τ (by omega))
          have h1 := corr_wt h.1.corrected h.2.base.β₂_nonneg h.2.base.β₂_lt (Nat.sub_le t (τ : ℕ))
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.2 h1.2
  have hg : ∀ τ < T, ∀ i, UTemp fun (h : {q : AdamHP ι // q.BddFamily T A}) (r : Reg T (EuclideanSpace ℝ ι)) => decayedGrad ε h.1 r τ i := fun τ hτ i =>
    (utemp_slot (τ + 1) i).add ((UTemp.const_bdd (C := A) fun h => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.2.base.mask_le i)).trans (h.2.l2_le τ hτ)).mul (hθ τ hτ.le i))
  refine ⟨⟨1, fun _ => ContinuousLinearMap.norm_fst_le _ _ _⟩, fun t ht => ?_, fun h t ht r => ?_⟩
  · have hm : ∀ i : ι, UTemp fun (h : {q : AdamHP ι // q.BddFamily T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamFamily ε h.1).regState r t).2.1 i := fun i => by
      simp only [adamFamily_m]
      exact UTemp.sum _ fun τ hτ => (UTemp.const_bdd (C := 1) fun h => ema_wt_bdd h.2.base.β₁_nonneg h.2.base.β₁_lt _).mul (hg τ (by have := mem_range.1 hτ; omega) i)
    have hv : ∀ i : ι, UTemp fun (h : {q : AdamHP ι // q.BddFamily T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamFamily ε h.1).regState r t).2.2 i := fun i => by
      simp only [adamFamily_v]
      refine UTemp.sum _ fun τ hτ => (UTemp.const_bdd (C := 1) fun h => ema_wt_bdd h.2.base.β₂_nonneg h.2.base.β₂_lt _).mul ?_
      simp only [sq]
      exact (hg τ (by have := mem_range.1 hτ; omega) i).mul (hg τ (by have := mem_range.1 hτ; omega) i)
    exact (UTemp.euclid (hθ t ht)).prodMk ((UTemp.euclid hm).prodMk (UTemp.euclid hv))
  · -- one update is differentiable where `v ≥ 0`
    set q := h.1 with hq
    set s := (adamFamily ε q).regState r t with hs
    set g := Reg.slot (t + 1) r with hg'
    have d1 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => p.1.1 i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ (AdamState ι) (EuclideanSpace ℝ ι)))).differentiable
    have d2 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => p.1.2.1 i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.fst ℝ (AdamState ι) (EuclideanSpace ℝ ι))))).differentiable
    have d3 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => p.1.2.2 i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.fst ℝ (AdamState ι) (EuclideanSpace ℝ ι))))).differentiable
    have d4 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => p.2 i := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (AdamState ι) (EuclideanSpace ℝ ι))).differentiable
    have d5 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => p.2 i + q.l2 t * q.mask i * p.1.1 i := fun i => (d4 i).add ((d1 i).const_mul _)
    have e1 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => q.β₁ * p.1.2.1 i + (1 - q.β₁) * (p.2 i + q.l2 t * q.mask i * p.1.1 i) := fun i =>
      ((d2 i).const_mul _).add ((d5 i).const_mul _)
    have e2 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => q.β₂ * p.1.2.2 i + (1 - q.β₂) * (p.2 i + q.l2 t * q.mask i * p.1.1 i) ^ 2 := fun i =>
      ((d3 i).const_mul _).add (((d5 i).pow 2).const_mul _)
    refine DifferentiableAt.prodMk (differentiableAt_euclidean.2 fun i => ?_)
      (DifferentiableAt.prodMk (differentiableAt_euclidean.2 fun i => e1 i _) (differentiableAt_euclidean.2 fun i => e2 i _))
    have h0 := h.2.base.β₂_nonneg
    have h1 := h.2.base.β₂_lt
    have hpos : 0 < (q.β₂ * s.2.2 i + (1 - q.β₂) * (g i + q.l2 t * q.mask i * s.1 i) ^ 2) / biasCorr q.corrected q.β₂ t + ε ^ 2 := by
      have h2 : 0 ≤ s.2.2 i := adamFamily_v_nonneg ε q h0 h1 r t i
      have h3 : 0 ≤ q.β₂ * s.2.2 i + (1 - q.β₂) * (g i + q.l2 t * q.mask i * s.1 i) ^ 2 := add_nonneg (mul_nonneg h0 h2) (mul_nonneg (by linarith) (sq_nonneg _))
      have h4 := div_nonneg h3 (biasCorr_pos q.corrected h0 h1 t).le
      positivity
    have k1 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι =>
        (q.β₂ * p.1.2.2 i + (1 - q.β₂) * (p.2 i + q.l2 t * q.mask i * p.1.1 i) ^ 2) / biasCorr q.corrected q.β₂ t + ε ^ 2) (s, g) := by
      have k0 := ((e2 i (s, g)).mul_const (biasCorr q.corrected q.β₂ t)⁻¹).add_const (ε ^ 2)
      simpa only [div_eq_mul_inv] using k0
    have k3 := (k1.sqrt hpos.ne').fun_inv (Real.sqrt_pos.2 hpos).ne'
    have k0 := (d1 i (s, g)).fun_sub (((((e1 i (s, g)).mul_const (biasCorr q.corrected q.β₁ t)⁻¹).fun_mul k3).fun_add
      ((d1 i (s, g)).const_mul (q.wd t * q.mask i))).const_mul (q.lr t))
    simpa only [div_eq_mul_inv] using k0

end

section main
variable {Z Λ ι : Type} [MeasurableSpace Z] [Fintype ι]

/-- **Error bars for models trained with any member of the Adam family**, uniformly over the bounded family of hyperparameters. -/
theorem adam_family_bars (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) {ε : ℝ} (hε : 0 < ε) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : AdamHP ι) (hq : q.BddFamily T A) (init : Fin K → EuclideanSpace ℝ ι)
      (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        σ ^ 2 ≤ ((M.setup l (adamFamily ε q) init B).cv T (M.regular l (adamFamily_smooth hε T A) ⟨q, hq⟩ init B)).s2 P →
          BarsOK ((M.setup l (adamFamily ε q) init B).cv T (M.regular l (adamFamily_smooth hε T A) ⟨q, hq⟩ init B)) P ((M.setup l (adamFamily ε q) init B).table T) τ z α η := by
  obtain ⟨n₀, hn⟩ := smooth_optimizer_bars M (adamFamily_smooth (ι := ι) hε T A) hK ρ C₀ hσ hz hτ hη
  exact ⟨n₀, fun b hb P _ l q hq init B hi hB hs => hn b hb P l ⟨q, hq⟩ init B hi hB hs⟩

end main

end CVNet
