import CVNet.SmoothOptimizer
/-! # AdamW is a smooth optimizer

`adamW ε q`: Adam with decoupled weight decay, coordinate by coordinate, with bias correction, the damping `ε² > 0` added under the square root, and arbitrary schedules for the
learning rate and the weight decay (`q : AdamWHP ι`).

`adamW_smooth`: over any fixed number of steps the family of all these optimizers with `|lr t|, |wd t| ≤ A`, decay mask in `[-1, 1]` and `0 ≤ β₁, β₂ < 1` is a `SmoothFamily`; the constants are the
same for all hyperparameters of the family. The reason: the second-moment buffer is a combination of squares of past gradients with nonnegative weights, so `v̂ + ε²` is bounded below by
`ε²` for every value of the past gradients, and after bias correction the weights in `m̂` and `v̂` lie in `[0, 1]`. -/

open Finset Function
open scoped ContDiff

namespace CVNet

/-- Hyperparameters of AdamW: learning-rate schedule, weight-decay schedule, decay mask (`1` on decayed coordinates, `0` on the others, usually biases and normalization gains),
and the two decay rates of the moment estimates. -/
structure AdamWHP (ι : Type*) where
  lr : ℕ → ℝ
  wd : ℕ → ℝ
  mask : ι → ℝ
  β₁ : ℝ
  β₂ : ℝ

/-- State of Adam: parameters `θ`, first-moment buffer `m`, second-moment buffer `v`. -/
abbrev AdamState (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι

section
variable {ι : Type*} [Fintype ι]

/-- **AdamW**, state `(θ, m, v)`, started at `(θ₀, 0, 0)`. Step `t = 0, 1, …` with gradient `g`, for every coordinate `i`:
`m ← β₁ m + (1 - β₁) g`, `v ← β₂ v + (1 - β₂) g²`, `m̂ = m / (1 - β₁^{t+1})`, `v̂ = v / (1 - β₂^{t+1})`,
`θ ← θ - lr_t (m̂ / √(v̂ + ε²) + wd_t · mask · θ)`. -/
noncomputable def adamW (ε : ℝ) (q : AdamWHP ι) : Optimizer (EuclideanSpace ℝ ι) (AdamState ι) where
  start θ₀ := (θ₀, 0, 0)
  step t s g :=
    let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => q.β₁ * s.2.1 i + (1 - q.β₁) * g i
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => q.β₂ * s.2.2 i + (1 - q.β₂) * g i ^ 2
    (WithLp.toLp 2 fun i => s.1 i - q.lr t *
      (m i / (1 - q.β₁ ^ (t + 1)) / √(v i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2) + q.wd t * q.mask i * s.1 i), m, v)
  param := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)

/-- The hyperparameters lie in a bounded family: schedules bounded by `A` over the `T` steps, mask in `[-1, 1]`, `0 ≤ β₁, β₂ < 1`. -/
structure AdamWHP.Bdd (q : AdamWHP ι) (T : ℕ) (A : ℝ) : Prop where
  lr_le : ∀ t < T, |q.lr t| ≤ A
  wd_le : ∀ t < T, |q.wd t| ≤ A
  mask_le : ∀ i, |q.mask i| ≤ 1
  β₁_nonneg : 0 ≤ q.β₁
  β₁_lt : q.β₁ < 1
  β₂_nonneg : 0 ≤ q.β₂
  β₂_lt : q.β₂ < 1

/-! ## The moment buffers as weighted sums of past gradients -/

/-- An exponential moving average started at zero is a weighted sum. -/
theorem ema_eq_sum (β : ℝ) (a u : ℕ → ℝ) (h0 : u 0 = 0) (h : ∀ t, u (t + 1) = β * u t + (1 - β) * a t) (t : ℕ) :
    u t = ∑ τ ∈ range t, (1 - β) * β ^ (t - 1 - τ) * a τ := by
  induction t with
  | zero => rw [h0, range_zero, sum_empty]
  | succ t ih =>
    rw [h, ih, sum_range_succ, mul_sum]
    congr 1
    · refine sum_congr rfl fun τ hτ => ?_
      have h1 := mem_range.1 hτ
      have h2 : t + 1 - 1 - τ = (t - 1 - τ) + 1 := by omega
      rw [h2, pow_succ]
      ring
    · have h2 : t + 1 - 1 - t = 0 := by omega
      rw [h2, pow_zero, mul_one]

theorem ema_wt_bdd {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (k : ℕ) : |(1 - β) * β ^ k| ≤ 1 := by
  have h2 : 0 ≤ β ^ k := pow_nonneg h0 k
  have h3 : β ^ k ≤ 1 := pow_le_one₀ h0 h1.le
  rw [abs_of_nonneg (mul_nonneg (by linarith) h2)]
  nlinarith

/-- After bias correction every weight lies in `[0, 1]`, whatever the decay rate. -/
theorem ema_corr_wt {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {k t : ℕ} (hk : k ≤ t) :
    0 ≤ (1 - β) * β ^ k / (1 - β ^ (t + 1)) ∧ (1 - β) * β ^ k / (1 - β ^ (t + 1)) ≤ 1 := by
  have h2 : 0 ≤ β ^ k := pow_nonneg h0 k
  have h3 : β ^ k ≤ 1 := pow_le_one₀ h0 h1.le
  have h4 : β ^ (t + 1) < 1 := pow_lt_one₀ h0 h1 (Nat.succ_ne_zero t)
  have h5 : β ^ (t + 1) ≤ β ^ (k + 1) := pow_le_pow_of_le_one h0 h1.le (by omega)
  refine ⟨div_nonneg (mul_nonneg (by linarith) h2) (by linarith), (div_le_one (by linarith)).2 ?_⟩
  rw [pow_succ β k] at h5
  nlinarith

variable {T : ℕ} (ε : ℝ) (q : AdamWHP ι)

/-- The first-moment buffer is a weighted sum of the past gradients. -/
theorem adamW_m (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((adamW ε q).regState r t).2.1 i = ∑ τ ∈ range t, (1 - q.β₁) * q.β₁ ^ (t - 1 - τ) * Reg.slot (τ + 1) r i :=
  ema_eq_sum q.β₁ (fun τ => Reg.slot (τ + 1) r i) (fun t => ((adamW ε q).regState r t).2.1 i) rfl (fun _ => rfl) t

/-- The second-moment buffer is a weighted sum of squares of the past gradients. -/
theorem adamW_v (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((adamW ε q).regState r t).2.2 i = ∑ τ ∈ range t, (1 - q.β₂) * q.β₂ ^ (t - 1 - τ) * Reg.slot (τ + 1) r i ^ 2 :=
  ema_eq_sum q.β₂ (fun τ => Reg.slot (τ + 1) r i ^ 2) (fun t => ((adamW ε q).regState r t).2.2 i) rfl (fun _ => rfl) t

theorem adamW_v_nonneg (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) : 0 ≤ ((adamW ε q).regState r t).2.2 i := by
  rw [adamW_v]
  exact sum_nonneg fun τ _ => mul_nonneg (mul_nonneg (by linarith) (pow_nonneg h0 _)) (sq_nonneg _)

/-- The parameters after one more step, with the bias-corrected moments written as weighted sums of the gradients. -/
theorem adamW_theta_succ (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((adamW ε q).regState r (t + 1)).1 i = ((adamW ε q).regState r t).1 i - q.lr t *
      ((∑ τ ∈ range (t + 1), (1 - q.β₁) * q.β₁ ^ (t - τ) / (1 - q.β₁ ^ (t + 1)) * Reg.slot (τ + 1) r i)
          * (√(ε ^ 2 + ∑ τ : Fin (t + 1), (√((1 - q.β₂) * q.β₂ ^ (t - (τ : ℕ)) / (1 - q.β₂ ^ (t + 1))) * Reg.slot ((τ : ℕ) + 1) r i) ^ 2))⁻¹
        + q.wd t * q.mask i * ((adamW ε q).regState r t).1 i) := by
  have hm : ((adamW ε q).regState r (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1))
      = ∑ τ ∈ range (t + 1), (1 - q.β₁) * q.β₁ ^ (t - τ) / (1 - q.β₁ ^ (t + 1)) * Reg.slot (τ + 1) r i := by
    rw [adamW_m, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [Nat.add_sub_cancel]
    ring
  have hv : ((adamW ε q).regState r (t + 1)).2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2
      = ε ^ 2 + ∑ τ : Fin (t + 1), (√((1 - q.β₂) * q.β₂ ^ (t - (τ : ℕ)) / (1 - q.β₂ ^ (t + 1))) * Reg.slot ((τ : ℕ) + 1) r i) ^ 2 := by
    rw [adamW_v, sum_div, add_comm]
    congr 1
    rw [Finset.sum_range]
    refine sum_congr rfl fun τ _ => ?_
    rw [Nat.add_sub_cancel, mul_pow, Real.sq_sqrt (ema_corr_wt h0 h1 (Nat.sub_le _ _)).1]
    ring
  rw [← hm, ← hv, ← div_eq_mul_inv]
  rfl

/-! ## Smoothness -/

theorem utemp_slot {H : Type*} (t : ℕ) (i : ι) : UTemp fun (_ : H) (r : Reg T (EuclideanSpace ℝ ι)) => Reg.slot t r i :=
  UTemp.of_temperate ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp (Reg.slot (T := T) (Θ := EuclideanSpace ℝ ι) t)).hasTemperateGrowth

/-- One AdamW update is differentiable, jointly in the state and the gradient, at every state whose second-moment buffer is nonnegative. -/
theorem adamW_step_differentiableAt {ε : ℝ} (hε : 0 < ε) {q : AdamWHP ι} (h0 : 0 ≤ q.β₂) (h1' : q.β₂ < 1) (t : ℕ) (s : AdamState ι) (g : EuclideanSpace ℝ ι)
    (hv : ∀ i, 0 ≤ s.2.2 i) : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => (adamW ε q).step t p.1 p.2) (s, g) := by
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
  have e1 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => q.β₁ * p.1.2.1 i + (1 - q.β₁) * p.2 i := fun i =>
    ((d2 i).const_mul _).add ((d4 i).const_mul _)
  have e2 : ∀ i : ι, Differentiable ℝ fun p : AdamState ι × EuclideanSpace ℝ ι => q.β₂ * p.1.2.2 i + (1 - q.β₂) * p.2 i ^ 2 := fun i =>
    ((d3 i).const_mul _).add (((d4 i).pow 2).const_mul _)
  refine DifferentiableAt.prodMk (differentiableAt_euclidean.2 fun i => ?_)
    (DifferentiableAt.prodMk (differentiableAt_euclidean.2 fun i => e1 i _) (differentiableAt_euclidean.2 fun i => e2 i _))
  have hpos : 0 < (q.β₂ * s.2.2 i + (1 - q.β₂) * g i ^ 2) / (1 - q.β₂ ^ (t + 1)) + ε ^ 2 := by
    have h1 : 0 ≤ s.2.2 i := hv i
    have h2 : 0 ≤ q.β₂ * s.2.2 i + (1 - q.β₂) * g i ^ 2 :=
      add_nonneg (mul_nonneg h0 h1) (mul_nonneg (by linarith [h1']) (sq_nonneg _))
    have h3 : q.β₂ ^ (t + 1) < 1 := pow_lt_one₀ h0 h1' (Nat.succ_ne_zero t)
    have h4 := div_nonneg h2 (sub_nonneg.2 h3.le)
    positivity
  have k1 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι =>
      (q.β₂ * p.1.2.2 i + (1 - q.β₂) * p.2 i ^ 2) / (1 - q.β₂ ^ (t + 1)) + ε ^ 2) (s, g) := by
    have k0 := ((e2 i (s, g)).mul_const (1 - q.β₂ ^ (t + 1))⁻¹).add_const (ε ^ 2)
    simpa only [div_eq_mul_inv] using k0
  have k2 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι =>
      √((q.β₂ * p.1.2.2 i + (1 - q.β₂) * p.2 i ^ 2) / (1 - q.β₂ ^ (t + 1)) + ε ^ 2)) (s, g) := k1.sqrt hpos.ne'
  have k3 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι =>
      (√((q.β₂ * p.1.2.2 i + (1 - q.β₂) * p.2 i ^ 2) / (1 - q.β₂ ^ (t + 1)) + ε ^ 2))⁻¹) (s, g) :=
    k2.fun_inv (Real.sqrt_pos.2 hpos).ne'
  have k4 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => p.1.1 i - q.lr t *
      ((q.β₁ * p.1.2.1 i + (1 - q.β₁) * p.2 i) / (1 - q.β₁ ^ (t + 1))
          / √((q.β₂ * p.1.2.2 i + (1 - q.β₂) * p.2 i ^ 2) / (1 - q.β₂ ^ (t + 1)) + ε ^ 2)
        + q.wd t * q.mask i * p.1.1 i)) (s, g) := by
    have k0 := (d1 i (s, g)).fun_sub (((((e1 i (s, g)).mul_const (1 - q.β₁ ^ (t + 1))⁻¹).fun_mul k3).fun_add
      ((d1 i (s, g)).const_mul (q.wd t * q.mask i))).const_mul (q.lr t))
    simpa only [div_eq_mul_inv] using k0
  exact k4

/-- **AdamW is a smooth optimizer, uniformly over its hyperparameters.** `ε > 0`, the number of steps `T` and the bound `A` on the schedules are fixed; learning rates, weight decays, mask, `β₁`
and `β₂` are arbitrary within the bounds. -/
theorem adamW_smooth {ε : ℝ} (hε : 0 < ε) (T : ℕ) (A : ℝ) : SmoothFamily T fun h : {q : AdamWHP ι // q.Bdd T A} => adamW ε h.1 where
  param_bdd := ⟨1, fun _ => ContinuousLinearMap.norm_fst_le _ _ _⟩
  state_temp t ht := by
    have hm : ∀ (t : ℕ) (i : ι), UTemp fun (h : {q : AdamWHP ι // q.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamW ε h.1).regState r t).2.1 i := fun t i => by
      simp only [adamW_m]
      exact UTemp.sum _ fun τ _ => (UTemp.const_bdd (C := 1) fun h => ema_wt_bdd h.2.β₁_nonneg h.2.β₁_lt _).mul (utemp_slot _ i)
    have hv : ∀ (t : ℕ) (i : ι), UTemp fun (h : {q : AdamWHP ι // q.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamW ε h.1).regState r t).2.2 i := fun t i => by
      simp only [adamW_v]
      refine UTemp.sum _ fun τ _ => (UTemp.const_bdd (C := 1) fun h => ema_wt_bdd h.2.β₂_nonneg h.2.β₂_lt _).mul ?_
      simp only [sq]
      exact (utemp_slot _ i).mul (utemp_slot _ i)
    have hθ : ∀ t ≤ T, ∀ i : ι, UTemp fun (h : {q : AdamWHP ι // q.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamW ε h.1).regState r t).1 i := by
      intro t
      induction t with
      | zero => exact fun _ i => utemp_slot 0 i
      | succ t ih =>
        intro ht i
        have e : (fun (h : {q : AdamWHP ι // q.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((adamW ε h.1).regState r (t + 1)).1 i) = fun h r => _ :=
          funext fun h => funext fun r => adamW_theta_succ ε h.1 h.2.β₂_nonneg h.2.β₂_lt r t i
        rw [e]
        have i1 := ih (Nat.le_of_succ_le ht) i
        have c1 : UTemp fun (h : {q : AdamWHP ι // q.Bdd T A}) (_ : Reg T (EuclideanSpace ℝ ι)) => h.1.lr t := UTemp.const_bdd (C := A) fun h => h.2.lr_le t ht
        have c2 : UTemp fun (h : {q : AdamWHP ι // q.Bdd T A}) (_ : Reg T (EuclideanSpace ℝ ι)) => h.1.wd t * h.1.mask i :=
          UTemp.const_bdd (C := A) fun h => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (h.2.mask_le i)).trans (h.2.wd_le t ht)
        refine i1.sub (c1.mul (UTemp.add (UTemp.mul ?_ ?_) (c2.mul i1)))
        · refine UTemp.sum _ fun τ _ => (UTemp.const_bdd (C := 1) fun h => ?_).mul (utemp_slot _ i)
          have h1 := ema_corr_wt h.2.β₁_nonneg h.2.β₁_lt (Nat.sub_le t τ)
          rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
          exact h1.2
        · refine UTemp.inv_sqrt (by positivity) fun τ => (UTemp.const_bdd (C := 1) fun h => ?_).mul (utemp_slot _ i)
          have h1 := ema_corr_wt h.2.β₂_nonneg h.2.β₂_lt (Nat.sub_le t (τ : ℕ))
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_one.2 h1.2
    exact (UTemp.euclid (hθ t ht)).prodMk ((UTemp.euclid (hm t)).prodMk (UTemp.euclid (hv t)))
  step_diff h t ht r := adamW_step_differentiableAt hε h.2.β₂_nonneg h.2.β₂_lt t _ _ fun i => adamW_v_nonneg ε h.1 h.2.β₂_nonneg h.2.β₂_lt r t i

end

end CVNet
