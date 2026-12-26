import CVNet.FineTuningRecipe
import CVNet.BertMiniAdamW
import CVNet.Qwen3AdamW
/-! # AdamW with a damping of the size of the gradients

Adam divides every coordinate of the averaged gradient by the root of its own second moment, and the usual damping `ε = 10⁻⁸` is far below the size of a gradient. `pooledAdamW ε P q` divides coordinate `i` by
`√(∑ j, P i j * v̂ j + ε²)` with fixed nonnegative weights `P`. Two choices of `P`:

* the identity: this is AdamW (`pooledAdamW_identity`);
* `tensorMean tensor a`: the number under the root is `v̂ i + a² * (mean of v̂ over the tensor of i) + ε²` (`tensorMean_sum`), so that the damping has the size of the gradients of the tensor. This optimizer is
  `tensorAdamW ε a tensor q`; `tensorAdamW_step` spells out one step.

The number under the root is `ε²` plus a sum of squares of past gradients with nonnegative bounded weights, for every value of the past gradients. Hence both are smooth optimizers, uniformly over the hyperparameters
(`pooledAdamW_smooth`, `tensorAdamW_smooth`), and the error bars hold:

* `pooled_adamw_bars`: any model with smooth losses;
* `transformer_tensor_adamw_recipe`: the Transformer classifier with clipping, noise in the training passes, random initial parameters and random batches;
* `bert_mini_tensor_adamw_recipe`, `qwen3_lora_tensor_adamw_recipe`: the two released shapes, with dropout.

`PooledDampingExample` contains a closed example. The tangents of the leave-one-out reading are those of this same update rule: the derivative also goes through the mean of `v̂`. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet
universe v

/-- A smooth family of optimizers, indexed in another way. -/
theorem SmoothFamily.reindex {H H' Θ V : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℕ} {O : H → Optimizer Θ V} (hO : SmoothFamily T O) (idx : H' → H) :
    SmoothFamily T fun h => O (idx h) where
  param_bdd := by
    obtain ⟨C, hC⟩ := hO.param_bdd
    exact ⟨C, fun h => hC (idx h)⟩
  state_temp t ht := (hO.state_temp t ht).reindex idx
  step_diff h := hO.step_diff (idx h)

section def_
variable {ι : Type*} [Fintype ι]

/-- **AdamW with pooled second moments**, state `(θ, m, v)`, started at `(θ₀, 0, 0)`. Step `t = 0, 1, …` with gradient `g`, for every coordinate `i`: `m ← β₁ m + (1 - β₁) g`, `v ← β₂ v + (1 - β₂) g²`,
`m̂ = m / (1 - β₁^{t+1})`, `v̂ = v / (1 - β₂^{t+1})`, `θ_i ← θ_i - lr_t (m̂_i / √(∑ j, P i j * v̂_j + ε²) + wd_t · mask_i · θ_i)`. -/
noncomputable def pooledAdamW (ε : ℝ) (P : ι → ι → ℝ) (q : AdamWHP ι) : Optimizer (EuclideanSpace ℝ ι) (AdamState ι) where
  start θ₀ := (θ₀, 0, 0)
  step t s g :=
    let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => q.β₁ * s.2.1 i + (1 - q.β₁) * g i
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => q.β₂ * s.2.2 i + (1 - q.β₂) * g i ^ 2
    (WithLp.toLp 2 fun i => s.1 i - q.lr t *
      (m i / (1 - q.β₁ ^ (t + 1)) / √(∑ j, P i j * (v j / (1 - q.β₂ ^ (t + 1))) + ε ^ 2) + q.wd t * q.mask i * s.1 i), m, v)
  param := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)

open scoped Classical in
/-- With the identity as weights this is AdamW. -/
theorem pooledAdamW_identity (ε : ℝ) (q : AdamWHP ι) : pooledAdamW ε (fun i j => if i = j then 1 else 0) q = adamW ε q := by
  unfold pooledAdamW adamW
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

open scoped Classical in
/-- The weights `1` on the diagonal plus `a² / size` on the tensor of the coordinate; `tensor i` is the tensor to which the coordinate `i` belongs. -/
noncomputable def tensorMean {β : Type*} (tensor : ι → β) (a : ℝ) (i j : ι) : ℝ := (if i = j then 1 else 0) + if tensor j = tensor i then a ^ 2 / #{k | tensor k = tensor i} else 0

open scoped Classical in
/-- Pooling with these weights: the coordinate itself plus `a²` times the mean over its tensor. -/
theorem tensorMean_sum {β : Type*} (tensor : ι → β) (a : ℝ) (x : ι → ℝ) (i : ι) :
    ∑ j, tensorMean tensor a i j * x j = x i + a ^ 2 * ((∑ j with tensor j = tensor i, x j) / #{j | tensor j = tensor i}) := by
  unfold tensorMean
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  congr 1
  rw [← sum_filter, ← mul_sum]
  ring

theorem tensorMean_bdd {β : Type*} (tensor : ι → β) (a : ℝ) (i j : ι) : 0 ≤ tensorMean tensor a i j ∧ tensorMean tensor a i j ≤ 1 + a ^ 2 := by
  classical
  have h : 0 < #{k | tensor k = tensor i} := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩⟩
  have h0 : (1 : ℝ) ≤ #{k | tensor k = tensor i} := by exact_mod_cast h
  have h1 : 0 ≤ a ^ 2 / #{k | tensor k = tensor i} := by positivity
  have h2 : a ^ 2 / #{k | tensor k = tensor i} ≤ a ^ 2 := div_le_self (sq_nonneg a) h0
  have h3 : tensorMean tensor a i j = (if i = j then 1 else 0) + if tensor j = tensor i then a ^ 2 / #{k | tensor k = tensor i} else 0 := by
    unfold tensorMean
    congr!
  rw [h3]
  have h4 := sq_nonneg a
  constructor <;> split_ifs <;> linarith

/-- **AdamW with the damping `a² · mean v̂ + ε²`**, the mean over the tensor of the coordinate. -/
noncomputable def tensorAdamW {β : Type*} (ε a : ℝ) (tensor : ι → β) (q : AdamWHP ι) : Optimizer (EuclideanSpace ℝ ι) (AdamState ι) := pooledAdamW ε (tensorMean tensor a) q

open scoped Classical in
/-- **One step, line by line**: with `(θ', m', v')` the new state and `v̂ = v' / (1 - β₂^{t+1})`, coordinate `i` moves by `-lr_t (m'_i / (1 - β₁^{t+1}) / √(v̂_i + a² · mean v̂ + ε²) + wd_t · mask_i · θ_i)`, the mean over the tensor
of `i`. -/
theorem tensorAdamW_step {β : Type*} (ε a : ℝ) (tensor : ι → β) (q : AdamWHP ι) (t : ℕ) (s : AdamState ι) (g : EuclideanSpace ℝ ι) (i : ι) :
    let s' := (tensorAdamW ε a tensor q).step t s g
    let vhat := fun j => s'.2.2 j / (1 - q.β₂ ^ (t + 1))
    s'.2.1 i = q.β₁ * s.2.1 i + (1 - q.β₁) * g i ∧ s'.2.2 i = q.β₂ * s.2.2 i + (1 - q.β₂) * g i ^ 2 ∧
    s'.1 i = s.1 i - q.lr t * (s'.2.1 i / (1 - q.β₁ ^ (t + 1)) / √(vhat i + a ^ 2 * ((∑ j with tensor j = tensor i, vhat j) / #{j | tensor j = tensor i}) + ε ^ 2)
      + q.wd t * q.mask i * s.1 i) := by
  intro s' vhat
  refine ⟨rfl, rfl, ?_⟩
  rw [← tensorMean_sum tensor a vhat i]
  rfl

/-! ## Smoothness -/

variable {T : ℕ} (ε : ℝ) (P : ι → ι → ℝ) (q : AdamWHP ι)

theorem pooledAdamW_m (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((pooledAdamW ε P q).regState r t).2.1 i = ∑ τ ∈ range t, (1 - q.β₁) * q.β₁ ^ (t - 1 - τ) * Reg.slot (τ + 1) r i :=
  ema_eq_sum q.β₁ (fun τ => Reg.slot (τ + 1) r i) (fun t => ((pooledAdamW ε P q).regState r t).2.1 i) rfl (fun _ => rfl) t

theorem pooledAdamW_v (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((pooledAdamW ε P q).regState r t).2.2 i = ∑ τ ∈ range t, (1 - q.β₂) * q.β₂ ^ (t - 1 - τ) * Reg.slot (τ + 1) r i ^ 2 :=
  ema_eq_sum q.β₂ (fun τ => Reg.slot (τ + 1) r i ^ 2) (fun t => ((pooledAdamW ε P q).regState r t).2.2 i) rfl (fun _ => rfl) t

theorem pooledAdamW_v_nonneg (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) : 0 ≤ ((pooledAdamW ε P q).regState r t).2.2 i := by
  rw [pooledAdamW_v]
  exact sum_nonneg fun τ _ => mul_nonneg (mul_nonneg (by linarith) (pow_nonneg h0 _)) (sq_nonneg _)

/-- The parameters after one more step: the number under the root is `ε²` plus a sum of squares of past gradients. -/
theorem pooledAdamW_theta_succ (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (hP : ∀ i j, 0 ≤ P i j) (r : Reg T (EuclideanSpace ℝ ι)) (t : ℕ) (i : ι) :
    ((pooledAdamW ε P q).regState r (t + 1)).1 i = ((pooledAdamW ε P q).regState r t).1 i - q.lr t *
      ((∑ τ ∈ range (t + 1), (1 - q.β₁) * q.β₁ ^ (t - τ) / (1 - q.β₁ ^ (t + 1)) * Reg.slot (τ + 1) r i)
          * (√(ε ^ 2 + ∑ p : ι × Fin (t + 1), (√(P i p.1 * ((1 - q.β₂) * q.β₂ ^ (t - (p.2 : ℕ)) / (1 - q.β₂ ^ (t + 1)))) * Reg.slot ((p.2 : ℕ) + 1) r p.1) ^ 2))⁻¹
        + q.wd t * q.mask i * ((pooledAdamW ε P q).regState r t).1 i) := by
  have hm : ((pooledAdamW ε P q).regState r (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1))
      = ∑ τ ∈ range (t + 1), (1 - q.β₁) * q.β₁ ^ (t - τ) / (1 - q.β₁ ^ (t + 1)) * Reg.slot (τ + 1) r i := by
    rw [pooledAdamW_m, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [Nat.add_sub_cancel]
    ring
  have hv : ∑ j, P i j * (((pooledAdamW ε P q).regState r (t + 1)).2.2 j / (1 - q.β₂ ^ (t + 1))) + ε ^ 2
      = ε ^ 2 + ∑ p : ι × Fin (t + 1), (√(P i p.1 * ((1 - q.β₂) * q.β₂ ^ (t - (p.2 : ℕ)) / (1 - q.β₂ ^ (t + 1)))) * Reg.slot ((p.2 : ℕ) + 1) r p.1) ^ 2 := by
    rw [add_comm, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [pooledAdamW_v, sum_div, Finset.sum_range, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Nat.add_sub_cancel, mul_pow, Real.sq_sqrt (mul_nonneg (hP i j) (ema_corr_wt h0 h1 (Nat.sub_le _ _)).1)]
    ring
  rw [← hm, ← hv, ← div_eq_mul_inv]
  rfl

/-- One update is differentiable, jointly in the state and the gradient, at every state whose second-moment buffer is nonnegative. -/
theorem pooledAdamW_step_differentiableAt {ε : ℝ} (hε : 0 < ε) {P : ι → ι → ℝ} (hP : ∀ i j, 0 ≤ P i j) {q : AdamWHP ι} (h0 : 0 ≤ q.β₂) (h1' : q.β₂ < 1) (t : ℕ) (s : AdamState ι) (g : EuclideanSpace ℝ ι)
    (hv : ∀ i, 0 ≤ s.2.2 i) : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => (pooledAdamW ε P q).step t p.1 p.2) (s, g) := by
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
  have hpos : 0 < ∑ j, P i j * ((q.β₂ * s.2.2 j + (1 - q.β₂) * g j ^ 2) / (1 - q.β₂ ^ (t + 1))) + ε ^ 2 := by
    have h3 : q.β₂ ^ (t + 1) < 1 := pow_lt_one₀ h0 h1' (Nat.succ_ne_zero t)
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => mul_nonneg (hP i j) (div_nonneg (add_nonneg (mul_nonneg h0 (hv j)) (mul_nonneg (by linarith) (sq_nonneg _))) (sub_nonneg.2 h3.le))) (pow_pos hε 2)
  have k1 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => ∑ j, P i j * ((q.β₂ * p.1.2.2 j + (1 - q.β₂) * p.2 j ^ 2) / (1 - q.β₂ ^ (t + 1))) + ε ^ 2) (s, g) := by
    have k0 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => ∑ j, P i j * ((q.β₂ * p.1.2.2 j + (1 - q.β₂) * p.2 j ^ 2) * (1 - q.β₂ ^ (t + 1))⁻¹)) (s, g) :=
      DifferentiableAt.fun_sum fun j _ => ((e2 j (s, g)).mul_const _).const_mul _
    simpa only [div_eq_mul_inv] using k0.add_const (ε ^ 2)
  have k2 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => √(∑ j, P i j * ((q.β₂ * p.1.2.2 j + (1 - q.β₂) * p.2 j ^ 2) / (1 - q.β₂ ^ (t + 1))) + ε ^ 2)) (s, g) := k1.sqrt hpos.ne'
  have k3 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => (√(∑ j, P i j * ((q.β₂ * p.1.2.2 j + (1 - q.β₂) * p.2 j ^ 2) / (1 - q.β₂ ^ (t + 1))) + ε ^ 2))⁻¹) (s, g) :=
    k2.fun_inv (Real.sqrt_pos.2 hpos).ne'
  have k4 : DifferentiableAt ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => p.1.1 i - q.lr t *
      ((q.β₁ * p.1.2.1 i + (1 - q.β₁) * p.2 i) / (1 - q.β₁ ^ (t + 1)) / √(∑ j, P i j * ((q.β₂ * p.1.2.2 j + (1 - q.β₂) * p.2 j ^ 2) / (1 - q.β₂ ^ (t + 1))) + ε ^ 2)
        + q.wd t * q.mask i * p.1.1 i)) (s, g) := by
    have k0 := (d1 i (s, g)).fun_sub (((((e1 i (s, g)).mul_const (1 - q.β₁ ^ (t + 1))⁻¹).fun_mul k3).fun_add ((d1 i (s, g)).const_mul (q.wd t * q.mask i))).const_mul (q.lr t))
    simpa only [div_eq_mul_inv] using k0
  exact k4

/-- **AdamW with pooled second moments is a smooth optimizer, uniformly over its hyperparameters.** `ε > 0`, the number of steps `T` and the bound `A` are fixed; the weights `0 ≤ P i j ≤ A`, learning rates, weight decays, mask, `β₁` and
`β₂` are arbitrary within the bounds. -/
theorem pooledAdamW_smooth {ε : ℝ} (hε : 0 < ε) (T : ℕ) (A : ℝ) :
    SmoothFamily T fun h : {p : (ι → ι → ℝ) × AdamWHP ι // (∀ i j, 0 ≤ p.1 i j ∧ p.1 i j ≤ A) ∧ p.2.Bdd T A} => pooledAdamW ε h.1.1 h.1.2 where
  param_bdd := ⟨1, fun _ => ContinuousLinearMap.norm_fst_le _ _ _⟩
  state_temp t ht := by
    have hm : ∀ (t : ℕ) (i : ι), UTemp fun (h : {p : (ι → ι → ℝ) × AdamWHP ι // (∀ i j, 0 ≤ p.1 i j ∧ p.1 i j ≤ A) ∧ p.2.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) =>
        ((pooledAdamW ε h.1.1 h.1.2).regState r t).2.1 i := fun t i => by
      simp only [pooledAdamW_m]
      exact UTemp.sum _ fun τ _ => (UTemp.const_bdd (C := 1) fun h => ema_wt_bdd h.2.2.β₁_nonneg h.2.2.β₁_lt _).mul (utemp_slot _ i)
    have hv : ∀ (t : ℕ) (i : ι), UTemp fun (h : {p : (ι → ι → ℝ) × AdamWHP ι // (∀ i j, 0 ≤ p.1 i j ∧ p.1 i j ≤ A) ∧ p.2.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) =>
        ((pooledAdamW ε h.1.1 h.1.2).regState r t).2.2 i := fun t i => by
      simp only [pooledAdamW_v]
      refine UTemp.sum _ fun τ _ => (UTemp.const_bdd (C := 1) fun h => ema_wt_bdd h.2.2.β₂_nonneg h.2.2.β₂_lt _).mul ?_
      simp only [sq]
      exact (utemp_slot _ i).mul (utemp_slot _ i)
    have hθ : ∀ t ≤ T, ∀ i : ι, UTemp fun (h : {p : (ι → ι → ℝ) × AdamWHP ι // (∀ i j, 0 ≤ p.1 i j ∧ p.1 i j ≤ A) ∧ p.2.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) =>
        ((pooledAdamW ε h.1.1 h.1.2).regState r t).1 i := by
      intro t
      induction t with
      | zero => exact fun _ i => utemp_slot 0 i
      | succ t ih =>
        intro ht i
        have e : (fun (h : {p : (ι → ι → ℝ) × AdamWHP ι // (∀ i j, 0 ≤ p.1 i j ∧ p.1 i j ≤ A) ∧ p.2.Bdd T A}) (r : Reg T (EuclideanSpace ℝ ι)) => ((pooledAdamW ε h.1.1 h.1.2).regState r (t + 1)).1 i) = fun h r => _ :=
          funext fun h => funext fun r => pooledAdamW_theta_succ ε h.1.1 h.1.2 h.2.2.β₂_nonneg h.2.2.β₂_lt (fun i j => (h.2.1 i j).1) r t i
        rw [e]
        have i1 := ih (Nat.le_of_succ_le ht) i
        have c1 : UTemp fun (h : {p : (ι → ι → ℝ) × AdamWHP ι // (∀ i j, 0 ≤ p.1 i j ∧ p.1 i j ≤ A) ∧ p.2.Bdd T A}) (_ : Reg T (EuclideanSpace ℝ ι)) => h.1.2.lr t :=
          UTemp.const_bdd (C := A) fun h => h.2.2.lr_le t ht
        have c2 : UTemp fun (h : {p : (ι → ι → ℝ) × AdamWHP ι // (∀ i j, 0 ≤ p.1 i j ∧ p.1 i j ≤ A) ∧ p.2.Bdd T A}) (_ : Reg T (EuclideanSpace ℝ ι)) => h.1.2.wd t * h.1.2.mask i :=
          UTemp.const_bdd (C := A) fun h => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (h.2.2.mask_le i)).trans (h.2.2.wd_le t ht)
        refine i1.sub (c1.mul (UTemp.add (UTemp.mul ?_ ?_) (c2.mul i1)))
        · refine UTemp.sum _ fun τ _ => (UTemp.const_bdd (C := 1) fun h => ?_).mul (utemp_slot _ i)
          have h1 := ema_corr_wt h.2.2.β₁_nonneg h.2.2.β₁_lt (Nat.sub_le t τ)
          rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
          exact h1.2
        · refine UTemp.inv_sqrt (by positivity) fun p => (UTemp.const_bdd (C := √A) fun h => ?_).mul (utemp_slot _ p.1)
          have h1 := ema_corr_wt h.2.2.β₂_nonneg h.2.2.β₂_lt (Nat.sub_le t (p.2 : ℕ))
          have h2 := h.2.1 i p.1
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt ((mul_le_of_le_one_right h2.1 h1.2).trans h2.2)
    exact (UTemp.euclid (hθ t ht)).prodMk ((UTemp.euclid (hm t)).prodMk (UTemp.euclid (hv t)))
  step_diff h t ht r := pooledAdamW_step_differentiableAt hε (fun i j => (h.2.1 i j).1) h.2.2.β₂_nonneg h.2.2.β₂_lt t _ _ fun i => pooledAdamW_v_nonneg ε h.1.1 h.1.2 h.2.2.β₂_nonneg h.2.2.β₂_lt r t i

omit [Fintype ι] in
theorem AdamWHP.Bdd.mono {q : AdamWHP ι} {T : ℕ} {A A' : ℝ} (h : q.Bdd T A) (hA : A ≤ A') : q.Bdd T A' where
  lr_le t ht := (h.lr_le t ht).trans hA
  wd_le t ht := (h.wd_le t ht).trans hA
  mask_le := h.mask_le
  β₁_nonneg := h.β₁_nonneg
  β₁_lt := h.β₁_lt
  β₂_nonneg := h.β₂_nonneg
  β₂_lt := h.β₂_lt

/-- **AdamW with the damping `a² · mean v̂ + ε²` is a smooth optimizer, uniformly over its hyperparameters.** -/
theorem tensorAdamW_smooth {β : Type*} {ε : ℝ} (hε : 0 < ε) (a : ℝ) (tensor : ι → β) (T : ℕ) (A : ℝ) : SmoothFamily T fun h : {q : AdamWHP ι // q.Bdd T A} => tensorAdamW ε a tensor h.1 :=
  (pooledAdamW_smooth (ι := ι) hε T (max A (1 + a ^ 2))).reindex fun h : {q : AdamWHP ι // q.Bdd T A} =>
    ⟨(tensorMean tensor a, h.1), fun i j => ⟨(tensorMean_bdd tensor a i j).1, (tensorMean_bdd tensor a i j).2.trans (le_max_right _ _)⟩, h.2.mono (le_max_left _ _)⟩

end def_

/-! ## Error bars -/

section main
variable {Z Λ ι : Type} [MeasurableSpace Z] [Fintype ι]

/-- **Error bars for models trained with AdamW with pooled second moments**, uniformly over the weights `0 ≤ W i j ≤ A` and all hyperparameters in the bounded family. -/
theorem pooled_adamw_bars (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) {ε : ℝ} (hε : 0 < ε) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ A) (q : AdamWHP ι) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ ι)
      (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        σ ^ 2 ≤ ((M.setup l (pooledAdamW ε W q) init B).cv T (M.regular l (pooledAdamW_smooth hε T A) ⟨(W, q), hW, hq⟩ init B)).s2 P →
          BarsOK ((M.setup l (pooledAdamW ε W q) init B).cv T (M.regular l (pooledAdamW_smooth hε T A) ⟨(W, q), hW, hq⟩ init B)) P ((M.setup l (pooledAdamW ε W q) init B).table T) τ z α η := by
  obtain ⟨n₀, hn⟩ := smooth_optimizer_bars M (pooledAdamW_smooth (ι := ι) hε T A) hK ρ C₀ hσ hz hτ hη
  exact ⟨n₀, fun b hb P _ l W hW q hq init B hi hB hs => hn b hb P l ⟨(W, q), hW, hq⟩ init B hi hB hs⟩

end main

/-- **Error bars for fine-tuning a Transformer as it is run, damping of the size of the gradients.** The setting is that of `transformer_fine_tuning_recipe`, with `tensorAdamW ε a tensor` in place of AdamW: `tensor` is any grouping of the
trainable parameters into tensors, `a` any real number, `ε > 0`; one step divides the averaged gradient by `√(v̂ + a² · mean v̂ + ε²)`, the mean over the tensor (`tensorAdamW_step`). -/
theorem transformer_tensor_adamw_recipe (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K)
    {N : Type} [MeasurableSpace N] [Finite N] [MeasurableSingletonClass N] (noise : N → TfNoise c f) {β : Type*} (tensor : f.Ix → β) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P] (μ : Measure (Fin K → Fin T → N))
        [IsProbabilityMeasure μ], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A) (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Ω → Fin K → EuclideanSpace ℝ f.Ix)
          (B : Ω → Fin K → ℕ → Finset (Pt K b)), SeedInit C₀ init → SeedBatches K b T ρ B →
            let M := tfNoisyModel c f hR ce K T noise
            let O := (tensorAdamW ε a tensor q).clip lvl
            let cv := fun w => M.cv w₀ ((tensorAdamW_smooth hε a tensor T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)
            (∀ w, TfNoisySteps c f hR ce (T := T) noise w₀ O (init w) (B w)) ∧
            SeedBars ν cv (withNoise P μ) (fun w => (M.setup w₀ O (init w) (B w)).table T)
              {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b (withNoise P μ) ≤ chance c.C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_noisy_training.{v} c f hR ce K T hK noise ((tensorAdamW_smooth hε a tensor T A).clip hc₀) ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  exact ⟨h0, fun {Ω} mΩ ν hν P hPr μ hμ hP w₀ q hq lvl hl init B hi hB => @h Ω mΩ ν hν (withNoise P μ) inferInstance (hP.with_noise μ) w₀ (⟨q, hq⟩, ⟨lvl, hl⟩) init B hi hB⟩

/-- **Error bars for fine-tuning all parameters of BERT-Mini, damping of the size of the gradients.** The setting is that of `bert_mini_fine_tuning_recipe` (dropout, clipping, random initial parameters, random batches), with
`tensorAdamW ε a tensor` in place of AdamW. -/
theorem bert_mini_tensor_adamw_recipe (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {β : Type*} (tensor : (bertMiniPlan N C).Ix → β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {r : DropRates} (hr : r.Valid) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
        (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
          ∀ (q : AdamWHP (bertMiniPlan N C).Ix) (hq : q.Bdd T A) (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Ω → Fin K → EuclideanSpace ℝ (bertMiniPlan N C).Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
            SeedInit C₀ init → SeedBatches K b T ρ B →
              let drop := dropoutNoise (bertMini N C) (bertMiniPlan N C) r
              let M := tfNoisyModel (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T drop
              let O := (tensorAdamW ε a tensor q).clip lvl
              let U := fun w => M.setup (bertMiniBase N C) O (init w) (B w)
              let cv := fun w => M.cv (bertMiniBase N C) ((tensorAdamW_smooth hε a tensor T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)
              let P' := withNoise P (dropoutLaw (bertMini N C) (bertMiniPlan N C) r K T)
              (∀ w x k D t, BertMiniWeights (bertMiniW ((U w).theta x k D t)) ((U w).theta x k D t)) ∧
              (∀ w, TfNoisySteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (T := T) drop (bertMiniBase N C) O (init w) (B w)) ∧
              SeedBars ν cv P' (fun w => (U w).table T) {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b P' ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_tensor_adamw_recipe.{v} (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK (dropoutNoise (bertMini N C) (bertMiniPlan N C) r) tensor a hε hc₀ A ρ C₀ hγ hκ hz hτ hτ2 hη
  have iμ := isProbabilityMeasure_dropoutLaw (bertMini N C) (bertMiniPlan N C) hr K T
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ q hq lvl hl init B hi hB => ?_⟩
  have h' := @h Ω mΩ ν hν P hPr (dropoutLaw (bertMini N C) (bertMiniPlan N C) r K T) iμ hP (bertMiniBase N C) q hq lvl hl init B hi hB
  exact ⟨fun w x k D t => bertMiniWeights _, h'.1, h'.2⟩

/-- **Error bars for Qwen3-0.6B with LoRA, damping of the size of the gradients.** The setting is that of `qwen3_lora_fine_tuning_recipe` (LoRA dropout, clipping, random initial factors, random batches), with `tensorAdamW ε a tensor` in
place of AdamW. -/
theorem qwen3_lora_tensor_adamw_recipe (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {β : Type*} (tensor : (qwenLora N C r s).Ix → β) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {rt : DropRates} (hr : rt.Valid) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R), IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (q : AdamWHP (qwenLora N C r s).Ix) (hq : q.Bdd T A) (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Ω → Fin K → EuclideanSpace ℝ (qwenLora N C r s).Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
            SeedInit C₀ init → SeedBatches K b T ρ B →
              let drop := dropoutNoise (qwen3 N C) (qwenLora N C r s) rt
              let M := tfNoisyModel (qwen3 N C) (qwenLora N C r s) hR ce K T drop
              let O := (tensorAdamW ε a tensor q).clip lvl
              let U := fun w => M.setup w₀ O (init w) (B w)
              let cv := fun w => M.cv w₀ ((tensorAdamW_smooth hε a tensor T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)
              let P' := withNoise P (dropoutLaw (qwen3 N C) (qwenLora N C r s) rt K T)
              (∀ w x k D t, Qwen3Weights lab (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ((U w).theta x k D t)) ∧
              (∀ w, TfNoisySteps (qwen3 N C) (qwenLora N C r s) hR ce (T := T) drop w₀ O (init w) (B w)) ∧
              SeedBars ν cv P' (fun w => (U w).table T) {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b P' ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_tensor_adamw_recipe.{v} (qwen3 N C) (qwenLora N C r s) hR ce K T hK (dropoutNoise (qwen3 N C) (qwenLora N C r s) rt) tensor a hε hc₀ A ρ C₀ hγ hκ hz hτ hτ2 hη
  have iμ := isProbabilityMeasure_dropoutLaw (qwen3 N C) (qwenLora N C r s) hr K T
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ w₀ hw q hq lvl hl init B hi hB => ?_⟩
  have h' := @h Ω mΩ ν hν P hPr (dropoutLaw (qwen3 N C) (qwenLora N C r s) rt K T) iμ hP w₀ q hq lvl hl init B hi hB
  exact ⟨fun w x k D t => qwen3Weights hw _, h'.1, h'.2⟩

end CVNet
