import CVNet.OptimizerBars
/-! # Momentum SGD, and clipping of the global gradient norm

* `momentumSGD`: SGD with momentum and weight decay is a smooth optimizer;
* `Optimizer.clip`: any smooth optimizer preceded by (smoothed) clipping of the global gradient norm, `g ↦ c g / √(c² + ‖g‖²)`, is a smooth optimizer, uniformly over all levels `c ≥ c₀ > 0`.
  `clipVec_factor`: the smoothed factor lies between `1/√2` times the usual factor `min(1, c/‖g‖)` and the usual factor; `norm_clipVec_le`: the clipped gradient has norm at most `c`. -/

open Finset Function
open scoped ContDiff

namespace CVNet

theorem UTemp.id' {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] : UTemp fun (_ : H) (x : E) => x :=
  UTemp.of_temperate (f := fun x : E => x) (ContinuousLinearMap.id ℝ E).hasTemperateGrowth

/-! ## Momentum SGD -/

section momentum
variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Schedules of learning rate, weight decay and momentum. -/
structure MomentumHP where
  lr : ℕ → ℝ
  wd : ℕ → ℝ
  mom : ℕ → ℝ

/-- **SGD with momentum and weight decay**, state `(θ, u)`: `u ← mom_t u + g + wd_t θ`, `θ ← θ - lr_t u`. -/
def momentumSGD (q : MomentumHP) : Optimizer Θ (Θ × Θ) where
  start θ₀ := (θ₀, 0)
  step t s g :=
    let u := q.mom t • s.2 + g + q.wd t • s.1
    (s.1 - q.lr t • u, u)
  param := ContinuousLinearMap.fst ℝ Θ Θ

/-- **SGD with momentum is a smooth optimizer**, uniformly over learning rates, momentum coefficients and weight decays bounded by `A`. -/
theorem momentumSGD_smooth (T : ℕ) (A : ℝ) :
    SmoothFamily T fun h : {q : MomentumHP // ∀ t < T, |q.lr t| ≤ A ∧ |q.wd t| ≤ A ∧ |q.mom t| ≤ A} => (momentumSGD h.1 : Optimizer Θ (Θ × Θ)) := by
  refine SmoothFamily.of_step ⟨1, fun _ => ContinuousLinearMap.norm_fst_le _ _ _⟩ (UTemp.id'.prodMk (UTemp.const_bdd (C := 0) fun _ => by simp)) fun t ht => ?_
  have hu : UTemp fun (h : {q : MomentumHP // ∀ t < T, |q.lr t| ≤ A ∧ |q.wd t| ≤ A ∧ |q.mom t| ≤ A}) (p : (Θ × Θ) × Θ) => h.1.mom t • p.1.2 + p.2 + h.1.wd t • p.1.1 :=
    (((UTemp.const_bdd (C := A) fun h => (h.2 t ht).2.2).smul UTemp.id'.fst.snd).add UTemp.id'.snd).add ((UTemp.const_bdd (C := A) fun h => (h.2 t ht).2.1).smul UTemp.id'.fst.fst)
  exact (UTemp.id'.fst.fst.sub ((UTemp.const_bdd (C := A) fun h => (h.2 t ht).1).smul hu)).prodMk hu

end momentum

/-! ## Clipping of the global gradient norm -/

section clip
variable {ι : Type*} [Fintype ι]

/-- Smoothed clipping at the level `c`: `g ↦ c g / √(c² + ‖g‖²)`. -/
noncomputable def clipVec (c : ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := (c / √(c ^ 2 + ‖g‖ ^ 2)) • g

/-- The smoothed clipping factor and the usual factor `min(1, c/‖g‖)` differ at most by the factor `√2`. -/
theorem clipVec_factor {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) : min 1 (c / x) / √2 ≤ c / √(c ^ 2 + x ^ 2) ∧ c / √(c ^ 2 + x ^ 2) ≤ min 1 (c / x) := by
  have h1 : 0 < √(c ^ 2 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  constructor
  · rw [div_le_div_iff₀ h2 h1]
    rcases le_total c x with h | h
    · rw [min_eq_right ((div_le_one hx).2 h)]
      have h3 : √(c ^ 2 + x ^ 2) ≤ √2 * x := by
        rw [← Real.sqrt_sq hx.le, ← Real.sqrt_mul zero_le_two, Real.sqrt_sq hx.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      calc c / x * √(c ^ 2 + x ^ 2) ≤ c / x * (√2 * x) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = c * √2 := by field_simp
    · rw [min_eq_left ((one_le_div hx).2 h), one_mul]
      have h3 : √(c ^ 2 + x ^ 2) ≤ √2 * c := by
        rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul zero_le_two, Real.sqrt_sq hc.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
  · refine le_min ((div_le_one h1).2 (Real.le_sqrt_of_sq_le (by nlinarith))) (div_le_div_of_nonneg_left hc.le hx (Real.le_sqrt_of_sq_le (by nlinarith)))

/-- The clipped gradient has norm at most `c`, and clipping never increases the norm. -/
theorem norm_clipVec_le {c : ℝ} (hc : 0 < c) (g : EuclideanSpace ℝ ι) : ‖clipVec c g‖ ≤ min c ‖g‖ := by
  have h1 : 0 < √(c ^ 2 + ‖g‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  unfold clipVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hc h1)]
  refine le_min ?_ ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) hc.le
  · exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h1).2 (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖g‖])))

theorem clipVec_eq {c : ℝ} (hc : 0 < c) (g : EuclideanSpace ℝ ι) : clipVec c g = (√(1 + ∑ i, (c⁻¹ * g i) ^ 2))⁻¹ • g := by
  unfold clipVec
  congr 1
  have h1 : c ^ 2 + ‖g‖ ^ 2 = c ^ 2 * (1 + ∑ i, (c⁻¹ * g i) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_add, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    field_simp
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, div_mul_eq_div_div, div_self hc.ne', one_div]

/-- Clipping is smooth with derivatives of polynomial growth, uniformly over all levels `c ≥ c₀`. -/
theorem clipVec_temp {c₀ : ℝ} (hc₀ : 0 < c₀) : UTemp fun (c : {c : ℝ // c₀ ≤ c}) (g : EuclideanSpace ℝ ι) => clipVec c.1 g := by
  have e : (fun (c : {c : ℝ // c₀ ≤ c}) (g : EuclideanSpace ℝ ι) => clipVec c.1 g) = fun c g => (√(1 + ∑ i, (c.1⁻¹ * g i) ^ 2))⁻¹ • g :=
    funext fun c => funext fun g => clipVec_eq (hc₀.trans_le c.2) g
  rw [e]
  refine (UTemp.inv_sqrt one_pos fun i => (UTemp.const_bdd (C := c₀⁻¹) fun c => ?_).mul (UTemp.id'.coord i)).smul UTemp.id'
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hc₀.trans_le c.2))]
  exact inv_anti₀ hc₀ c.2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The optimizer `O` with clipping of the global gradient norm at the level `c`**: every gradient is clipped before it is fed to `O`. -/
noncomputable def Optimizer.clip (c : ℝ) (O : Optimizer (EuclideanSpace ℝ ι) V) : Optimizer (EuclideanSpace ℝ ι) V where
  start := O.start
  step t s g := O.step t s (clipVec c g)
  param := O.param

/-- The register with all gradients clipped. -/
noncomputable def clipReg (c : ℝ) {T : ℕ} (r : Reg T (EuclideanSpace ℝ ι)) : Reg T (EuclideanSpace ℝ ι) :=
  Reg.put 0 (Reg.slot 0 r) + ∑ τ ∈ range T, Reg.put (τ + 1) (clipVec c (Reg.slot (τ + 1) r))

theorem slot_zero_clipReg (c : ℝ) {T : ℕ} (r : Reg T (EuclideanSpace ℝ ι)) : Reg.slot 0 (clipReg c r) = Reg.slot 0 r := by
  unfold clipReg
  rw [map_add, map_sum, Reg.slot_put 0 (Nat.succ_pos T), ite_eq_left rfl, sum_eq_zero, add_zero]
  intro τ hτ
  rw [Reg.slot_put 0 (by have := mem_range.1 hτ; omega), ite_eq_right (by omega)]

theorem slot_succ_clipReg (c : ℝ) {T : ℕ} (r : Reg T (EuclideanSpace ℝ ι)) {t : ℕ} (ht : t < T) : Reg.slot (t + 1) (clipReg c r) = clipVec c (Reg.slot (t + 1) r) := by
  unfold clipReg
  rw [map_add, map_sum, Reg.slot_put (t + 1) (Nat.succ_pos T), ite_eq_right (by omega), zero_add, sum_eq_single t]
  · rw [Reg.slot_put (t + 1) (by omega), ite_eq_left rfl]
  · intro τ hτ hne
    rw [Reg.slot_put (t + 1) (by have := mem_range.1 hτ; omega), ite_eq_right (by omega)]
  · intro h
    exact absurd (mem_range.2 ht) h

theorem Optimizer.clip_regState (c : ℝ) (O : Optimizer (EuclideanSpace ℝ ι) V) {T : ℕ} (r : Reg T (EuclideanSpace ℝ ι)) {t : ℕ} (ht : t ≤ T) :
    (O.clip c).regState r t = O.regState (clipReg c r) t := by
  induction t with
  | zero => rw [Optimizer.regState_zero, Optimizer.regState_zero, slot_zero_clipReg]; rfl
  | succ t ih =>
    rw [Optimizer.regState_succ, Optimizer.regState_succ, ih (Nat.le_of_succ_le ht), slot_succ_clipReg c r ht]
    rfl

/-- **Clipping keeps the class of smooth optimizers**, uniformly over all clipping levels `c ≥ c₀ > 0`. -/
theorem SmoothFamily.clip {H : Type*} {T : ℕ} {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    SmoothFamily T fun h : H × {c : ℝ // c₀ ≤ c} => (O h.1).clip h.2.1 where
  param_bdd := by
    obtain ⟨C, hC⟩ := hO.param_bdd
    exact ⟨C, fun h => hC h.1⟩
  state_temp t ht := by
    have h1 : UTemp fun (h : H × {c : ℝ // c₀ ≤ c}) (r : Reg T (EuclideanSpace ℝ ι)) => clipReg h.2.1 r :=
      (UTemp.of_temperate ((Reg.put (T := T) (Θ := EuclideanSpace ℝ ι) 0).comp (Reg.slot 0)).hasTemperateGrowth).add
        (UTemp.sum _ fun τ _ => (((clipVec_temp hc₀).reindex Prod.snd).comp (f := fun (_ : H × {c : ℝ // c₀ ≤ c}) (r : Reg T (EuclideanSpace ℝ ι)) => Reg.slot (τ + 1) r)
          (UTemp.of_temperate (Reg.slot (T := T) (Θ := EuclideanSpace ℝ ι) (τ + 1)).hasTemperateGrowth)).clm (Reg.put (T := T) (Θ := EuclideanSpace ℝ ι) (τ + 1)))
    have h2 := ((hO.state_temp t ht).reindex (Prod.fst : H × {c : ℝ // c₀ ≤ c} → H)).comp h1
    have e : (fun (h : H × {c : ℝ // c₀ ≤ c}) (r : Reg T (EuclideanSpace ℝ ι)) => ((O h.1).clip h.2.1).regState r t) = fun h r => (O h.1).regState (clipReg h.2.1 r) t :=
      funext fun h => funext fun r => (O h.1).clip_regState h.2.1 r ht
    rw [e]
    exact h2
  step_diff h t ht r := by
    have h1 := hO.step_diff h.1 t ht (clipReg h.2.1 r)
    rw [slot_succ_clipReg h.2.1 r ht, ← (O h.1).clip_regState h.2.1 r ht.le] at h1
    have h2 : DifferentiableAt ℝ (fun p : V × EuclideanSpace ℝ ι => (p.1, clipVec h.2.1 p.2)) (((O h.1).clip h.2.1).regState r t, Reg.slot (t + 1) r) :=
      differentiableAt_fst.prodMk ((((clipVec_temp (ι := ι) hc₀).1 h.2).differentiable (by simp) _).comp _ differentiableAt_snd)
    show DifferentiableAt ℝ ((fun p : V × EuclideanSpace ℝ ι => (O h.1).step t p.1 p.2) ∘ fun p : V × EuclideanSpace ℝ ι => (p.1, clipVec h.2.1 p.2)) _
    exact DifferentiableAt.comp _ h1 h2

end clip

end CVNet
