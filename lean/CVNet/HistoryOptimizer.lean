import CVNet.OptimizerBars
/-! # Update rules that see the whole past

`Optimizer.ofHistory Φ`: the training rule `θ_{t+1} = Φ_t(θ_0, …, θ_t; ĝ_0, …, ĝ_t)`, with `ĝ_t` the batch gradient at `θ_t`. The two histories are passed to `Φ_t` as vectors of length `T + 1` whose later entries
are `0`.

* `history_run`: the trained parameters follow this rule;
* `history_tangent`: the tangents from which the table of readings is computed follow the derivative of this rule, `θ̇_{t+1} = DΦ_t(θ_{≤ t}, ĝ_{≤ t})[θ̇_{≤ t}, ġ_{≤ t}]`;
* `SmoothFamily.ofHistory`: if every `Φ_t` is smooth with derivatives of polynomial growth, uniformly over the hyperparameters, the rule is a smooth optimizer;
* `history_bars`: the error bars. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

/-- A family with values in a finite product is uniformly temperate when each component is. -/
theorem UTemp.pi {H D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ] {f : κ → H → D → F} (hf : ∀ i, UTemp (f i)) :
    UTemp fun a x i => f i a x := by
  classical
  have h : (fun a x i => f i a x) = fun a x => ∑ i, ContinuousLinearMap.single ℝ (fun _ : κ => F) i (f i a x) := by
    funext a x j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  rw [h]
  exact UTemp.sum _ fun i _ => (hf i).clm (ContinuousLinearMap.single ℝ (fun _ : κ => F) i)

section def_
variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- A history: a vector of `T + 1` entries. -/
abbrev Hist (T : ℕ) (Θ : Type*) := Fin (T + 1) → Θ

/-- The history of the sequence `u` up to time `t`: `(u 0, …, u t, 0, …, 0)`. -/
def histUpTo (T : ℕ) (u : ℕ → Θ) (t : ℕ) : Hist T Θ := fun s => if (s : ℕ) ≤ t then u s else 0

/-- The history `w` with the entry of time `t` replaced by `y`. -/
def Hist.set {T : ℕ} (w : Hist T Θ) (t : ℕ) (y : Θ) : Hist T Θ := fun s => if (s : ℕ) = t then y else w s

/-- **The update rule `θ_{t+1} = Φ_t(θ_0, …, θ_t; ĝ_0, …, ĝ_t)`** as an optimizer: the state holds the two histories and the current parameters. -/
noncomputable def Optimizer.ofHistory {T : ℕ} (Φ : ℕ → Hist T Θ → Hist T Θ → Θ) : Optimizer Θ ((Hist T Θ × Hist T Θ) × Θ) where
  start θ₀ := ((Hist.set 0 0 θ₀, 0), θ₀)
  step t s g := ((Hist.set s.1.1 (t + 1) (Φ t s.1.1 (Hist.set s.1.2 t g)), Hist.set s.1.2 t g), Φ t s.1.1 (Hist.set s.1.2 t g))
  param := ContinuousLinearMap.snd ℝ (Hist T Θ × Hist T Θ) Θ

theorem Hist.set_temp {H D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {T : ℕ} {w : H → D → Hist T Θ} {y : H → D → Θ} (hw : UTemp w) (hy : UTemp y) (t : ℕ) :
    UTemp fun a x => Hist.set (w a x) t (y a x) := by
  refine UTemp.pi fun s => ?_
  by_cases hs : (s : ℕ) = t
  · simp only [Hist.set, hs, ite_true]
    exact hy
  · simp only [Hist.set, hs, ite_false]
    exact hw.clm (ContinuousLinearMap.proj s : Hist T Θ →L[ℝ] Θ)

/-- **Smooth update rules give smooth optimizers.** -/
theorem SmoothFamily.ofHistory {H : Type*} {T : ℕ} {Φ : H → ℕ → Hist T Θ → Hist T Θ → Θ} (hΦ : ∀ t < T, UTemp fun h (p : Hist T Θ × Hist T Θ) => Φ h t p.1 p.2) :
    SmoothFamily T fun h => Optimizer.ofHistory (Φ h) := by
  have h1 : UTemp fun (_ : H) (x : Θ) => x := UTemp.of_temperate (f := fun x : Θ => x) (ContinuousLinearMap.id ℝ Θ).hasTemperateGrowth
  have h2 : UTemp fun (_ : H) (x : ((Hist T Θ × Hist T Θ) × Θ) × Θ) => x :=
    UTemp.of_temperate (f := fun x : ((Hist T Θ × Hist T Θ) × Θ) × Θ => x) (ContinuousLinearMap.id ℝ _).hasTemperateGrowth
  refine SmoothFamily.of_step ⟨1, fun _ => ContinuousLinearMap.norm_snd_le _ _ _⟩ ?_ fun t ht => ?_
  · exact ((Hist.set_temp (UTemp.const_bdd (C := 0) fun _ => by simp) h1 0).prodMk (UTemp.const_bdd (C := 0) fun _ => by simp)).prodMk h1
  · have hG := Hist.set_temp h2.fst.fst.snd h2.snd t
    have hθ := (hΦ t ht).comp (h2.fst.fst.fst.prodMk hG)
    exact ((Hist.set_temp h2.fst.fst.fst hθ (t + 1)).prodMk hG).prodMk hθ

omit [NormedSpace ℝ Θ] in
/-- What the state holds: the parameters up to time `t` and the gradients before time `t`. -/
theorem hist_invariant {T : ℕ} {σ : ℕ → (Hist T Θ × Hist T Θ) × Θ} {g : ℕ → Θ} {N : ℕ} (h0 : (σ 0).1 = (Hist.set 0 0 (σ 0).2, 0))
    (h : ∀ t < N, (σ (t + 1)).1 = (Hist.set (σ t).1.1 (t + 1) (σ (t + 1)).2, Hist.set (σ t).1.2 t (g t))) :
    ∀ t ≤ N, (σ t).1 = (histUpTo T (fun s => (σ s).2) t, fun s : Fin (T + 1) => if (s : ℕ) < t then g s else 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [h0]
    refine Prod.ext ?_ ?_
    · funext s
      show (if (s : ℕ) = 0 then (σ 0).2 else (0 : Θ)) = if (s : ℕ) ≤ 0 then (σ s).2 else 0
      by_cases hs : (s : ℕ) = 0
      · rw [ite_eq_left hs, ite_eq_left hs.le, hs]
      · rw [ite_eq_right hs, ite_eq_right (by omega)]
    · funext s
      rfl
  | succ t ih =>
    intro ht
    have ih' := ih (Nat.le_of_succ_le ht)
    rw [h t ht, ih']
    refine Prod.ext ?_ ?_
    · funext s
      show (if (s : ℕ) = t + 1 then (σ (t + 1)).2 else if (s : ℕ) ≤ t then (σ s).2 else 0) = if (s : ℕ) ≤ t + 1 then (σ s).2 else 0
      by_cases hs : (s : ℕ) = t + 1
      · rw [ite_eq_left hs, ite_eq_left hs.le, hs]
      · rw [ite_eq_right hs]
        by_cases h2 : (s : ℕ) ≤ t
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · funext s
      show (if (s : ℕ) = t then g t else if (s : ℕ) < t then g s else 0) = if (s : ℕ) < t + 1 then g s else 0
      by_cases hs : (s : ℕ) = t
      · rw [ite_eq_left hs, ite_eq_left (by omega), hs]
      · rw [ite_eq_right hs]
        by_cases h2 : (s : ℕ) < t
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]

omit [NormedSpace ℝ Θ] in
/-- Entering the gradient of time `t`. -/
theorem hist_set_lt {T : ℕ} {g : ℕ → Θ} {t : ℕ} : Hist.set (fun s : Fin (T + 1) => if (s : ℕ) < t then g s else 0) t (g t) = histUpTo T g t := by
  funext s
  show (if (s : ℕ) = t then g t else if (s : ℕ) < t then g s else 0) = if (s : ℕ) ≤ t then g s else 0
  by_cases hs : (s : ℕ) = t
  · rw [ite_eq_left hs, ite_eq_left hs.le, hs]
  · rw [ite_eq_right hs]
    by_cases h2 : (s : ℕ) < t
    · rw [ite_eq_left h2, ite_eq_left h2.le]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- Replacing an entry is a continuous linear operation. -/
noncomputable def Hist.setL (T t : ℕ) (Θ : Type*) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] : Hist T Θ × Θ →L[ℝ] Hist T Θ :=
  ContinuousLinearMap.pi fun s : Fin (T + 1) => if (s : ℕ) = t then ContinuousLinearMap.snd ℝ (Hist T Θ) Θ else (ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℝ (Hist T Θ) Θ)

theorem Hist.setL_apply {T t : ℕ} (w : Hist T Θ) (y : Θ) : Hist.setL T t Θ (w, y) = Hist.set w t y := by
  funext s
  show (if (s : ℕ) = t then ContinuousLinearMap.snd ℝ (Hist T Θ) Θ else (ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℝ (Hist T Θ) Θ)) (w, y) = if (s : ℕ) = t then y else w s
  split_ifs <;> rfl

/-- The derivative of one update of the history form is the update of the derivatives with `DΦ_t` in place of `Φ_t`. -/
theorem ofHistory_step_fderiv {T : ℕ} {Φ : ℕ → Hist T Θ → Hist T Θ → Θ} {t : ℕ} (hΦ : Differentiable ℝ fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s ds : (Hist T Θ × Hist T Θ) × Θ) (g dg : Θ) :
    fderiv ℝ (fun p : ((Hist T Θ × Hist T Θ) × Θ) × Θ => (Optimizer.ofHistory Φ).step t p.1 p.2) (s, g) (ds, dg) =
      ((Hist.set ds.1.1 (t + 1) (fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s.1.1, Hist.set s.1.2 t g) (ds.1.1, Hist.set ds.1.2 t dg)), Hist.set ds.1.2 t dg),
        fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s.1.1, Hist.set s.1.2 t g) (ds.1.1, Hist.set ds.1.2 t dg)) := by
  -- the linear parts
  let π₁ : ((Hist T Θ × Hist T Θ) × Θ) × Θ →L[ℝ] Hist T Θ :=
    (ContinuousLinearMap.fst ℝ (Hist T Θ) (Hist T Θ)).comp ((ContinuousLinearMap.fst ℝ (Hist T Θ × Hist T Θ) Θ).comp (ContinuousLinearMap.fst ℝ ((Hist T Θ × Hist T Θ) × Θ) Θ))
  let π₂ : ((Hist T Θ × Hist T Θ) × Θ) × Θ →L[ℝ] Hist T Θ :=
    (Hist.setL T t Θ).comp (((ContinuousLinearMap.snd ℝ (Hist T Θ) (Hist T Θ)).comp ((ContinuousLinearMap.fst ℝ (Hist T Θ × Hist T Θ) Θ).comp (ContinuousLinearMap.fst ℝ ((Hist T Θ × Hist T Θ) × Θ) Θ))).prod
      (ContinuousLinearMap.snd ℝ ((Hist T Θ × Hist T Θ) × Θ) Θ))
  have p1 : ∀ p, π₁ p = p.1.1.1 := fun _ => rfl
  have p2 : ∀ p, π₂ p = Hist.set p.1.1.2 t p.2 := fun p => Hist.setL_apply _ _
  have h1 : HasFDerivAt (fun p : ((Hist T Θ × Hist T Θ) × Θ) × Θ => Φ t p.1.1.1 (Hist.set p.1.1.2 t p.2))
      ((fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s.1.1, Hist.set s.1.2 t g)).comp (π₁.prod π₂)) (s, g) := by
    have h2 : HasFDerivAt (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s.1.1, Hist.set s.1.2 t g)) ((π₁.prod π₂) (s, g)) := by
      have e : (π₁.prod π₂) (s, g) = (s.1.1, Hist.set s.1.2 t g) := Prod.ext (p1 _) (p2 _)
      rw [e]
      exact (hΦ _).hasFDerivAt
    have h3 := h2.comp (s, g) (π₁.prod π₂).hasFDerivAt
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    show Φ t p.1.1.1 (Hist.set p.1.1.2 t p.2) = Φ t (π₁ p) (π₂ p)
    rw [p1, p2]
  have h4 : HasFDerivAt (fun p : ((Hist T Θ × Hist T Θ) × Θ) × Θ => Hist.set p.1.1.1 (t + 1) (Φ t p.1.1.1 (Hist.set p.1.1.2 t p.2)))
      ((Hist.setL T (t + 1) Θ).comp (π₁.prod ((fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s.1.1, Hist.set s.1.2 t g)).comp (π₁.prod π₂)))) (s, g) := by
    have h5 := (Hist.setL T (t + 1) Θ).hasFDerivAt.comp (s, g) (π₁.hasFDerivAt.prodMk h1)
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    exact (Hist.setL_apply _ _).symm
  have h6 : HasFDerivAt (fun p : ((Hist T Θ × Hist T Θ) × Θ) × Θ => Hist.set p.1.1.2 t p.2) π₂ (s, g) := by
    refine π₂.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    exact (p2 p).symm
  have h7 := ((h4.prodMk h6).prodMk h1).fderiv
  have h8 : fderiv ℝ (fun p : ((Hist T Θ × Hist T Θ) × Θ) × Θ => (Optimizer.ofHistory Φ).step t p.1 p.2) (s, g) = _ := h7
  rw [h8]
  have e : (π₁.prod π₂) (ds, dg) = (ds.1.1, Hist.set ds.1.2 t dg) := Prod.ext (p1 _) (p2 _)
  refine Prod.ext (Prod.ext ?_ (p2 _)) ?_
  · show Hist.setL T (t + 1) Θ (ds.1.1, fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s.1.1, Hist.set s.1.2 t g) ((π₁.prod π₂) (ds, dg))) = _
    rw [e, Hist.setL_apply]
  · show fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (s.1.1, Hist.set s.1.2 t g) ((π₁.prod π₂) (ds, dg)) = _
    rw [e]

end def_

section run
variable {Z Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {K b T : ℕ} (loss score : Z → Θ → ℝ) (Φ : ℕ → Hist T Θ → Hist T Θ → Θ) (init : Fin K → Θ)
  (B : Fin K → ℕ → Finset (Pt K b))

/-- `K`-fold training with the update rule `Φ`. -/
noncomputable def historySetup : TrainSetup Z Θ ((Hist T Θ × Hist T Θ) × Θ) K b where
  loss := loss
  score := score
  opt := Optimizer.ofHistory Φ
  init := init
  batch := B

variable (x : Pt K b → Z) (k : Fin K)

/-- **The trajectory**: `θ_0 = init k` and `θ_{t+1} = Φ_t(θ_0, …, θ_t; ĝ_0, …, ĝ_t)`, for every set `D` of deleted points. -/
theorem history_run (D : Finset (Pt K b)) : (historySetup loss score Φ init B).theta x k D 0 = init k ∧
    ∀ t, (historySetup loss score Φ init B).theta x k D (t + 1) = Φ t (histUpTo T ((historySetup loss score Φ init B).theta x k D) t)
      (histUpTo T (fun s => (historySetup loss score Φ init B).batchGrad x k D s ((historySetup loss score Φ init B).theta x k D s)) t) := by
  refine ⟨rfl, fun t => ?_⟩
  have h := hist_invariant (σ := (historySetup loss score Φ init B).state x k D)
    (g := fun s => (historySetup loss score Φ init B).batchGrad x k D s ((historySetup loss score Φ init B).theta x k D s)) (N := t) rfl (fun _ _ => rfl) t le_rfl
  have e1 : ((historySetup loss score Φ init B).state x k D t).1.1 = histUpTo T ((historySetup loss score Φ init B).theta x k D) t := congrArg Prod.fst h
  have e2 : Hist.set ((historySetup loss score Φ init B).state x k D t).1.2 t ((historySetup loss score Φ init B).batchGrad x k D t ((historySetup loss score Φ init B).theta x k D t))
      = histUpTo T (fun s => (historySetup loss score Φ init B).batchGrad x k D s ((historySetup loss score Φ init B).theta x k D s)) t := by
    rw [congrArg Prod.snd h]
    exact hist_set_lt (g := fun s => (historySetup loss score Φ init B).batchGrad x k D s ((historySetup loss score Φ init B).theta x k D s))
  show Φ t ((historySetup loss score Φ init B).state x k D t).1.1 (Hist.set ((historySetup loss score Φ init B).state x k D t).1.2 t
    ((historySetup loss score Φ init B).batchGrad x k D t ((historySetup loss score Φ init B).theta x k D t))) = _
  rw [e1, e2]

/-- **The tangents** from which the table of readings is computed: `θ̇_0 = 0` and `θ̇_{t+1} = DΦ_t(θ_{≤ t}, ĝ_{≤ t})[θ̇_{≤ t}, ġ_{≤ t}]`, with `ġ_s` the derivative of the batch gradient of step `s`
(`batchTan`: the gradient of the source point `j`, if it is in the batch, plus the Hessians of the training points of the batch applied to `θ̇_s`). -/
theorem history_tangent (hΦ : ∀ t < T, Differentiable ℝ fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2) (R : Finset (Pt K b)) (j : Pt K b) :
    ((historySetup loss score Φ init B).tangent x k R j 0).2 = 0 ∧
    ∀ t < T, ((historySetup loss score Φ init B).tangent x k R j (t + 1)).2 = fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2)
      (histUpTo T ((historySetup loss score Φ init B).theta x k ∅) t,
        histUpTo T (fun s => (historySetup loss score Φ init B).batchGrad x k ∅ s ((historySetup loss score Φ init B).theta x k ∅ s)) t)
      (histUpTo T (fun s => ((historySetup loss score Φ init B).tangent x k R j s).2) t,
        histUpTo T (fun s => (historySetup loss score Φ init B).batchTan x k R j s ((historySetup loss score Φ init B).tangent x k R j s).2) t) := by
  -- one step of the tangent recursion
  have step : ∀ t < T, (historySetup loss score Φ init B).tangent x k R j (t + 1)
      = ((Hist.set ((historySetup loss score Φ init B).tangent x k R j t).1.1 (t + 1) (fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2)
            (((historySetup loss score Φ init B).state x k ∅ t).1.1, Hist.set ((historySetup loss score Φ init B).state x k ∅ t).1.2 t
              ((historySetup loss score Φ init B).batchGrad x k ∅ t ((historySetup loss score Φ init B).theta x k ∅ t)))
            (((historySetup loss score Φ init B).tangent x k R j t).1.1, Hist.set ((historySetup loss score Φ init B).tangent x k R j t).1.2 t
              ((historySetup loss score Φ init B).batchTan x k R j t ((historySetup loss score Φ init B).tangent x k R j t).2))),
          Hist.set ((historySetup loss score Φ init B).tangent x k R j t).1.2 t ((historySetup loss score Φ init B).batchTan x k R j t ((historySetup loss score Φ init B).tangent x k R j t).2)),
        fderiv ℝ (fun p : Hist T Θ × Hist T Θ => Φ t p.1 p.2)
          (((historySetup loss score Φ init B).state x k ∅ t).1.1, Hist.set ((historySetup loss score Φ init B).state x k ∅ t).1.2 t
            ((historySetup loss score Φ init B).batchGrad x k ∅ t ((historySetup loss score Φ init B).theta x k ∅ t)))
          (((historySetup loss score Φ init B).tangent x k R j t).1.1, Hist.set ((historySetup loss score Φ init B).tangent x k R j t).1.2 t
            ((historySetup loss score Φ init B).batchTan x k R j t ((historySetup loss score Φ init B).tangent x k R j t).2))) := fun t ht => by
    rw [TrainSetup.tangent_succ]
    exact ofHistory_step_fderiv (Φ := Φ) (hΦ t ht) _ _ _ _
  refine ⟨rfl, fun t ht => ?_⟩
  have h1 := hist_invariant (σ := (historySetup loss score Φ init B).state x k ∅)
    (g := fun s => (historySetup loss score Φ init B).batchGrad x k ∅ s ((historySetup loss score Φ init B).theta x k ∅ s)) (N := t) rfl (fun _ _ => rfl) t le_rfl
  have h2 := hist_invariant (σ := (historySetup loss score Φ init B).tangent x k R j)
    (g := fun s => (historySetup loss score Φ init B).batchTan x k R j s ((historySetup loss score Φ init B).tangent x k R j s).2) (N := t)
    (by
      refine Prod.ext ?_ rfl
      funext s
      show (0 : Θ) = if (s : ℕ) = 0 then (0 : Θ) else 0
      rw [ite_self])
    (fun s hs => by rw [step s (hs.trans ht)]) t le_rfl
  have e1 : ((historySetup loss score Φ init B).state x k ∅ t).1.1 = histUpTo T ((historySetup loss score Φ init B).theta x k ∅) t := congrArg Prod.fst h1
  have e2 : Hist.set ((historySetup loss score Φ init B).state x k ∅ t).1.2 t ((historySetup loss score Φ init B).batchGrad x k ∅ t ((historySetup loss score Φ init B).theta x k ∅ t))
      = histUpTo T (fun s => (historySetup loss score Φ init B).batchGrad x k ∅ s ((historySetup loss score Φ init B).theta x k ∅ s)) t := by
    rw [congrArg Prod.snd h1]
    exact hist_set_lt (g := fun s => (historySetup loss score Φ init B).batchGrad x k ∅ s ((historySetup loss score Φ init B).theta x k ∅ s))
  have e3 : ((historySetup loss score Φ init B).tangent x k R j t).1.1 = histUpTo T (fun s => ((historySetup loss score Φ init B).tangent x k R j s).2) t := congrArg Prod.fst h2
  have e4 : Hist.set ((historySetup loss score Φ init B).tangent x k R j t).1.2 t ((historySetup loss score Φ init B).batchTan x k R j t ((historySetup loss score Φ init B).tangent x k R j t).2)
      = histUpTo T (fun s => (historySetup loss score Φ init B).batchTan x k R j s ((historySetup loss score Φ init B).tangent x k R j s).2) t := by
    rw [congrArg Prod.snd h2]
    exact hist_set_lt (g := fun s => (historySetup loss score Φ init B).batchTan x k R j s ((historySetup loss score Φ init B).tangent x k R j s).2)
  rw [congrArg Prod.snd (step t ht)]
  dsimp only
  rw [e1, e2, e3, e4]

end run

section main
variable {Z Θ Λ : Type} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] {H : Type*}

/-- **Error bars for models trained with any smooth update rule `θ_{t+1} = Φ_t(θ_0, …, θ_t; ĝ_0, …, ĝ_t)`**, uniformly over a family `Φ h` of rules. -/
theorem history_bars (M : ParamModel Z Θ Λ) {T : ℕ} {Φ : H → ℕ → Hist T Θ → Hist T Θ → Θ} (hΦ : ∀ t < T, UTemp fun h (p : Hist T Θ × Hist T Θ) => Φ h t p.1 p.2) {K : ℕ} (hK : 2 ≤ K) (ρ C₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → Θ) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        ∃ hU : (historySetup (M.loss l) (M.score l) (Φ h) init B).Regular T, σ ^ 2 ≤ ((historySetup (M.loss l) (M.score l) (Φ h) init B).cv T hU).s2 P →
          BarsOK ((historySetup (M.loss l) (M.score l) (Φ h) init B).cv T hU) P ((historySetup (M.loss l) (M.score l) (Φ h) init B).table T) τ z α η := by
  obtain ⟨n₀, hn⟩ := smooth_optimizer_bars M (SmoothFamily.ofHistory hΦ) hK ρ C₀ hσ hz hτ hη
  exact ⟨n₀, fun b hb P _ l h init B hi hB => ⟨M.regular l (SmoothFamily.ofHistory hΦ) h init B, hn b hb P l h init B hi hB⟩⟩

end main

end CVNet
