import CVNet.AdamW
import CVNet.OptimizerBars
/-! # Error bars for models trained with AdamW

* `IsAdamWRun`: the AdamW recursion for `θ, m, v`, line by line; `IsAdamWRun.unique`: it determines the run; `ParamModel.adamW_run`: the parameters used in the theorems of this file follow
  this recursion, with the gradient of the average training loss of the batch;
* `IsAdamWTangent`: the derivative of the three update lines; `ParamModel.adamW_tangent`: the tangents from which the table of readings is computed follow this recursion;
* `adamw_bars`, `adamw_error`: the interval theorem and the error bounds, uniformly over the hyperparameters. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

section recursion
variable {ι : Type*} [Fintype ι]

/-- **AdamW, line by line.** `θ t`, `m t`, `v t` are the parameters and the two moment buffers after `t` steps, `grad t` is the gradient of the loss of batch `t` as a function of the parameters.
Bias correction is included; the damping `ε²` is added under the square root; the weight decay is decoupled. -/
structure IsAdamWRun (ε : ℝ) (q : AdamWHP ι) (θ₀ : EuclideanSpace ℝ ι) (grad : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : ℕ)
    (θ m v : ℕ → EuclideanSpace ℝ ι) : Prop where
  theta_zero : θ 0 = θ₀
  m_zero : m 0 = 0
  v_zero : v 0 = 0
  m_succ : ∀ t < T, ∀ i, m (t + 1) i = q.β₁ * m t i + (1 - q.β₁) * grad t (θ t) i
  v_succ : ∀ t < T, ∀ i, v (t + 1) i = q.β₂ * v t i + (1 - q.β₂) * grad t (θ t) i ^ 2
  theta_succ : ∀ t < T, ∀ i, θ (t + 1) i = θ t i - q.lr t *
    (m (t + 1) i / (1 - q.β₁ ^ (t + 1)) / √(v (t + 1) i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2) + q.wd t * q.mask i * θ t i)

omit [Fintype ι] in
/-- The recursion determines the run. -/
theorem IsAdamWRun.unique {ε : ℝ} {q : AdamWHP ι} {θ₀ : EuclideanSpace ℝ ι} {grad : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℕ} {θ m v θ' m' v' : ℕ → EuclideanSpace ℝ ι}
    (h : IsAdamWRun ε q θ₀ grad T θ m v) (h' : IsAdamWRun ε q θ₀ grad T θ' m' v') : ∀ t ≤ T, θ t = θ' t ∧ m t = m' t ∧ v t = v' t := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨h.theta_zero.trans h'.theta_zero.symm, h.m_zero.trans h'.m_zero.symm, h.v_zero.trans h'.v_zero.symm⟩
  | succ t ih =>
    intro ht
    obtain ⟨e1, e2, e3⟩ := ih (Nat.le_of_succ_le ht)
    have e4 : m (t + 1) = m' (t + 1) := by
      ext i
      rw [h.m_succ t ht i, h'.m_succ t ht i, e1, e2]
    have e5 : v (t + 1) = v' (t + 1) := by
      ext i
      rw [h.v_succ t ht i, h'.v_succ t ht i, e1, e3]
    refine ⟨?_, e4, e5⟩
    ext i
    rw [h.theta_succ t ht i, h'.theta_succ t ht i, e1, e4, e5]

/-- **The derivative of an AdamW run, line by line**: product rule and chain rule applied to the three update lines. `g t` is the gradient fed to the optimizer at step `t`, `dg t ϑ` its derivative
when the parameters move in the direction `ϑ`; `θ, m, v` is the saved run and `dθ, dm, dv` its derivative. -/
structure IsAdamWTangent (ε : ℝ) (q : AdamWHP ι) (g : ℕ → EuclideanSpace ℝ ι) (dg : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : ℕ)
    (m v dθ dm dv : ℕ → EuclideanSpace ℝ ι) : Prop where
  theta_zero : dθ 0 = 0
  m_zero : dm 0 = 0
  v_zero : dv 0 = 0
  m_succ : ∀ t < T, ∀ i, dm (t + 1) i = q.β₁ * dm t i + (1 - q.β₁) * dg t (dθ t) i
  v_succ : ∀ t < T, ∀ i, dv (t + 1) i = q.β₂ * dv t i + (1 - q.β₂) * (2 * g t i * dg t (dθ t) i)
  theta_succ : ∀ t < T, ∀ i, dθ (t + 1) i = dθ t i - q.lr t *
    (dm (t + 1) i / (1 - q.β₁ ^ (t + 1)) / √(v (t + 1) i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2)
      - m (t + 1) i / (1 - q.β₁ ^ (t + 1)) * (dv (t + 1) i / (1 - q.β₂ ^ (t + 1))) / (2 * √(v (t + 1) i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2) ^ 3)
      + q.wd t * q.mask i * dθ t i)

/-- The derivative of one AdamW update, coordinate by coordinate. -/
theorem adamW_step_fderiv {ε : ℝ} (hε : 0 < ε) {q : AdamWHP ι} (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (t : ℕ) (s ds : AdamState ι) (g dg : EuclideanSpace ℝ ι)
    (hv : ∀ i, 0 ≤ s.2.2 i) (i : ι) :
    let s' := (adamW ε q).step t s g
    let ds' := fderiv ℝ (fun p : AdamState ι × EuclideanSpace ℝ ι => (adamW ε q).step t p.1 p.2) (s, g) (ds, dg)
    ds'.2.1 i = q.β₁ * ds.2.1 i + (1 - q.β₁) * dg i ∧
    ds'.2.2 i = q.β₂ * ds.2.2 i + (1 - q.β₂) * (2 * g i * dg i) ∧
    ds'.1 i = ds.1 i - q.lr t *
      (ds'.2.1 i / (1 - q.β₁ ^ (t + 1)) / √(s'.2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2)
        - s'.2.1 i / (1 - q.β₁ ^ (t + 1)) * (ds'.2.2 i / (1 - q.β₂ ^ (t + 1))) / (2 * √(s'.2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2) ^ 3)
        + q.wd t * q.mask i * ds.1 i) := by
  intro s' ds'
  have hd := (adamW_step_differentiableAt hε h0 h1 t s g hv).hasFDerivAt.hasLineDerivAt (ds, dg)
  have hline : HasDerivAt (fun u : ℝ => (adamW ε q).step t (s + u • ds) (g + u • dg)) ds' 0 := hd
  -- coordinates of the derivative along the line
  have key : ∀ (L : AdamState ι →L[ℝ] ℝ) (c : ℝ), HasDerivAt (fun u : ℝ => L ((adamW ε q).step t (s + u • ds) (g + u • dg))) c 0 → L ds' = c := fun L c hc =>
    (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).unique hc
  have a1 : ∀ c d : ℝ, HasDerivAt (fun u : ℝ => c + u * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have am : HasDerivAt (fun u : ℝ => q.β₁ * (s.2.1 i + u * ds.2.1 i) + (1 - q.β₁) * (g i + u * dg i)) (q.β₁ * ds.2.1 i + (1 - q.β₁) * dg i) 0 :=
    ((a1 _ _).const_mul _).add ((a1 _ _).const_mul _)
  have av : HasDerivAt (fun u : ℝ => q.β₂ * (s.2.2 i + u * ds.2.2 i) + (1 - q.β₂) * (g i + u * dg i) ^ 2) (q.β₂ * ds.2.2 i + (1 - q.β₂) * (2 * g i * dg i)) 0 := by
    have h2 := ((a1 (s.2.2 i) (ds.2.2 i)).const_mul q.β₂).add (((a1 (g i) (dg i)).pow 2).const_mul (1 - q.β₂))
    refine h2.congr_deriv ?_
    simp
  have e1 : ds'.2.1 i = q.β₁ * ds.2.1 i + (1 - q.β₁) * dg i :=
    key ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))) _ am
  have e2 : ds'.2.2 i = q.β₂ * ds.2.2 i + (1 - q.β₂) * (2 * g i * dg i) :=
    key ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))) _ av
  refine ⟨e1, e2, ?_⟩
  have hD : 0 < s'.2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2 := by
    have h2 : 0 ≤ s'.2.2 i := add_nonneg (mul_nonneg h0 (hv i)) (mul_nonneg (by linarith) (sq_nonneg _))
    have h3 := div_nonneg h2 (sub_nonneg.2 (pow_lt_one₀ h0 h1 (Nat.succ_ne_zero t)).le)
    positivity
  have hS := Real.sqrt_pos.2 hD
  have m0 : q.β₁ * (s.2.1 i + 0 * ds.2.1 i) + (1 - q.β₁) * (g i + 0 * dg i) = s'.2.1 i := by
    rw [zero_mul, zero_mul, add_zero, add_zero]; rfl
  have v0 : q.β₂ * (s.2.2 i + 0 * ds.2.2 i) + (1 - q.β₂) * (g i + 0 * dg i) ^ 2 = s'.2.2 i := by
    rw [zero_mul, zero_mul, add_zero, add_zero]; rfl
  have b1 : HasDerivAt (fun u : ℝ => √((q.β₂ * (s.2.2 i + u * ds.2.2 i) + (1 - q.β₂) * (g i + u * dg i) ^ 2) / (1 - q.β₂ ^ (t + 1)) + ε ^ 2))
      ((q.β₂ * ds.2.2 i + (1 - q.β₂) * (2 * g i * dg i)) / (1 - q.β₂ ^ (t + 1)) / (2 * √(s'.2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2))) 0 := by
    have h2 := ((av.div_const (1 - q.β₂ ^ (t + 1))).add_const (ε ^ 2)).sqrt (by rw [v0]; exact hD.ne')
    rwa [v0] at h2
  have b2 := (am.div_const (1 - q.β₁ ^ (t + 1))).div b1 (by rw [v0]; exact hS.ne')
  rw [m0, v0] at b2
  have b3 := (a1 (s.1 i) (ds.1 i)).sub ((b2.add ((a1 (s.1 i) (ds.1 i)).const_mul (q.wd t * q.mask i))).const_mul (q.lr t))
  have e3 := key ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) _ b3
  refine Eq.trans e3 ?_
  rw [e1, e2]
  congr 3
  field_simp

end recursion

/-! ## Models trained with AdamW -/

section model
variable {Z Λ ι : Type} [MeasurableSpace Z] [Fintype ι] {K b : ℕ}

/-- `K`-fold training of the model `M` with AdamW: exogenous quantities `l`, damping `ε`, hyperparameters `q`, initial parameters `init k`, batches `B k t`. -/
noncomputable abbrev ParamModel.adamW (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) (l : Λ) (ε : ℝ) (q : AdamWHP ι) (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)) :
    TrainSetup Z (EuclideanSpace ℝ ι) (AdamState ι) K b := M.setup l (CVNet.adamW ε q) init B

variable (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) (l : Λ) {ε : ℝ} {q : AdamWHP ι} (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)) {T : ℕ}

theorem ParamModel.adamW_regular (hε : 0 < ε) {A : ℝ} (hq : q.Bdd T A) : (M.adamW l ε q init B).Regular T :=
  M.regular l (adamW_smooth hε T A) ⟨q, hq⟩ init B

/-- Training with the points `D` deleted follows the AdamW recursion; the gradient is the sum over the remaining training points of the batch, divided by the batch size. -/
theorem ParamModel.adamW_run_deleted (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) :
    IsAdamWRun ε q (init k) (fun t θ => (M.adamW l ε q init B).batchGrad x k D t θ) T (fun t => (M.adamW l ε q init B).theta x k D t)
      (fun t => ((M.adamW l ε q init B).state x k D t).2.1) (fun t => ((M.adamW l ε q init B).state x k D t).2.2) where
  theta_zero := rfl
  m_zero := rfl
  v_zero := rfl
  m_succ _ _ _ := rfl
  v_succ _ _ _ := rfl
  theta_succ _ _ _ := rfl

/-- **The saved training run is AdamW** on the gradients of the average training losses of the batches. -/
theorem ParamModel.adamW_run (hB : ∀ k, ∀ t < T, B k t ⊆ GDSpec.trainPts k ∅) (x : Pt K b → Z) (k : Fin K) :
    IsAdamWRun ε q (init k) (fun t θ => gradient (fun θ => ((B k t).card : ℝ)⁻¹ * ∑ p ∈ B k t, M.loss l (x p) θ) θ) T (fun t => (M.adamW l ε q init B).theta x k ∅ t)
      (fun t => ((M.adamW l ε q init B).state x k ∅ t).2.1) (fun t => ((M.adamW l ε q init B).state x k ∅ t).2.2) := by
  have h := M.adamW_run_deleted l (ε := ε) (q := q) init B (T := T) x k ∅
  have e : ∀ t < T, ∀ θ, (M.adamW l ε q init B).batchGrad x k ∅ t θ = gradient (fun θ => ((B k t).card : ℝ)⁻¹ * ∑ p ∈ B k t, M.loss l (x p) θ) θ := fun t ht θ =>
    (M.adamW l ε q init B).batchGrad_eq_gradient (fun z => (M.loss_temp.1 (l, z)).differentiable (by simp)) x k t (hB k t ht) θ
  exact
    { theta_zero := h.theta_zero
      m_zero := h.m_zero
      v_zero := h.v_zero
      m_succ := fun t ht i => by rw [← e t ht]; exact h.m_succ t ht i
      v_succ := fun t ht i => by rw [← e t ht]; exact h.v_succ t ht i
      theta_succ := h.theta_succ }

/-- The second-moment buffer is nonnegative. -/
theorem ParamModel.adamW_v_nonneg (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) (i : ι) :
    0 ≤ ((M.adamW l ε q init B).state x k D t).2.2 i := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_nonneg (mul_nonneg h0 ih) (mul_nonneg (by linarith) (sq_nonneg _))

/-- **The tangents from which the table of readings is computed** follow the derivative of the AdamW recursion. The derivative of the batch gradient is `batchTan`: the gradient of the source
point `j`, if it is in the batch, plus the Hessians of the training points of the batch. -/
theorem ParamModel.adamW_tangent (hε : 0 < ε) (h0 : 0 ≤ q.β₂) (h1 : q.β₂ < 1) (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) :
    IsAdamWTangent ε q (fun t => (M.adamW l ε q init B).batchGrad x k ∅ t ((M.adamW l ε q init B).theta x k ∅ t)) (fun t ϑ => (M.adamW l ε q init B).batchTan x k R j t ϑ) T
      (fun t => ((M.adamW l ε q init B).state x k ∅ t).2.1) (fun t => ((M.adamW l ε q init B).state x k ∅ t).2.2)
      (fun t => ((M.adamW l ε q init B).tangent x k R j t).1) (fun t => ((M.adamW l ε q init B).tangent x k R j t).2.1)
      (fun t => ((M.adamW l ε q init B).tangent x k R j t).2.2) := by
  have h := fun t i => adamW_step_fderiv hε h0 h1 t ((M.adamW l ε q init B).state x k ∅ t) ((M.adamW l ε q init B).tangent x k R j t)
    ((M.adamW l ε q init B).batchGrad x k ∅ t ((M.adamW l ε q init B).theta x k ∅ t))
    ((M.adamW l ε q init B).batchTan x k R j t ((M.adamW l ε q init B).tangent x k R j t).1) (M.adamW_v_nonneg l init B h0 h1 x k ∅ t) i
  exact
    { theta_zero := rfl
      m_zero := rfl
      v_zero := rfl
      m_succ := fun t _ i => (h t i).1
      v_succ := fun t _ i => (h t i).2.1
      theta_succ := fun t _ i => (h t i).2.2 }

/-- An entry of the table of readings: the gradient of the score of sample `i` at the trained parameters, paired with the derivative of the trained parameters with respect to the weight of `j`. -/
theorem ParamModel.adamW_table (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (i j : Pt K b) (hij : i.1 ≠ j.1) :
    (M.adamW l ε q init B).table T x a i j = inner ℝ (gradient (M.score l (x i)) ((M.adamW l ε q init B).theta x i.1 ∅ T))
      ((M.adamW l ε q init B).tangent x i.1 (univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1) j T).1 := ite_eq_right hij

end model

section main
variable {Z Λ ι : Type} [MeasurableSpace Z] [Fintype ι]

/-- **Error bars for models trained with AdamW.** Fix a model `M` with parameters in `ℝ^ι`, the damping `ε > 0` (added as `ε²` under the square root), the number of folds `K ≥ 2`, the number of steps
`T`, a bound `A` on the learning rates and weight decays, the batch fraction `1/ρ` and a bound `C₀`. For every tolerance `η` there is `n₀` such that for all fold sizes `b ≥ n₀`, all sample
laws, all exogenous quantities, **all AdamW hyperparameters in the bounded family** (`0 ≤ β₁, β₂ < 1`, arbitrary schedules and decay mask), all initial parameters with `‖init k‖ ≤ C₀` and all
batch schedules: if the true variance satisfies `σ² ≤ s²`, the four conclusions `BarsOK` hold. -/
theorem adamw_bars (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) {ε : ℝ} (hε : 0 < ε) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : AdamWHP ι) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ ι)
      (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        σ ^ 2 ≤ ((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)).s2 P →
          BarsOK ((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)) P ((M.adamW l ε q init B).table T) τ z α η := by
  obtain ⟨n₀, hn⟩ := smooth_optimizer_bars M (adamW_smooth (ι := ι) hε T A) hK ρ C₀ hσ hz hτ hη
  exact ⟨n₀, fun b hb P _ l q hq init B hi hB hs => hn b hb P l ⟨q, hq⟩ init B hi hB hs⟩

/-- **Errors of the variance estimates for AdamW, no lower bound on the true variance.** For every `ε' > 0` there is a constant `C`, the same for all sample laws, all AdamW hyperparameters in the bounded
family, all initial parameters with `‖init k‖ ≤ C₀` and all batch schedules, such that for all `b ≥ 2`: the estimate `V̂` from deletion retraining is integrable and
`E|V̂ - s²| ≤ C n^{-1/2+ε'}`, and for `1 ≤ m ≤ b` source points per fold the readings from one training run have mean absolute error at most `C n^ε' (m/n + m^{-1/2} + n^{-1/2})`. -/
theorem adamw_error (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) {ε : ℝ} (hε : 0 < ε) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : AdamWHP ι) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ ι)
      (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        (Integrable (fun x => ((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)).Vhat x) (sampleLaw K b P) ∧
          ∫ x, |((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)).Vhat x - ((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)).s2 P| ∂sampleLaw K b P
            ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε')) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ b → ReadRad ((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)) P ((M.adamW l ε q init B).table T) m
          (C * ((K : ℝ) * b) ^ ε' * ((m : ℝ) / ((K : ℝ) * b) + 1 / √(m : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨C, hC, h⟩ := smooth_optimizer_error M (adamW_smooth (ι := ι) hε T A) hK ρ C₀ hε'
  exact ⟨C, hC, fun b hb P _ l q hq init B hi hB => h b hb P l ⟨q, hq⟩ init B hi hB⟩

end main

end CVNet
