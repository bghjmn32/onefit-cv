import CVNet.Reading.MultistepTangent
import Mathlib.Analysis.Calculus.Gradient.Basic
/-! # General linear history updates: definitions -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- The linear-history training rule: a general update that is linear in the history, with a fixed
number of steps. `α β γ` are the three tables of history weights; `wt k t s` is `ω_{t,s}` for the
model of fold `k`; `init k` is `θ_0^{(k)}`; the gradient of the training objective at one sample
is `∇_θ Ψ(θ; z) = (read z)† (grad t z (read z θ))` (in the autonomous case `Ψ` does not change with the
step, which is the case of `grad` independent of `t`); the evaluation loss at one sample is `e(θ;
z) = score z (read z θ)`. -/
structure LSpec (Z Θ E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K b : ℕ) where
  read : Z → Θ →L[ℝ] E
  grad : ℕ → Z → E → E
  score : Z → E → ℝ
  init : Fin K → Θ
  α : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  γ : ℕ → ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ
  meas_read : ∀ ϑ : Θ, Measurable fun z => read z ϑ
  meas_grad : ∀ t, Measurable (Function.uncurry (grad t))
  meas_score : Measurable (Function.uncurry score)

section unroll
variable (α β γ : ℕ → ℕ → ℝ)

/-- Coefficient of the initial value in `θ_t`. -/
noncomputable def unA : ℕ → ℝ
  | 0 => 1
  | t + 1 => ∑ τ : Fin (t + 1), α t τ * unA τ

/-- Coefficient of the gradient of step `r` in `θ_t`. -/
noncomputable def unC (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (∑ τ : Fin (t + 1), α t τ * unC r τ) - (if r < t + 1 then β t r else 0)

/-- Coefficient of the initial value in the evaluation point `θ̃_t`. -/
noncomputable def qA (t : ℕ) : ℝ := ∑ τ ∈ range (t + 1), γ t τ * unA α τ

/-- Coefficient of the gradient of step `r` in the evaluation point `θ̃_t`. -/
noncomputable def qC (r t : ℕ) : ℝ := ∑ τ ∈ range (t + 1), γ t τ * unC α β r τ

theorem unA_zero : unA α 0 = 1 := by rw [unA]

theorem unA_succ (t : ℕ) : unA α (t + 1) = ∑ τ ∈ range (t + 1), α t τ * unA α τ := by
  rw [unA, Finset.sum_range]

theorem unC_zero (r : ℕ) : unC α β r 0 = 0 := by rw [unC]

theorem unC_succ (r t : ℕ) :
    unC α β r (t + 1) = (∑ τ ∈ range (t + 1), α t τ * unC α β r τ) - (if r < t + 1 then β t r else 0) := by
  rw [unC, Finset.sum_range]

theorem unC_of_le {r t : ℕ} (h : t ≤ r) : unC α β r t = 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => exact unC_zero α β r
    | succ t =>
      rw [unC_succ, ite_eq_right (not_lt.2 h), sub_zero]
      refine sum_eq_zero fun τ hτ => ?_
      have h1 := mem_range.1 hτ
      rw [ih τ h1 (h1.le.trans h), mul_zero]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem unroll {u w : ℕ → V}
    (h : ∀ t, u (t + 1) = ∑ τ ∈ range (t + 1), α t τ • u τ - ∑ τ ∈ range (t + 1), β t τ • w τ) (t : ℕ) :
    u t = unA α t • u 0 + ∑ r ∈ range t, unC α β r t • w r := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [unA_zero, one_smul, range_zero, sum_empty, add_zero]
    | succ t =>
      have e1 : ∀ τ ∈ range (t + 1), α t τ • u τ
          = (α t τ * unA α τ) • u 0 + ∑ r ∈ range (t + 1), (α t τ * unC α β r τ) • w r := by
        intro τ hτ
        have h1 := mem_range.1 hτ
        rw [ih τ h1, smul_add, smul_smul, smul_sum]
        simp only [smul_smul]
        congr 1
        refine sum_subset (range_subset_range.2 h1.le) fun r _ hr => ?_
        rw [unC_of_le α β (not_lt.1 fun h2 => hr (mem_range.2 h2)), mul_zero, zero_smul]
      rw [h t, sum_congr rfl e1, sum_add_distrib, ← sum_smul, ← unA_succ, sum_comm, add_sub_assoc, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun r hr => ?_
      rw [← sum_smul, ← sub_smul, unC_succ, ite_eq_left (mem_range.1 hr)]

theorem unroll_query {u w : ℕ → V}
    (h : ∀ t, u (t + 1) = ∑ τ ∈ range (t + 1), α t τ • u τ - ∑ τ ∈ range (t + 1), β t τ • w τ) (t : ℕ) :
    ∑ τ ∈ range (t + 1), γ t τ • u τ = qA α γ t • u 0 + ∑ r ∈ range t, qC α β γ r t • w r := by
  have e1 : ∀ τ ∈ range (t + 1), γ t τ • u τ
      = (γ t τ * unA α τ) • u 0 + ∑ r ∈ range t, (γ t τ * unC α β r τ) • w r := by
    intro τ hτ
    have h1 := Nat.lt_succ_iff.1 (mem_range.1 hτ)
    rw [unroll α β h τ, smul_add, smul_smul, smul_sum]
    simp only [smul_smul]
    congr 1
    refine sum_subset (range_subset_range.2 h1) fun r _ hr => ?_
    rw [unC_of_le α β (not_lt.1 fun h2 => hr (mem_range.2 h2)), mul_zero, zero_smul]
  rw [sum_congr rfl e1, sum_add_distrib, ← sum_smul, sum_comm]
  congr 1
  exact sum_congr rfl fun r _ => (sum_smul).symm

end unroll

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace LSpec
variable (S : LSpec Z Θ E K b)

/-- `∇_θ Ψ(θ; z)`: gradient of the training objective at one sample with respect to all
parameters. -/
noncomputable def pgrad (t : ℕ) (z : Z) (θ : Θ) : Θ := ContinuousLinearMap.adjoint (S.read z) (S.grad t z (S.read z θ))

/-- `H(θ; z)[ϑ]`: derivative of `∇_θ Ψ(·; z)` at `θ` in the direction `ϑ`, i.e. the Hessian
applied to `ϑ`. -/
noncomputable def hess (t : ℕ) (z : Z) (θ ϑ : Θ) : Θ := fderiv ℝ (S.pgrad t z) θ ϑ

/-- `e(θ; z)`: evaluation loss at one sample. -/
noncomputable def loss (z : Z) (θ : Θ) : ℝ := S.score z (S.read z θ)

/-- The linear-history training rule after deletion, `θ_t^D`: model of fold `k` with the points `D`
deleted. The denominator is always `L = (K-1) b`; `trainPts k D = S_k ∖ D`. -/
noncomputable def theta (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) : ℕ → Θ
  | 0 => S.init k
  | t + 1 => ∑ τ : Fin (t + 1), S.α t τ • theta x k D τ
      - ∑ τ : Fin (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D,
          S.wt k τ s • S.pgrad τ (x s) (∑ u : Fin ((τ : ℕ) + 1), S.γ τ u • theta x k D u)
  decreasing_by
    · exact τ.isLt
    · have h1 := τ.isLt; have h2 := u.isLt; omega

/-- The evaluation point `θ̃_t^D = ∑_{τ≤t} γ_{t,τ} θ_τ^D`. -/
noncomputable def query (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : Θ :=
  ∑ τ ∈ range (t + 1), S.γ t τ • S.theta x k D τ

theorem theta_zero (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) : S.theta x k D 0 = S.init k := by rw [theta]

theorem theta_succ (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    S.theta x k D (t + 1) = ∑ τ ∈ range (t + 1), S.α t τ • S.theta x k D τ
      - ∑ τ ∈ range (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D,
          S.wt k τ s • S.pgrad τ (x s) (S.query x k D τ) := by
  rw [theta, Finset.sum_range, Finset.sum_range]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  unfold query
  rw [Finset.sum_range]

/-- The first-order tangent recursion, `D̃_{j,t}^{(k,l)}`, with `R = R_{k,l}` removed from the
curvature; the trajectory points `θ̃_r^{(k)}` are those of the full run. -/
noncomputable def tan (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) : ℕ → Θ
  | 0 => 0
  | t + 1 => ∑ r : Fin (t + 1), S.α t r • tan x k R j r
      - ∑ r : Fin (t + 1), (S.β t r / (((K : ℝ) - 1) * b)) •
          (S.wt k r j • S.pgrad r (x j) (S.query x k ∅ r)
            + ∑ s ∈ GDSpec.trainPts k R, S.wt k r s •
                S.hess r (x s) (S.query x k ∅ r) (∑ u : Fin ((r : ℕ) + 1), S.γ r u • tan x k R j u))
  decreasing_by
    · exact r.isLt
    · have h1 := r.isLt; have h2 := u.isLt; omega

theorem tan_zero (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) : S.tan x k R j 0 = 0 := by rw [tan]

theorem tan_succ (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    S.tan x k R j (t + 1) = ∑ r ∈ range (t + 1), S.α t r • S.tan x k R j r
      - ∑ r ∈ range (t + 1), (S.β t r / (((K : ℝ) - 1) * b)) •
          (S.wt k r j • S.pgrad r (x j) (S.query x k ∅ r)
            + ∑ s ∈ GDSpec.trainPts k R, S.wt k r s •
                S.hess r (x s) (S.query x k ∅ r) (∑ u ∈ range (r + 1), S.γ r u • S.tan x k R j u)) := by
  rw [tan, Finset.sum_range, Finset.sum_range]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_range]

/-- `Δ̃_ij = ⟨∇_θ e(θ_T^{(k)}; Z_i), D̃_{j,T}^{(k,l)}⟩` with `k = i.1`, `l = j.1` and `R_{k,l} =
A_l` (the `h` sources drawn in fold `l`); zero inside a fold. -/
noncomputable def dfold (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (i j : Pt K b) : ℝ :=
  if i.1 = j.1 then 0 else
    inner ℝ (gradient (S.loss (x i)) (S.theta x i.1 ∅ T))
      (S.tan x i.1 (univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1) j T)

/-- Loss at the point `ζ` of the model trained for `T` steps, i.e. the `K`-fold procedure. -/
noncomputable def phi (T : ℕ) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (ζ : Z) : ℝ := S.loss ζ (S.theta x k D T)

theorem hess_eq {t : ℕ} {z : Z} (hg : Differentiable ℝ (S.grad t z)) (θ ϑ : Θ) :
    S.hess t z θ ϑ = ContinuousLinearMap.adjoint (S.read z) (fderiv ℝ (S.grad t z) (S.read z θ) (S.read z ϑ)) := by
  have h1 : HasFDerivAt (S.pgrad t z)
      ((ContinuousLinearMap.adjoint (S.read z)).comp ((fderiv ℝ (S.grad t z) (S.read z θ)).comp (S.read z))) θ :=
    (ContinuousLinearMap.adjoint (S.read z)).hasFDerivAt.comp θ
      ((hg (S.read z θ)).hasFDerivAt.comp θ (S.read z).hasFDerivAt)
  unfold hess
  rw [h1.fderiv]
  rfl

theorem inner_gradient_loss {z : Z} (hs : Differentiable ℝ (S.score z)) (θ ϑ : Θ) :
    inner ℝ (gradient (S.loss z) θ) ϑ = fderiv ℝ (S.score z) (S.read z θ) (S.read z ϑ) := by
  have h1 : HasFDerivAt (S.loss z) ((fderiv ℝ (S.score z) (S.read z θ)).comp (S.read z)) θ :=
    (hs (S.read z θ)).hasFDerivAt.comp θ (S.read z).hasFDerivAt
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, h1.fderiv]
  rfl

theorem pgrad_eq_gradient {t : ℕ} {z : Z} {ψ : E → ℝ} (hψ : Differentiable ℝ ψ) (h : S.grad t z = gradient ψ) (θ : Θ) :
    S.pgrad t z θ = gradient (fun θ => ψ (S.read z θ)) θ := by
  have h1 : HasFDerivAt (fun θ => ψ (S.read z θ)) ((fderiv ℝ ψ (S.read z θ)).comp (S.read z)) θ :=
    (hψ (S.read z θ)).hasFDerivAt.comp θ (S.read z).hasFDerivAt
  refine ext_inner_right ℝ fun v => ?_
  unfold pgrad gradient
  rw [InnerProductSpace.toDual_symm_apply, h1.fderiv, ContinuousLinearMap.adjoint_inner_left, h]
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- The linear multistep method obtained by unrolling the history weights: the evaluation points
of the steps `j < T` use `qA, qC`, the last one `j = T` uses `unA, unC`. -/
noncomputable def toM (T : ℕ) : MSpec Z Θ E K b where
  read := S.read
  grad := S.grad
  score := S.score
  base k j := (if j = T then unA S.α T else qA S.α S.γ j) • S.init k
  coef j r := if j = T then unC S.α S.β r T else qC S.α S.β S.γ r j
  wt := S.wt
  meas_read := S.meas_read
  meas_grad := S.meas_grad
  meas_score := S.meas_score

variable (T : ℕ)

theorem theta_unroll (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    S.theta x k D (t + 1) = ∑ τ ∈ range (t + 1), S.α t τ • S.theta x k D τ
      - ∑ τ ∈ range (t + 1), S.β t τ • (S.toM T).gsum x k D τ (S.query x k D τ) := by
  rw [theta_succ]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  rw [div_eq_mul_inv, mul_smul]
  rfl

theorem toM_pt (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {t : ℕ} (ht : t < T) :
    (S.toM T).pt x k D t = S.query x k D t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 := unroll_query S.α S.β S.γ (S.theta_unroll T x k D) t
    rw [S.theta_zero] at h1
    rw [MSpec.pt_eq, query, h1]
    have h2 : (S.toM T).base k t = qA S.α S.γ t • S.init k := by
      show (if t = T then unA S.α T else qA S.α S.γ t) • S.init k = _
      rw [ite_eq_right ht.ne]
    rw [h2]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have h3 : (S.toM T).coef t r = qC S.α S.β S.γ r t := ite_eq_right ht.ne
    rw [h3, ih r hr' (hr'.trans ht)]

theorem toM_pt_last (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) : (S.toM T).pt x k D T = S.theta x k D T := by
  have h1 := unroll S.α S.β (S.theta_unroll T x k D) T
  rw [S.theta_zero] at h1
  rw [MSpec.pt_eq, h1]
  have h2 : (S.toM T).base k T = unA S.α T • S.init k := by
    show (if T = T then unA S.α T else qA S.α S.γ T) • S.init k = _
    rw [ite_eq_left rfl]
  rw [h2]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have h3 : (S.toM T).coef T r = unC S.α S.β r T := ite_eq_left rfl
  rw [h3, S.toM_pt T x k D (mem_range.1 hr)]

theorem toM_phi (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (ζ : Z) : (S.toM T).phi T x k D ζ = S.phi T x k D ζ := by
  unfold MSpec.phi phi loss
  rw [S.toM_pt_last T x k D]
  rfl

/-- The full term of step `r` in the tangent recursion (forcing plus curvature), divided by `L`. -/
noncomputable def drive (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (r : ℕ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • (S.wt k r j • S.pgrad r (x j) (S.query x k ∅ r)
    + ∑ s ∈ GDSpec.trainPts k R, S.wt k r s •
        S.hess r (x s) (S.query x k ∅ r) (∑ u ∈ range (r + 1), S.γ r u • S.tan x k R j u))

theorem tan_unroll (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    S.tan x k R j (t + 1) = ∑ r ∈ range (t + 1), S.α t r • S.tan x k R j r
      - ∑ r ∈ range (t + 1), S.β t r • S.drive x k R j r := by
  rw [tan_succ]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [div_eq_mul_inv, mul_smul]
  rfl

theorem drive_eq (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b)
    {r : ℕ} (hr : r < T) :
    (S.toM T).force x k r j + (S.toM T).curv x k R r (∑ u ∈ range (r + 1), S.γ r u • S.tan x k R j u) = S.drive x k R j r := by
  unfold MSpec.force MSpec.curv drive
  rw [S.toM_pt T x k ∅ hr, smul_add]
  congr 1
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [S.hess_eq (hg r (x s))]
  rfl

theorem toM_tan (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b)
    {t : ℕ} (ht : t < T) : (S.toM T).tan x k R j t = ∑ u ∈ range (t + 1), S.γ t u • S.tan x k R j u := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 := unroll_query S.α S.β S.γ (S.tan_unroll x k R j) t
    rw [S.tan_zero, smul_zero, zero_add] at h1
    rw [MSpec.tan_eq, h1]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have h3 : (S.toM T).coef t r = qC S.α S.β S.γ r t := ite_eq_right ht.ne
    rw [h3, ih r hr' (hr'.trans ht), S.drive_eq T hg x k R j (hr'.trans ht)]

theorem toM_tan_last (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b))
    (j : Pt K b) : (S.toM T).tan x k R j T = S.tan x k R j T := by
  have h1 := unroll S.α S.β (S.tan_unroll x k R j) T
  rw [S.tan_zero, smul_zero, zero_add] at h1
  rw [MSpec.tan_eq, h1]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.1 hr
  have h3 : (S.toM T).coef T r = unC S.α S.β r T := ite_eq_left rfl
  rw [h3, S.toM_tan T hg x k R j hr', S.drive_eq T hg x k R j hr']

theorem toM_dfold (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (hs : ∀ z, Differentiable ℝ (S.score z)) (x : Pt K b → Z)
    (a : Fin K → Finset (Fin b)) : (S.toM T).dfold T x a = S.dfold T x a := by
  funext i j
  unfold MSpec.dfold dfold
  by_cases hij : i.1 = j.1
  · simp only [hij, ite_true]
  · simp only [hij, ite_false]
    rw [S.toM_pt_last T x i.1 ∅, S.toM_tan_last T hg x i.1 _ j, GDSpec.remSet_false, S.inner_gradient_loss (hs (x i))]
    rfl

end LSpec
end

end CVNet
