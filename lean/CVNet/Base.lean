import Mathlib
/-! # Definitions and interfaces for error bars from cross-validation -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet

/-- Index of a data point: its fold and its position inside the fold. -/
abbrev Pt (K b : ℕ) := Fin K × Fin b

/-- Law of an i.i.d. sample. -/
noncomputable def sampleLaw {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (P : Measure Z) :
    Measure (Pt K b → Z) := Measure.pi fun _ => P

instance {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (sampleLaw K b P) := by unfold sampleLaw; infer_instance

/-- A `K`-fold procedure. `φ x k B ζ` is the loss at the test point `ζ` of the fold-`k` model
trained on the sample `x` without fold `k` and without the points of `B`. `reads`: the fold-`k`
model reads only points outside fold `k` and outside `B`; the part of `B` inside fold `k` has no
effect. -/
structure CVArray (Z : Type*) [MeasurableSpace Z] (K b : ℕ) where
  φ : (Pt K b → Z) → Fin K → Finset (Pt K b) → Z → ℝ
  reads : ∀ (k : Fin K) (B B' : Finset (Pt K b)) (x x' : Pt K b → Z),
    (∀ p : Pt K b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) →
    (∀ p : Pt K b, p.1 ≠ k → p ∉ B → x p = x' p) → φ x k B = φ x' k B'
  meas : ∀ (k : Fin K) (B : Finset (Pt K b)),
    Measurable fun q : (Pt K b → Z) × Z => φ q.1 k B q.2

namespace CVArray
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Held-out loss of the point `p`: loss at `p` of the fold-`p.1` model trained without `B`; `B =
∅` is the loss table. -/
def loss (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) : ℝ := A.φ x p.1 B (x p)

/-- Risk of the fold-`k` model at an independent new point. -/
noncomputable def risk (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : ℝ := ∫ ζ, A.φ x k B ζ ∂P

/-- Centred loss `J_p`. -/
noncomputable def J (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) : ℝ :=
  A.loss x p B - A.risk P x p.1 B

/-- First-order deletion difference `δ_j J_p` with base set `B`; for `B = ∅` this is `Δ_{pj}`. -/
noncomputable def dJ (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)) : ℝ :=
  A.J P x p B - A.J P x p (insert j B)

/-- Second-order deletion difference `δ_r δ_j J_p` with base set `B`. -/
noncomputable def ddJ (x : Pt K b → Z) (p r j : Pt K b) (B : Finset (Pt K b)) : ℝ :=
  A.J P x p B - A.J P x p (insert r B) - A.J P x p (insert j B) + A.J P x p (insert r (insert j B))

/-- Loss variance `D_{*,k}` of the fold-`k` model at a new point. -/
noncomputable def condVar (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : ℝ :=
  ∫ ζ, (A.φ x k B ζ - A.risk P x k B) ^ 2 ∂P

/-- The cross-validation estimate `R̂`. -/
noncomputable def Rhat (x : Pt K b → Z) : ℝ := (∑ p, A.loss x p ∅) / ((K : ℝ) * b)

/-- The target `R̄`: average of the true risks of the `K` fold models (random). -/
noncomputable def Rbar (x : Pt K b → Z) : ℝ := (∑ k, A.risk P x k ∅) / K

/-- The true variance `s² = E[(√n (R̂ - R̄))²]`. -/
noncomputable def s2 : ℝ := ((K : ℝ) * b) * ∫ x, (A.Rhat x - A.Rbar P x) ^ 2 ∂sampleLaw K b P

/-- Deletion-retraining table `d_{pq} = e_p - e_p^{(-q)}`, zero inside a fold. Uses the data
only, not `P`. -/
noncomputable def delTable (x : Pt K b → Z) (p q : Pt K b) : ℝ :=
  if p.1 = q.1 then 0 else A.loss x p ∅ - A.loss x p {q}

/-- `D̂`: average of the within-fold sample variances. -/
noncomputable def Dhat (x : Pt K b → Z) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, (A.loss x (k, i) ∅ - (∑ u : Fin b, A.loss x (k, u) ∅) / b) ^ 2)
    / ((b : ℝ) - 1)) / K

end CVArray

/-- Within-fold leave-one-out centring `P_b`: from every entry subtract the average of the other
`b-1` rows of the same fold, column by column. -/
noncomputable def center {K b : ℕ} (T : Pt K b → Pt K b → ℝ) (p q : Pt K b) : ℝ :=
  T p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), T (p.1, u) q) / ((b : ℝ) - 1)

/-- Two-way cross-fold product sum `Q(T) = n⁻¹ ∑_{different folds} T_{pq} T_{qp}`. -/
noncomputable def Qform {K b : ℕ} (T : Pt K b → Pt K b → ℝ) : ℝ :=
  (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else T p q * T q p) / ((K : ℝ) * b)

namespace CVArray
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Variance estimate `V̂ = D̂ + Q(P_b d)`. Uses the data only. -/
noncomputable def Vhat (x : Pt K b → Z) : ℝ := A.Dhat x + Qform (center (A.delTable x))

/-- Stability interface: every input the statistical part needs. `M` bounds the loss and `Λ ≥ 1`
is a slowly growing factor (`C n^ε` in applications). `one` says `|δ_j J_p| ≲ n^{-1/2}`, `two`
says `|δ_r δ_j J_p| ≲ n^{-1}`, the other five are grouped bounds. -/
structure Stab (M Λ : ℝ) : Prop where
  one_le : 1 ≤ Λ
  bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ M
  /-- pointwise first-order differences -/
  one : ∀ (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 →
    ∫ x, (A.dJ P x p j B) ^ 4 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b) ^ 2
  /-- pointwise second-order differences -/
  two : ∀ p r j : Pt K b, p.1 ≠ r.1 → p.1 ≠ j.1 → r ≠ j →
    ∫ x, (A.ddJ P x p r j ∅) ^ 4 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b) ^ 4
  /-- deletion differences of the conditional fold variance, sum of squares -/
  var : ∀ k : Fin K, ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
    ∫ x, (A.condVar P x k ∅ - A.condVar P x k {r}) ^ 2 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b)
  /-- Efron–Stein main term of `Q(Δ)` -/
  grpQ : ∀ k : Fin K, ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
    ∫ x, (∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Pt K b => j.1 ≠ k ∧ j ≠ r),
      A.ddJ P x (k, i) r j ∅ * A.dJ P x j (k, i) ∅) ^ 2 ∂sampleLaw K b P ≤ Λ * ((K : ℝ) * b)
  /-- the `τ²` term of the Stein coupling, sum of squares over `j'` -/
  grp5 : ∀ j : Pt K b, ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1),
    ∫ x, (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'),
      A.J P x i {j} * A.ddJ P x j i j' ∅) ^ 2 ∂sampleLaw K b P ≤ Λ
  /-- the `τ³` term of the Stein coupling -/
  grp6 : ∀ j j' : Pt K b, j ≠ j' →
    ∫ x, (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'),
      (A.J P x i {j} - A.J P x i {j, j'}) * A.dJ P x j i {j'}) ^ 2 ∂sampleLaw K b P
      ≤ Λ / ((K : ℝ) * b)
  /-- the quantity `m_j` of the Stein coupling itself -/
  grp7 : ∀ j : Pt K b,
    ∫ x, (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.J P x i {j} * A.dJ P x j i ∅) ^ 2
      ∂sampleLaw K b P ≤ Λ

end CVArray

section GD
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A training rule. `read z : Θ →L E` is how the parameters meet the sample `z`, e.g. `(W, v) ↦
(W x, v)`; a convolutional or block-shared first layer also has this form. `grad z : E → E` is
the gradient of the training loss of `z` with respect to the readout, and `score z : E → ℝ` is
the evaluation loss at `z`. Step `t`: `g = L⁻¹ ∑_{s ∈ S∖B} wt_s · (read z_s)† (grad z_s (read z_s
θ))`, `m ← mom·m + g`, `θ ← keep·θ - lr·m - ext·g`. `wt k t s` is the weight of sample `s` at
step `t` in fold `k` (for mini-batches: batch indicator times the inflation factor). Initial
value, batches and step-size tables do not depend on the data. -/
structure GDSpec (Z Θ E : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K b : ℕ) where
  read : Z → Θ →L[ℝ] E
  grad : Z → E → E
  score : Z → E → ℝ
  init : Fin K → Θ
  keep : ℕ → ℝ
  mom : ℕ → ℝ
  lr : ℕ → ℝ
  ext : ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ
  meas_read : ∀ ϑ : Θ, Measurable fun z => read z ϑ
  meas_grad : Measurable (Function.uncurry grad)
  meas_score : Measurable (Function.uncurry score)

namespace GDSpec
variable {K b : ℕ} (S : GDSpec Z Θ E K b)

/-- Training points of fold `k` after removing `B`. -/
def trainPts (k : Fin K) (B : Finset (Pt K b)) : Finset (Pt K b) :=
  univ.filter fun p => p.1 ≠ k ∧ p ∉ B

/-- The (mini-batch) gradient at step `t`; the denominator is always `L = (K-1) b`. -/
noncomputable def gsum (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) (θ : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts k B,
    S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) θ))

/-- Training trajectory (parameters, momentum). -/
noncomputable def run (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : ℕ → Θ × Θ
  | 0 => (S.init k, 0)
  | t + 1 =>
    let θ := (run x k B t).1
    let g := S.gsum x k B t θ
    let m := S.mom t • (run x k B t).2 + g
    (S.keep t • θ - S.lr t • m - S.ext t • g, m)

/-- Parameters after step `t`. -/
noncomputable def par (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) : Θ :=
  (S.run x k B t).1

/-- Loss `φ x k B ζ` of the model trained for `T` steps. -/
noncomputable def phi (T : ℕ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) : ℝ :=
  S.score ζ (S.read ζ (S.par x k B T))

end GDSpec

/-- The readouts of all samples stacked into one operator `Θ → ℓ²(Pt; E)`; its operator norm is
that of the data matrix. -/
noncomputable def stackNorm {K b : ℕ} (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) : ℝ :=
  sSup ((fun ϑ : Θ => √(∑ s, ‖read (x s) ϑ‖ ^ 2)) '' Metric.closedBall 0 1)

/-- The hypotheses: conditions on the data law and on the network, no stability assumption on the
learner. Constants `A C₀ C M`, growth exponent `c`, moment constants `Cp`, number of steps `T`. -/
structure GDHyp {K b : ℕ} (S : GDSpec Z Θ E K b) (P : Measure Z) (T : ℕ) (A C₀ C M : ℝ) (c : ℕ)
    (Cp : ℕ → ℝ) : Prop where
  init_le : ∀ k, ‖S.init k‖ ≤ C₀
  keep_le : ∀ t < T, |S.keep t| ≤ A
  mom_le : ∀ t < T, |S.mom t| ≤ A
  lr_le : ∀ t < T, |S.lr t| ≤ A
  ext_le : ∀ t < T, |S.ext t| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |S.wt k t s| ≤ A
  /-- the training gradient is three times continuously differentiable, and its derivatives of
  order zero to three grow at most polynomially -/
  grad_smooth : ∀ z, ContDiff ℝ 3 (S.grad z)
  grad_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad z) e‖ ≤ C * (1 + ‖e‖) ^ c
  /-- the evaluation loss is bounded and three times continuously differentiable, with
  derivatives of order one to three growing at most polynomially -/
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ C * (1 + ‖e‖) ^ c
  score_bdd : ∀ z e, |S.score z e| ≤ M
  /-- the readout in every fixed direction has moments of all orders -/
  dir_int : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read z ϑ‖ ^ q) P
  dir_mom : ∀ (q : ℕ) (ϑ : Θ), ∫ z, ‖S.read z ϑ‖ ^ q ∂P ≤ Cp q * ‖ϑ‖ ^ q
  /-- the operator norm of the data matrix is of order `√n`, with all moments -/
  op_int : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read x ^ q) (sampleLaw K b P)
  op_mom : ∀ q : ℕ, ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P ≤ Cp q * √((K : ℝ) * b) ^ q

end GD
end CVNet
