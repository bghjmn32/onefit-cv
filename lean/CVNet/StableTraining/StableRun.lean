import CVNet.Dom
/-! # Gradient training with a bounded amplification: definitions

Everything here concerns one fixed data set `x` and one fold `k`. The training rule is a `GDSpec`
without momentum: `θ ← keep_t θ - lr_t L⁻¹ ∑_s wt_s (read z_s)† (grad z_s (read z_s θ))`, with
`L = (K-1) b`. `stepLin` is the derivative of one step along a run and `transition` is the product
of these derivatives over a time window. `StableAt` collects what a data set must satisfy; the
number of steps `T` appears in it only as the range of the time indices. -/

open Finset

namespace CVNet
section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec

/-- Gradient descent without momentum, with nonnegative step sizes. Sample weights are bounded by
`A`. The training gradient and the evaluation loss are three times continuously differentiable in
the readout, and they and their derivatives up to order three are bounded by `A`. Nothing is
assumed about the size of the step sizes, of the weight decay factors `keep`, or about the number
of steps. -/
structure PlainGD (S : GDSpec Z Θ E K b) (A : ℝ) : Prop where
  mom_zero : ∀ t, S.mom t = 0
  ext_zero : ∀ t, S.ext t = 0
  lr_nonneg : ∀ t, 0 ≤ S.lr t
  wt_le : ∀ k t s, |S.wt k t s| ≤ A
  grad_smooth : ∀ z, ContDiff ℝ 3 (S.grad z)
  grad_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad z) e‖ ≤ A
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ A

variable (S : GDSpec Z Θ E K b)

/-- Derivative `M^B_t` of training step `t` along the run that leaves out the points of `B`:
`keep_t I - lr_t L⁻¹ ∑_{s ∉ B} wt_s X_s† (grad z_s)'(X_s θ^B_t) X_s`, where `X_s = read z_s`. -/
noncomputable def stepLin (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) : Θ →L[ℝ] Θ :=
  S.keep t • ContinuousLinearMap.id ℝ Θ - (S.lr t * (((K : ℝ) - 1) * b)⁻¹) •
    ∑ s ∈ trainPts k B, S.wt k t s • ((ContinuousLinearMap.adjoint (S.read (x s))) ∘L
      (fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t))) ∘L (S.read (x s)))

/-- Transition operator `Φ^B(t, e) = M^B_{t-1} ∘ ⋯ ∘ M^B_e` of the linearised run from time `e` to
time `t`; the identity when `t ≤ e`. The starting time `e` is the first argument. -/
noncomputable def transition (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (e : ℕ) :
    ℕ → Θ →L[ℝ] Θ
  | 0 => ContinuousLinearMap.id ℝ Θ
  | t + 1 => if e ≤ t then (S.stepLin x k B t) ∘L (transition x k B e t)
      else ContinuousLinearMap.id ℝ Θ

/-- The conditions on one data set `x` and one fold `k`, for `T` training steps, `n = K b`.
`Λ` bounds the accumulated amplification of a perturbation of the gradients, `τ` is the size of a
readout in a direction that does not depend on the sample being read. -/
structure StableAt (T : ℕ) (ϱ Λ τ : ℝ) (x : Pt K b → Z) (k : Fin K) : Prop where
  /-- the stacked data matrix has operator norm at most `ϱ √n` -/
  stack : ∀ v : Θ, ∑ p, ‖S.read (x p) v‖ ^ 2 ≤ ϱ ^ 2 * ((K : ℝ) * b) * ‖v‖ ^ 2
  /-- training is stable: one envelope `w` bounds the amplification of every run with at most two
  deleted points, and its sum over the time of the perturbation is at most `Λ`, whatever the
  number of steps -/
  envelope : ∃ w : ℕ → ℕ → ℝ, (∀ t e, 0 ≤ w t e) ∧
    (∀ B : Finset (Pt K b), B.card ≤ 2 → ∀ t ≤ T, ∀ e < t,
      S.lr e * ‖S.transition x k B (e + 1) t‖ ≤ w t e) ∧
    ∀ t ≤ T, ∑ e ∈ range t, w t e ≤ Λ
  /-- a deleted point `j` is read by the other training points at the level of an independent
  sample: the runs without `j` do not depend on it -/
  cross : ∀ B : Finset (Pt K b), B.card ≤ 2 → ∀ j ∈ B, j.1 ≠ k → ∀ s ∈ trainPts k B,
    ∀ t ≤ T, ∀ e < t,
    ‖(S.read (x s)) ∘L (S.transition x k B (e + 1) t) ∘L
        (ContinuousLinearMap.adjoint (S.read (x j)))‖
      ≤ τ * (ϱ * √((K : ℝ) * b)) * ‖S.transition x k B (e + 1) t‖
  /-- a held-out point reads the effect of one deletion on the final parameters at the level of an
  independent sample -/
  heldOut : ∀ (i : Fin b) (B : Finset (Pt K b)), B.card ≤ 1 → ∀ j ∈ trainPts k B,
    ‖S.read (x (k, i)) (S.par x k B T - S.par x k (insert j B) T)‖
      ≤ τ * ‖S.par x k B T - S.par x k (insert j B) T‖

end GDSpec
end
end CVNet
