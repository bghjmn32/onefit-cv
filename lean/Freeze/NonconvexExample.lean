import Freeze.SgdSteps
/-! # The example with nonconvex losses and a ridge penalty, written out -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze
universe u v

/-- **Mini-batch gradient descent on nonconvex smooth losses with a ridge penalty that exceeds the negative curvature,
written out.** For every batch size, every step size with `η (ν + β) ≤ 1`, every number of steps and every sample size,
`|C_n| ≤ (4 K / n) (Λ G₀ / (ν - βm))²`.

* `g z`, `H z θ`: gradient and Hessian, with respect to the parameters, of the training loss of the example `z`. On the
  ball of radius `G₀ / ν` the gradient has norm at most `G₀` and the Hessian is symmetric with eigenvalues in
  `[-βm, β]`, where `0 ≤ βm < ν` and `0 ≤ β`.
* `θ x k M t`: parameters of fold `k` after `t` steps of
  `θ ← θ - η (|batch|⁻¹ ∑_{i ∈ batch, i ∉ M} g (x i) θ + ν θ)`; masking the examples of `M` removes their gradient
  terms and keeps the denominators and the number of steps.
* `batch`, `θ₀`: fixed before the data are seen; the starting values lie in the ball of radius `G₀ / ν`.
* `ψ θ ζ`: score of the parameters `θ` at the point `ζ`; on that ball it is bounded and Lipschitz in `θ` with
  constant `Λ`.
* `E` is a separable inner product space, for example `ℝᵐ`. -/
theorem constant_step_nonconvex (K b : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) {Z : Type u} {E : Type v} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (P : Measure Z) [IsProbabilityMeasure P]
    (g : Z → E → E) (H : Z → E → E →L[ℝ] E) (β βm η ν G₀ Λ A₀ : ℝ) (hβ : 0 ≤ β) (hβm : 0 ≤ βm) (hν : βm < ν) (hη : 0 < η)
    (hG : 0 ≤ G₀) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A₀) (hstep : η * (ν + β) ≤ 1)
    (hH : ∀ z θ, ‖θ‖ ≤ G₀ / ν → HasFDerivWithinAt (g z) (H z θ) {θ | ‖θ‖ ≤ G₀ / ν} θ)
    (hsym : ∀ z θ, ‖θ‖ ≤ G₀ / ν → ∀ v w, ⟪H z θ v, w⟫ = ⟪v, H z θ w⟫)
    (hlo : ∀ z θ, ‖θ‖ ≤ G₀ / ν → ∀ v, -βm * ‖v‖ ^ 2 ≤ ⟪H z θ v, v⟫)
    (hhi : ∀ z θ, ‖θ‖ ≤ G₀ / ν → ∀ v, ⟪H z θ v, v⟫ ≤ β * ‖v‖ ^ 2)
    (hgG : ∀ z θ, ‖θ‖ ≤ G₀ / ν → ‖g z θ‖ ≤ G₀) (hgm : Measurable fun q : Z × E => g q.1 q.2)
    (ψ : E → Z → ℝ) (hψm : Measurable fun q : E × Z => ψ q.1 q.2)
    (hψb : ∀ θ, ‖θ‖ ≤ G₀ / ν → ∀ ζ, |ψ θ ζ| ≤ A₀)
    (hψl : ∀ θ θ', ‖θ‖ ≤ G₀ / ν → ‖θ'‖ ≤ G₀ / ν → ∀ ζ, |ψ θ ζ - ψ θ' ζ| ≤ Λ * ‖θ - θ'‖)
    (T : ℕ) (θ₀ : Fin K → E) (hθ₀ : ∀ k, ‖θ₀ k‖ ≤ G₀ / ν) (batch : Fin K → ℕ → Finset (Fin K × Fin b))
    (houtside : ∀ k t, ∀ p ∈ batch k t, p.1 ≠ k)
    -- the trained parameters
    (θ : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → ℕ → E)
    (hθ0 : ∀ x k M, θ x k M 0 = θ₀ k)
    (hθ1 : ∀ x k M t, θ x k M (t + 1) = θ x k M t
      - η • (((batch k t).card : ℝ)⁻¹ • ∑ i ∈ batch k t \ M, g (x i) (θ x k M t) + ν • θ x k M t))
    -- centred held-out scores
    (J : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ)
    (hJ : ∀ x p, J x p = ψ (θ x p.1 ∅ T) (x p) - ∫ ζ, ψ (θ x p.1 ∅ T) ζ ∂P) :
    |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else
        ∫ x, J x p * J x q ∂(Measure.pi fun _ : Fin K × Fin b => P)) / ((K : ℝ) * b)|
      ≤ 4 * K / ((K : ℝ) * b) * (Λ * G₀ / (ν - βm)) ^ 2 := by
  have hν0 : 0 < ν := lt_of_le_of_lt hβm hν
  have hgap : 0 < ν - βm := by linarith
  have hην : η * ν ≤ 1 := by nlinarith [mul_nonneg hη.le hβ]
  have hsub : ∀ k t (M : Finset (Fin K × Fin b)), (batch k t \ M).card ≤ (batch k t).card := fun k t M =>
    Finset.card_le_card Finset.sdiff_subset
  have hball : Convex ℝ {θ : E | ‖θ‖ ≤ G₀ / ν} := by
    have e : {θ : E | ‖θ‖ ≤ G₀ / ν} = Metric.closedBall 0 (G₀ / ν) := by ext θ; simp
    rw [e]; exact convex_closedBall _ _
  have h := (constant_step K b hK hb P T θ₀ batch houtside (sgdStep η ν g batch) sgdStep_reads (measurable_sgdStep hgm)
    ψ hψm {θ | ‖θ‖ ≤ G₀ / ν} (1 - η * (ν - βm)) η G₀ Λ A₀ (by nlinarith [mul_nonneg hη.le hβ, mul_nonneg hη.le hβm])
    (by nlinarith [mul_pos hη hgap]) hη.le hG hΛ hA hθ₀
    (fun k t _ x M _ θ hθ => sgdStep_maps hη.le hν0 hην hG hgG k t (hsub k t M) x hθ)
    (fun k t _ x M _ θ hθ θ' hθ' => by
      rw [dist_eq_norm, dist_eq_norm]
      exact sgdStep_contracts hη.le hβ hβm hstep hball (fun z θ hθ => hH z θ hθ) (fun z θ hθ => hsym z θ hθ)
        (fun z θ hθ => hlo z θ hθ) (fun z θ hθ => hhi z θ hθ) k t (hsub k t M) x hθ hθ')
    (fun k t _ x j hj θ hθ => sgdStep_mask hη.le hgG k t x hj hθ)
    (fun θ hθ => hψb θ hθ) (fun θ hθ θ' hθ' ζ => by rw [dist_eq_norm]; exact hψl θ θ' hθ hθ' ζ)
    θ hθ0 hθ1 J hJ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1
  have e : Λ * η * G₀ / (1 - (1 - η * (ν - βm))) = Λ * G₀ / (ν - βm) := by
    rw [sub_sub_cancel]; field_simp
  rwa [e] at h

end Freeze
