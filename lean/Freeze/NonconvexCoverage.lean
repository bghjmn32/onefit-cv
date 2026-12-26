import Freeze.SgdSteps
import Freeze.ConstantStepCoverage
/-! # Coverage of the standard interval for nonconvex losses with a ridge penalty, written out -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze
universe u v

/-- **Coverage of the standard interval for mini-batch gradient descent on nonconvex smooth losses with a ridge
penalty that exceeds the negative curvature, written out.** With batches of at most `B` points and a fixed step size, for every number of steps `T` and every sample
size `n = K b`, the standard interval covers the average risk of the `K` trained models with error at most
`C n^{-1/2} (1 + K B log (e n) / (η (ν - βm)))`, at every level.

* `g z`, `H z θ`: gradient and Hessian, with respect to the parameters, of the training loss of the example `z`. On the
  ball of radius `G₀ / ν` the gradient has norm at most `G₀` and the Hessian is symmetric with eigenvalues in
  `[-βm, β]`.
* `η`, `ν`: step size and ridge penalty, `0 ≤ βm < ν`, `0 ≤ β` and `η (ν + β) ≤ 1`.
* `θ x k t`: parameters of fold `k` after `t` steps of `θ ← θ - η (|batch|⁻¹ ∑_{i ∈ batch} g (x i) θ + ν θ)`.
* `batch`, `θ₀`: fixed before the data are seen; the starting values lie in the ball of radius `G₀ / ν`.
* `ψ θ ζ`: score of the parameters `θ` at the point `ζ`; on that ball it is bounded by `A₀`, Lipschitz in `θ` with
  constant `Λ`, and its variance at a new point is at least `c₀`.
* `V`: average of the within-fold sample variances.
* `C` depends on `K`, `A₀`, `c₀` and on the bound `D₁` for `2 Λ G₀ / ν` only. -/
theorem constant_step_nonconvex_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ D₁ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (P : Measure Z) [IsProbabilityMeasure P]
      (b : ℕ), 2 ≤ b →
    ∀ (g : Z → E → E) (H : Z → E → E →L[ℝ] E) (β βm η ν G₀ Λ : ℝ), 0 ≤ β → 0 ≤ βm → βm < ν → 0 < η → 0 ≤ Λ →
      η * (ν + β) ≤ 1 → 2 * Λ * G₀ / ν ≤ D₁ →
      -- the losses
      (∀ z θ, ‖θ‖ ≤ G₀ / ν → HasFDerivWithinAt (g z) (H z θ) {θ | ‖θ‖ ≤ G₀ / ν} θ) →
      (∀ z θ, ‖θ‖ ≤ G₀ / ν → ∀ v w, ⟪H z θ v, w⟫ = ⟪v, H z θ w⟫) →
      (∀ z θ, ‖θ‖ ≤ G₀ / ν → ∀ v, -βm * ‖v‖ ^ 2 ≤ ⟪H z θ v, v⟫) →
      (∀ z θ, ‖θ‖ ≤ G₀ / ν → ∀ v, ⟪H z θ v, v⟫ ≤ β * ‖v‖ ^ 2) → (∀ z θ, ‖θ‖ ≤ G₀ / ν → ‖g z θ‖ ≤ G₀) →
      (Measurable fun q : Z × E => g q.1 q.2) →
    -- the score
    ∀ (ψ : E → Z → ℝ), (Measurable fun q : E × Z => ψ q.1 q.2) → (∀ θ, ‖θ‖ ≤ G₀ / ν → ∀ ζ, |ψ θ ζ| ≤ A₀) →
      (∀ θ θ', ‖θ‖ ≤ G₀ / ν → ‖θ'‖ ≤ G₀ / ν → ∀ ζ, |ψ θ ζ - ψ θ' ζ| ≤ Λ * ‖θ - θ'‖) →
      (∀ θ, ‖θ‖ ≤ G₀ / ν → c₀ ≤ ∫ ζ, (ψ θ ζ - ∫ ζ', ψ θ ζ' ∂P) ^ 2 ∂P) →
    -- starting values and batches
    ∀ (T : ℕ) (θ₀ : Fin K → E) (batch : Fin K → ℕ → Finset (Fin K × Fin b)) (B : ℕ), (∀ k, ‖θ₀ k‖ ≤ G₀ / ν) →
      (∀ k t, ∀ p ∈ batch k t, p.1 ≠ k) → 1 ≤ B → (∀ k, ∀ t < T, (batch k t).card ≤ B) →
    -- the trained parameters
    ∀ θ : (Fin K × Fin b → Z) → Fin K → ℕ → E, (∀ x k, θ x k 0 = θ₀ k) →
      (∀ x k t, θ x k (t + 1) = θ x k t
        - η • (((batch k t).card : ℝ)⁻¹ • ∑ i ∈ batch k t, g (x i) (θ x k t) + ν • θ x k t)) →
    -- the cross-validation estimate, its target, the average of the within-fold sample variances
    ∀ Rhat Rbar V : (Fin K × Fin b → Z) → ℝ,
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, ψ (θ x p.1 T) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, ψ (θ x k T) ζ ∂P) / K) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (ψ (θ x k T) (x (k, i))
        - (∑ u : Fin b, ψ (θ x k T) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real
          {x | Rbar x ∈ Set.Icc (Rhat x - z * √(V x / ((K : ℝ) * b))) (Rhat x + z * √(V x / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C / √((K : ℝ) * b) * (1 + K * B * Real.log (Real.exp 1 * ((K : ℝ) * b)) / (η * (ν - βm))) := by
  obtain ⟨C, hC0, hC⟩ := constant_step_coverage.{u, v} K hK A₀ c₀ D₁ hc
  refine ⟨C, hC0, ?_⟩
  intro Z _ E _ _ _ _ _ P _ b hb g H β βm η ν G₀ Λ hβ hβm hνm hη hΛ hstep hD hH hsym hlo hhi hgG hgm ψ hψm hψb hψl hvar
    T θ₀ batch B hθ₀ hout hB1 hB θ hθ0 hθ1 Rhat Rbar V eR eT eV z α hz hα
  have hν : 0 < ν := lt_of_le_of_lt hβm hνm
  have hgap : 0 < ν - βm := by linarith
  have hην : η * ν ≤ 1 := by nlinarith [mul_nonneg hη.le hβ]
  have hball : Convex ℝ {θ : E | ‖θ‖ ≤ G₀ / ν} := by
    have e : {θ : E | ‖θ‖ ≤ G₀ / ν} = Metric.closedBall 0 (G₀ / ν) := by ext θ; simp
    rw [e]; exact convex_closedBall _ _
  have hG : 0 ≤ G₀ := by
    have h1 : 0 ≤ G₀ / ν := (norm_nonneg _).trans (hθ₀ ⟨0, by omega⟩)
    have h2 := mul_nonneg h1 hν.le
    rwa [div_mul_cancel₀ _ hν.ne'] at h2
  have h := hC Z E P b hb T θ₀ batch (sgdStep η ν g batch) ψ hout sgdStep_reads (measurable_sgdStep hgm) hψm
    {θ | ‖θ‖ ≤ G₀ / ν} (1 - η * (ν - βm)) Λ (2 * (G₀ / ν)) B
    (by nlinarith [mul_nonneg hη.le hβ, mul_nonneg hη.le hβm]) (by nlinarith [mul_pos hη hgap]) hΛ
    (le_trans (le_of_eq (by ring)) hD) hB1 hθ₀
    (fun k t _ x θ hθ => sgdStep_maps hη.le hν hην hG hgG k t le_rfl x hθ)
    (fun k t _ x θ hθ θ' hθ' => by
      rw [dist_eq_norm, dist_eq_norm]
      exact sgdStep_contracts hη.le hβ hβm hstep hball (fun z θ hθ => hH z θ hθ) (fun z θ hθ => hsym z θ hθ)
        (fun z θ hθ => hlo z θ hθ) (fun z θ hθ => hhi z θ hθ) k t le_rfl x hθ hθ')
    (fun θ hθ θ' hθ' => by
      rw [dist_eq_norm]
      have h1 : ‖θ‖ ≤ G₀ / ν := hθ
      have h2 : ‖θ'‖ ≤ G₀ / ν := hθ'
      exact (norm_sub_le _ _).trans (by linarith))
    hB (fun θ hθ => hψb θ hθ) (fun θ hθ θ' hθ' ζ => by rw [dist_eq_norm]; exact hψl θ θ' hθ hθ' ζ) (fun θ hθ => hvar θ hθ)
    θ hθ0 hθ1 Rhat Rbar V eR eT eV z α hz hα
  rwa [sub_sub_cancel] at h

end Freeze
