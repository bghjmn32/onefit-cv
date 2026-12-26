import Freeze.ConvexStep
import Freeze.SgdSteps
/-! # The example with convex losses and a ridge penalty, written out -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze
universe u v

/-- A gradient step on convex losses with `β`-Lipschitz gradients contracts distances by the factor `1 - η ν`, also with
some gradient terms removed. -/
theorem sgdStep_contracts_convex {Z : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K b : ℕ} {f : Z → E → ℝ} {g : Z → E → E} {β η ν : ℝ} {batch : Fin K → ℕ → Finset (Pt K b)}
    (hβ : 0 < β) (hη : 0 ≤ η) (hην : η * ν < 1) (hstep : η / (1 - η * ν) ≤ 2 / β)
    (hconv : ∀ z, ConvexOn ℝ Set.univ (f z)) (hgrad : ∀ z θ, HasGradientAt (f z) (g z θ) θ)
    (hlip : ∀ z θ θ', ‖g z θ - g z θ'‖ ≤ β * ‖θ - θ'‖) (k : Fin K) (t : ℕ) {S : Finset (Pt K b)}
    (hS : S.card ≤ (batch k t).card) (x : Pt K b → Z) (θ θ' : E) :
    ‖sgdStep η ν g batch k t S x θ - sgdStep η ν g batch k t S x θ'‖ ≤ (1 - η * ν) * ‖θ - θ'‖ := by
  have hstep' : η * β ≤ 2 * (1 - η * ν) := by rwa [div_le_div_iff₀ (by linarith) hβ] at hstep
  rw [sgdStep_eq, sgdStep_eq]
  have hh := cocoercive_mean (fun i => g (x i)) (fun i => cocoercive hβ (hconv (x i)) (hgrad (x i)) (hlip (x i))) S hS
  exact ridge_contracts hη hην hstep' hh (fun a c => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hh a c)) hβ) θ θ'

/-- **Mini-batch gradient descent on convex smooth losses with a ridge penalty, written out.** For every batch size,
every step size `η` with `η ν < 1` and `η / (1 - η ν) ≤ 2 / β`, every number of steps and every sample size,
`|C_n| ≤ (4 K / n) (Λ G₀ / ν)²`.

* `f z`: training loss of the example `z` as a function of the parameters; it is convex, its gradient `g z` is
  Lipschitz with constant `β`, and the gradient has norm at most `G₀` on the ball of radius `G₀ / ν`.
* `θ x k M t`: parameters of fold `k` after `t` steps of
  `θ ← θ - η (|batch|⁻¹ ∑_{i ∈ batch, i ∉ M} g (x i) θ + ν θ)`; masking the examples of `M` removes their gradient
  terms and keeps the denominators and the number of steps.
* `batch`, `θ₀`: fixed before the data are seen; the starting values lie in the ball of radius `G₀ / ν`.
* `ψ θ ζ`: score of the parameters `θ` at the point `ζ`; on that ball it is bounded and Lipschitz in `θ` with
  constant `Λ`.
* `E` is a separable Hilbert space, for example `ℝᵐ`. -/
theorem constant_step_ridge (K b : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) {Z : Type u} {E : Type v} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (P : Measure Z) [IsProbabilityMeasure P]
    (f : Z → E → ℝ) (g : Z → E → E) (β η ν G₀ Λ A₀ : ℝ) (hβ : 0 < β) (hη : 0 < η) (hν : 0 < ν) (hG : 0 ≤ G₀)
    (hΛ : 0 ≤ Λ) (hA : 0 ≤ A₀) (hην : η * ν < 1) (hstep : η / (1 - η * ν) ≤ 2 / β)
    (hconv : ∀ z, ConvexOn ℝ Set.univ (f z)) (hgrad : ∀ z θ, HasGradientAt (f z) (g z θ) θ)
    (hlip : ∀ z θ θ', ‖g z θ - g z θ'‖ ≤ β * ‖θ - θ'‖) (hgG : ∀ z θ, ‖θ‖ ≤ G₀ / ν → ‖g z θ‖ ≤ G₀)
    (hgm : Measurable fun q : Z × E => g q.1 q.2)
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
      ≤ 4 * K / ((K : ℝ) * b) * (Λ * G₀ / ν) ^ 2 := by
  have hsub : ∀ k t (M : Finset (Fin K × Fin b)), (batch k t \ M).card ≤ (batch k t).card := fun k t M =>
    Finset.card_le_card Finset.sdiff_subset
  have h := (constant_step K b hK hb P T θ₀ batch houtside (sgdStep η ν g batch) sgdStep_reads (measurable_sgdStep hgm)
    ψ hψm {θ | ‖θ‖ ≤ G₀ / ν} (1 - η * ν) η G₀ Λ A₀ (by linarith) (by nlinarith) hη.le hG hΛ hA hθ₀
    (fun k t _ x M _ θ hθ => sgdStep_maps hη.le hν hην.le hG hgG k t (hsub k t M) x hθ)
    (fun k t _ x M _ θ _ θ' _ => by
      rw [dist_eq_norm, dist_eq_norm]
      exact sgdStep_contracts_convex hβ hη.le hην hstep hconv hgrad hlip k t (hsub k t M) x θ θ')
    (fun k t _ x j hj θ hθ => sgdStep_mask hη.le hgG k t x hj hθ)
    (fun θ hθ => hψb θ hθ) (fun θ hθ θ' hθ' ζ => by rw [dist_eq_norm]; exact hψl θ θ' hθ hθ' ζ)
    θ hθ0 hθ1 J hJ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1
  have e : Λ * η * G₀ / (1 - (1 - η * ν)) = Λ * G₀ / ν := by
    rw [sub_sub_cancel]; field_simp
  rwa [e] at h

end Freeze
