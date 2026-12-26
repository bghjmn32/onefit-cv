import PriceLean.HeadlineTable
import PriceLean.NoisyPair
/-! # Headline: without another fit, every nonnegative variance estimate has to be widened by `1 + μ`

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace PriceOfTable

/-- **Without another fit every variance estimate has to be widened by `1 + μ`.** The statement of `table_estimate_must_widen` without the
upper bound on the estimate. `K ≥ 2` folds of `b ≥ 1` rows; `μ` is the greatest of the numbers `k C((K-2)b, k-1) / C((K-1)b-1, k-1)`,
`1 ≤ k ≤ (K-1)b`. For all `η > 0` there are a space of rows and a learner without randomness, symmetric in its training rows, such that for
every `D₀ > 0` there are two laws `P₀` and `P₁` of a row with the following properties. `e x p` is the loss at the row `p` of the model that is
trained without the fold of `p`, `risk P x k` the risk of the model of fold `k`, `J` the loss minus this risk, `D` the mean of `J²` and `C` the
sum of the covariances of `J` over pairs of rows in different folds, divided by `K b`. All of these are square integrable (integrable for the
risks); `D = D₀` for both laws; `C = 0` for `P₀`, so that the true variance `K b E(Rhat - Rbar)²` is `D₀` there. Every event of the loss table
has almost the same probability under both laws: the ratio is at most `1 + η` in both directions. Let `V ≥ 0` be any measurable variance
estimate that reads the loss table and an independent random number. If `V` is not too small in the mean for `P₁`, then its mean for `P₀` is
at least `(1 + μ - η) D₀`; the premise contains that the mean for `P₁` is finite. For `b ≥ 2` the within-fold estimate times `1 + μ` is never
too small in the mean (`widened_estimate_never_short`), so `1 + μ` is the smallest factor. In the library: `ratio_pair`, `noisy_close`,
`mean_transfer`. -/
theorem nonneg_estimate_must_widen (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (η : ℝ) (hη : 0 < η) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (loss : Multiset Z → Z → ℝ),
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rhat : (Fin K × Fin b → Z) → ℝ)
      (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ) (D C : Measure Z → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) →
      (∀ x, Rhat x = (∑ p, e x p) / (K * b)) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
      (∀ P, D P = (∑ p, ∫ x, J P x p ^ 2 ∂Measure.pi fun _ => P) / (K * b)) →
      (∀ P, C P = (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J P x p * J P x q ∂Measure.pi fun _ => P) / (K * b)) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ P, P = P₀ ∨ P = P₁ →
        (∀ x k, Integrable (fun z => loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z) P) ∧
        (∀ p, MemLp (fun x => e x p) 2 (Measure.pi fun _ => P)) ∧ (∀ p, MemLp (fun x => J P x p) 2 (Measure.pi fun _ => P)) ∧
        (∀ k, Integrable (fun x => risk P x k) (Measure.pi fun _ => P)) ∧ Measurable (Rbar P) ∧ D P = D₀) ∧
      C P₀ = 0 ∧ K * b * ∫ x, (Rhat x - Rbar P₀ x) ^ 2 ∂(Measure.pi fun _ => P₀) = D₀ ∧
      (∀ S, MeasurableSet S →
        ((Measure.pi fun _ => P₁).map e).real S ≤ (1 + η) * ((Measure.pi fun _ => P₀).map e).real S ∧
        ((Measure.pi fun _ => P₀).map e).real S ≤ (1 + η) * ((Measure.pi fun _ => P₁).map e).real S) ∧
      ∀ (𝒰 : Type*) [MeasurableSpace 𝒰] (ρ : Measure 𝒰) [IsProbabilityMeasure ρ] (V : (Fin K × Fin b → ℝ) × 𝒰 → ℝ),
        Measurable V → (∀ t, 0 ≤ V t) →
        K * b * ∫ x, (Rhat x - Rbar P₁ x) ^ 2 ∂(Measure.pi fun _ => P₁) ≤ ∫ q, V (e q.1, q.2) ∂(Measure.pi fun _ => P₁).prod ρ →
        (1 + μ - η) * D₀ ≤ ∫ q, V (e q.1, q.2) ∂(Measure.pi fun _ => P₀).prod ρ := by
  obtain rfl := eq_mu hK hb hμ
  obtain ⟨Z, mZ, ℓ, ε, hℓ, hε, hεη, H⟩ := ratio_pair hK hb hη
  refine ⟨Z, mZ, ℓ, fun e risk J Rhat' Rbar' D C he hrisk hJ hRhat hRbar hD hC => ?_⟩
  obtain rfl : e = lossTable ℓ := funext fun x => funext fun p => he x p
  obtain rfl : risk = fun P x k => foldRisk ℓ P x k := funext fun P => funext fun x => funext fun k => hrisk P x k
  obtain rfl : J = fun P x p => resid ℓ P x p := funext fun P => funext fun x => funext fun p => hJ P x p
  obtain rfl : Rhat' = fun x => Rhat (lossTable ℓ x) := funext fun x => hRhat x
  obtain rfl : Rbar' = fun P x => Rbar ℓ P x := funext fun P => funext fun x => hRbar P x
  obtain rfl : D = fun P => Dn K b ℓ P := funext fun P => hD P
  obtain rfl : C = fun P => Cn K b ℓ P := funext fun P => (hC P).trans (by unfold Cn sampleLaw; rw [sum_ne_eq])
  refine ⟨hℓ, fun D₀ hD₀ => ?_⟩
  obtain ⟨P₀, P₁, p0, p1, r0, r1, d0, d1, c0, hc, hT⟩ := H D₀ hD₀
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) hb
    exact_mod_cast this
  have mse : ∀ (P : Measure Z) [IsProbabilityMeasure P], Regular K b ℓ P →
      K * b * ∫ x, (Rhat (lossTable ℓ x) - Rbar ℓ P x) ^ 2 ∂(Measure.pi fun _ => P) = Dn K b ℓ P + Cn K b ℓ P := fun P _ r =>
    (congrArg (fun t => (K : ℝ) * b * t) (mse_eq (P := P) (by omega) hb hℓ r.loss)).trans (mul_div_cancel₀ _ hn.ne')
  refine ⟨P₀, P₁, p0, p1, ?_, c0, (mse P₀ r0).trans (by rw [d0, c0, add_zero]), fun S hS => ?_, fun 𝒰 _ ρ _ V hV h0 hle => ?_⟩
  · rintro P (rfl | rfl)
    · exact ⟨r0.newLoss, r0.loss, r0.resid, r0.risk, r0.target, d0⟩
    · exact ⟨r1.newLoss, r1.loss, r1.resid, r1.risk, r1.target, d1⟩
  · exact ⟨(hT S hS).1.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg),
      (hT S hS).2.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)⟩
  · have h1 := mean_transfer (ρ := ρ) hℓ hV h0 (by linarith : 0 ≤ 1 + ε) (fun S hS => (hT S hS).1) fun S hS => (hT S hS).2
    have h2 := (mse P₁ r1).symm.le.trans (hle.trans h1)
    rw [d1] at h2
    refine le_of_mul_le_mul_left (le_trans ?_ h2) (by linarith : 0 < 1 + ε)
    linarith

end PriceOfTable
