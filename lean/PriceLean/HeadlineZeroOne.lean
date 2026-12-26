import PriceLean.HeadlineTable
import PriceLean.ZeroOne
/-! # Headline: zero-one losses, any fold size, no randomness, one law of the loss table and two omitted covariances

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace PriceOfTable

/-- **Two populations with one law of the table of zero-one losses and different omitted covariances.** For all numbers `K ≥ 2` of folds and
`b ≥ 1` of rows in a fold there are a finite space of rows, a learner without randomness, symmetric in its training rows, whose losses are `0` or
`1`, and two laws `P₀` and `P₁` of a row with the following properties. `e x p` is the loss at the row `p` of the model that is trained without
the fold of `p`, `risk P x k` the risk of the model of fold `k`, `J` the loss minus this risk, `D` the mean of `J²` and `C` the sum of the
covariances of `J` over pairs of rows in different folds, divided by `K b`. The loss tables of `P₀` and `P₁` have exactly the same law, and `D` is
the same and at most `1 / 4`. But `C`, and with it the true variance `K b E(Rhat - Rbar)²`, is greater for `P₁` by at least `(K - 1) / (22 K²)`,
whatever the fold size `b` is. In the library: `ZeroOne.table_law`, `ZeroOne.gap`, `ZeroOne.card_pattern`, `ZeroOne.zero_one_pair`. -/
theorem zero_one_same_table (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∃ (Z : Type) (_ : Finite Z) (_ : MeasurableSpace Z) (_ : DiscreteMeasurableSpace Z) (loss : Multiset Z → Z → ℝ) (P₀ P₁ : Measure Z),
    IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ (∀ S z, loss S z = 0 ∨ loss S z = 1) ∧
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rhat : (Fin K × Fin b → Z) → ℝ)
      (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ) (D C : Measure Z → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) →
      (∀ x, Rhat x = (∑ p, e x p) / (K * b)) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
      (∀ P, D P = (∑ p, ∫ x, J P x p ^ 2 ∂Measure.pi fun _ => P) / (K * b)) →
      (∀ P, C P = (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J P x p * J P x q ∂Measure.pi fun _ => P) / (K * b)) →
    Measurable e ∧ (Measure.pi fun _ => P₀).map e = (Measure.pi fun _ => P₁).map e ∧ D P₀ = D P₁ ∧ D P₀ ≤ 1 / 4 ∧
      C P₀ + (K - 1) / (22 * K ^ 2) ≤ C P₁ ∧
      K * b * ∫ x, (Rhat x - Rbar P₀ x) ^ 2 ∂(Measure.pi fun _ => P₀) + (K - 1) / (22 * K ^ 2)
        ≤ K * b * ∫ x, (Rhat x - Rbar P₁ x) ^ 2 ∂(Measure.pi fun _ => P₁) := by
  have : NeZero (K * b) := ⟨(Nat.mul_pos (by omega) hb).ne'⟩
  let ℓ := ZeroOne.rule (K * b)
  let P := ZeroOne.pop (K * b)
  refine ⟨ZeroOne.Row (K * b), inferInstance, inferInstance, inferInstance, ℓ, P false, P true, inferInstance, inferInstance,
    ZeroOne.rule_zero_one, fun e risk J Rhat' Rbar' D C he hrisk hJ hRhat hRbar hD hC => ?_⟩
  obtain rfl : e = lossTable ℓ := funext fun x => funext fun p => he x p
  obtain rfl : risk = fun P x k => foldRisk ℓ P x k := funext fun P => funext fun x => funext fun k => hrisk P x k
  obtain rfl : J = fun P x p => resid ℓ P x p := funext fun P => funext fun x => funext fun p => hJ P x p
  obtain rfl : Rhat' = fun x => Rhat (lossTable ℓ x) := funext fun x => hRhat x
  obtain rfl : Rbar' = fun P x => Rbar ℓ P x := funext fun P => funext fun x => hRbar P x
  obtain rfl : D = fun P => Dn K b ℓ P := funext fun P => hD P
  obtain rfl : C = fun P => Cn K b ℓ P := funext fun P => (hC P).trans (by unfold Cn sampleLaw; rw [sum_ne_eq])
  obtain ⟨d, d', c⟩ := ZeroOne.zero_one_pair (K := K) (b := b) (n := K * b) hK hb
  have c' := (add_le_add_right (ZeroOne.size_le hK hb) _).trans c
  have hn : (0 : ℝ) < (K : ℝ) * b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (K * b))
  have V : ∀ m, (K : ℝ) * b * ∫ x, (Rhat (lossTable ℓ x) - Rbar ℓ (P m) x) ^ 2 ∂sampleLaw K b (P m) = Dn K b ℓ (P m) + Cn K b ℓ (P m) :=
    fun m => by rw [mse_eq (by omega) hb .of_discrete fun p => .of_discrete, mul_div_cancel₀ _ hn.ne']
  exact ⟨.of_discrete, ZeroOne.table_law, d, d', c', ((add_le_add_left (V false).le _).trans (by linarith)).trans (V true).ge⟩

end PriceOfTable
