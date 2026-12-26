import PriceLean.HeadlineTable
import PriceLean.NoSeed
/-! # Headline: no seed, any fold size, one law of the loss table and a range of omitted covariances

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace PriceOfTable

/-- **One learner without randomness, one law of the loss table, and every omitted covariance strictly between `-D₀` and `D₀`.** For all numbers
`K ≥ 2` of folds and `b ≥ 1` of rows in a fold, every `c₁ < 1` and `D₀ > 0` there are a space of rows, a learner without randomness, symmetric in
its training rows, and laws `P c` of a row, one for every `c` with `|c| ≤ c₁`, with the following properties. `e x p` is the loss at the row `p`
of the model that is trained without the fold of `p`, `risk P x k` the risk of the model of fold `k` and `J` the loss minus this risk. The loss
table has the same law `T` for all `c`. Every `J p` has the second moment `D₀` for all `c`. The omitted covariance, the sum of the covariances of
`J` over pairs of rows in different folds divided by `K b`, is `c D₀`, and the true variance `K b E(Rhat - Rbar)²` is `(1 + c) D₀`. So the true
variance can be any number above `0` and below `2 D₀`, and everything that is computed from the loss table and independent randomness has the same
law for all of them. For `K = 2` these are all possible values but for the two ends. For `K ≥ 3` the omitted covariance can also be greater than
`D₀`, and those values are not covered here; `same_table_any_covariance` covers them for fits that share a seed. In the library:
`NoSeed.table_law`, `NoSeed.moments`, `NoSeed.params`. -/
theorem same_table_no_seed (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (c₁ D₀ : ℝ) (hc₁ : c₁ < 1) (hD₀ : 0 < D₀) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (loss : Multiset Z → Z → ℝ) (T : Measure (Fin K × Fin b → ℝ)) (P : ℝ → Measure Z),
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rhat : (Fin K × Fin b → Z) → ℝ)
      (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) →
      (∀ x, Rhat x = (∑ p, e x p) / (K * b)) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
    Measurable e ∧ ∀ c, |c| ≤ c₁ →
      IsProbabilityMeasure (P c) ∧ (Measure.pi fun _ => P c).map e = T ∧
      (∀ (x : Fin K × Fin b → Z) (k : Fin K), Integrable (fun z => loss ((univ.filter fun q => q.1 ≠ k).val.map x) z) (P c)) ∧
      (∀ p, MemLp (fun x => e x p) 2 (Measure.pi fun _ => P c)) ∧ (∀ p, MemLp (fun x => J (P c) x p) 2 (Measure.pi fun _ => P c)) ∧
      (∀ p, ∫ x, J (P c) x p ^ 2 ∂(Measure.pi fun _ => P c) = D₀) ∧
      (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J (P c) x p * J (P c) x q ∂(Measure.pi fun _ => P c)) / (K * b) = c * D₀ ∧
      K * b * ∫ x, (Rhat x - Rbar (P c) x) ^ 2 ∂(Measure.pi fun _ => P c) = (1 + c) * D₀ := by
  have hL : 1 ≤ (K - 1) * b := Nat.mul_pos (by omega) hb
  have hKb : (0 : ℝ) < (K : ℝ) * b := by exact_mod_cast Nat.mul_pos (by omega : 0 < K) hb
  obtain ⟨n, a, ρ, hn, hLn, hD, hC⟩ := NoSeed.params hL hc₁ hD₀
  obtain ⟨pad, hpad⟩ := NoSeed.exists_pad hLn
  obtain ⟨α, _, hα⟩ := NoSeed.exists_fair hn
  have Hβ : ∀ c, ∃ β : Measure Bool, IsProbabilityMeasure β ∧
      (|c| ≤ c₁ → ((K - 1) * b : ℕ) * (2 * (a ^ 2 * ρ ^ 2 * (1 - ((K - 1) * b : ℕ) / n)) * ∫ g, sg g ∂β) = c * D₀) := fun c => by
    by_cases hc : |c| ≤ c₁
    · obtain ⟨r, h1, h2⟩ := hC c hc
      obtain ⟨β, h3, h4⟩ := NoSeed.exists_coin h1
      exact ⟨β, h3, fun _ => by rw [h4]; exact h2⟩
    · exact ⟨.dirac true, inferInstance, fun h => absurd h hc⟩
  choose β hβ hβC using Hβ
  let ℓ := NoSeed.rule a ρ pad
  let P : ℝ → Measure (NoSeed.Row n) := fun c => NoSeed.rowLaw (Option (Fin n)) (α.prod (β c))
  refine ⟨NoSeed.Row n, inferInstance, ℓ, (sampleLaw K b (NoSeed.rowLaw (Option (Fin n)) (α.prod (.dirac true)))).map (lossTable ℓ), P,
    fun e risk J Rhat' Rbar' he hrisk hJ hRhat hRbar => ?_⟩
  obtain rfl : e = lossTable ℓ := funext fun x => funext fun p => he x p
  obtain rfl : risk = fun P x k => foldRisk ℓ P x k := funext fun P => funext fun x => funext fun k => hrisk P x k
  obtain rfl : J = fun P x p => resid ℓ P x p := funext fun P => funext fun x => funext fun p => hJ P x p
  obtain rfl : Rhat' = fun x => Rhat (lossTable ℓ x) := funext fun x => hRhat x
  obtain rfl : Rbar' = fun P x => Rbar ℓ P x := funext fun P => funext fun x => hRbar P x
  have me : Measurable (lossTable (K := K) (b := b) ℓ) := Measurable.of_eval fun p => by
    simp only [ℓ, NoSeed.lossTable_form]; exact NoSeed.measurable_form _
  refine ⟨me, fun c hc => ?_⟩
  have se : ∀ p, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b (P c)) := fun p => by
    simp only [ℓ, NoSeed.lossTable_form]; exact NoSeed.memLp_form _ _
  obtain ⟨m1, m2⟩ := NoSeed.moments (a := a) (ρ := ρ) hpad hα (β c) hn
  have D1 : ∀ p : Pt K b, ∫ x, resid ℓ (P c) x p ^ 2 ∂sampleLaw K b (P c) = D₀ := fun p => (m1 p).trans hD
  have hD' : Dn K b ℓ (P c) = D₀ := by
    unfold Dn
    simp only [D1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hC' : Cn K b ℓ (P c) = c * D₀ := by
    have off : ∀ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else ∫ x, resid ℓ (P c) x p * resid ℓ (P c) x q ∂sampleLaw K b (P c)) = c * D₀ :=
      fun p => by
        rw [Finset.sum_congr rfl fun q _ => show _ = if p.1 = q.1 then 0 else 2 * (a ^ 2 * ρ ^ 2 * (1 - ((K - 1) * b : ℕ) / n)) * ∫ g, sg g ∂β c by
          split_ifs with h
          · rfl
          · exact m2 p q h]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, ← hβC c hc, ← card_outFold p.1]
        congr 3
        ext q
        simp only [outFold, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_comm
    unfold Cn
    simp only [off, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  refine ⟨inferInstance, NoSeed.table_law hpad α (β c) (.dirac true), fun x k => (NoSeed.rule_new a ρ pad hα (β c) x k).1, se, fun p => ?_, D1,
    ?_, ?_⟩
  · show MemLp (fun x => resid ℓ (P c) x p) 2 _
    simp only [ℓ, P, NoSeed.resid_form a ρ pad hα (β c)]; exact NoSeed.memLp_form _ _
  · rw [← hC']; unfold Cn sampleLaw; rw [sum_ne_eq]
  · have V := mse_eq (P := P c) (by omega) hb me se
    refine (congrArg (fun t => (K : ℝ) * b * t) V).trans ?_
    rw [hD', hC', mul_div_cancel₀ _ hKb.ne']; ring

end PriceOfTable
