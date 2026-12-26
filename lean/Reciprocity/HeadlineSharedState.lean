import Reciprocity.RowList
import Reciprocity.HeadlineRowSplit
import Reciprocity.HeadlineRowRefit
/-! # Headline: one random state for all fits

The two statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

/-- **Any second split of the rows, with one random state for all fits.** `loss u l z` is the loss at the row `z` of the model that is
trained on the list of rows `l` with the random state `u`. The same `u` is used in every fit, and the model may use it to draw places in
the list: bootstrap draws, minibatches, orders of presentation. The one symmetry that is assumed is `hsym`: a permutation of the training
list can be undone by a change of `u` that preserves its law, as when `u` draws the places uniformly. (A learner that is symmetric in its
rows satisfies this with `φ` the identity.) `ord` is any fixed way to list a set of rows. `N v` is any new held-out set of `b` rows, drawn
independently of the data and of `u`, with `β (N v) k` rows in the old fold `k`. `e` is the usual held-out loss, `e'` the loss of the new
model, `Dhat` the average within-fold sample variance of `e`, and `Shat` a weighted average over the old folds of `L / (2 (b - β))` times
the sample variance of `e - e'` on the `β` rows that both models have not seen, with weights `r` that vanish for folds with `β < 2` or
`β = b`. Then `Dhat + Shat` is integrable and its mean is at least the variance of `√n (Rhat - Rbar)`. No stability is assumed.
In the library: `listed_exch`, `any_second_split_never_short_row_randomness`. -/
theorem any_second_split_never_short_shared_state {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → List Z → Z → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin L), ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
      ∀ u (x : Fin L → Z) z, loss (φ u) (List.ofFn (x ∘ σ)) z = loss u (List.ofFn x) z)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2 (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hN : ∀ v, (N v).card = b)
    (β : Finset (Fin K × Fin b) → Fin K → ℕ) (hβ : ∀ s k, β s k = (s.filter fun q => q.1 = k).card)
    (r : Finset (Fin K × Fin b) → Fin K → ℝ) (hr0 : ∀ v k, 0 ≤ r (N v) k) (hr1 : ∀ v, ∑ k, r (N v) k = 1)
    (hr : ∀ v k, r (N v) k ≠ 0 → 2 ≤ β (N v) k ∧ β (N v) k < b)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u v p, e (x, u, v) p = loss u ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (he' : ∀ x u v p, e' (x, u, v) p = loss u ((ord (univ \ N v)).map x) (x p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u v, Rbar (x, u, v) = (∑ k, ∫ ζ, loss u ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ x u v, Shat (x, u, v) = ∑ k, r (N v) k * (L / (2 * ((b : ℝ) - β (N v) k))
        * ((∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) p - e' (x, u, v) p
          - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) q - e' (x, u, v) q)) / β (N v) k) ^ 2) / ((β (N v) k : ℝ) - 1)))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  have h := listed_fit (P := P) (ν := ν) hord hmeas hsq
  exact any_second_split_never_short_row_randomness P ν ρ K b L hK hb hL (listed loss ord) h.loc (listed_exch hord hsym) h.meas h.sq
    N hNm hN β hβ r hr0 hr1 hr μ hμ e e' he he' Rhat Rbar Dhat Shat hRhat hRbar hDhat hShat

/-- **One planned refit, with one random state for all fits.** `loss u l z` is the loss at the row `z` of the model that is trained on the
list of rows `l` with the random state `u`. The same `u` is used in every fit, and the model may use it to draw places in the list:
bootstrap draws, minibatches, orders of presentation. The one symmetry that is assumed is `hsym`, at training size `L = (K - 1) b`: a
permutation of the training list can be undone by a change of `u` that preserves its law. `ord` is any fixed way to list a set of rows.
Before the data are seen, a fold `k v` and `h ≤ b` rows `G v` outside this fold are chosen, by any rule that is independent of the data
and of `u`. The model of fold `k v` is trained once more without the rows `G v`, and `y ω i` is the change of the loss at the `i`-th
held-out row of this fold. `Dhat` is the average within-fold sample variance of the held-out losses `e`; `Shat` is `L / h` times the sample
variance of `y`. Then `Dhat + Shat` is integrable and its mean is at least the variance of `√n (Rhat - Rbar)`. No stability is assumed.
In the library: `listed_exch`, `planned_refit_never_short_row_randomness`. -/
theorem planned_refit_never_short_shared_state {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (hh : 1 ≤ h) (hhb : h ≤ b)
    (loss : 𝒰 → List Z → Z → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin L), ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
      ∀ u (x : Fin L → Z) z, loss (φ u) (List.ofFn (x ∘ σ)) z = loss u (List.ofFn x) z)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2 (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (hmeas' : Measurable fun q : 𝒰 × (Fin (L - h) → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq' : MemLp (fun q : 𝒰 × (Fin (L - h) → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin (L - h) => P).prod P)))
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (k : 𝒱 → Fin K) (G : 𝒱 → Finset (Fin K × Fin b)) (hkG : ∀ l s, MeasurableSet {v | k v = l ∧ G v = s})
    (hG : ∀ v, (G v).card = h) (hGk : ∀ v, ∀ q ∈ G v, q.1 ≠ k v)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (e : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u v p, e (x, u, v) p = loss u ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (y : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin b → ℝ)
    (hy : ∀ x u v i, y (x, u, v) i = e (x, u, v) (k v, i)
      - loss u ((ord (univ.filter fun q => q.1 ≠ k v ∧ q ∉ G v)).map x) (x (k v, i)))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u v, Rbar (x, u, v) = (∑ k, ∫ ζ, loss u ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ ω, Shat ω = L / h * ((∑ i, (y ω i - (∑ j, y ω j) / b) ^ 2) / (b - 1))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  have a := listed_fit (P := P) (ν := ν) hord hmeas hsq
  have a' := listed_fit (P := P) (ν := ν) hord hmeas' hsq'
  exact planned_refit_never_short_row_randomness P ν ρ K b L h hK hb hL hh hhb (listed loss ord) a.loc (listed_exch hord hsym)
    (fun S hS => hS.elim (a.meas S) (a'.meas S)) (fun S hS => hS.elim (a.sq S) (a'.sq S)) k G hkG hG hGk μ hμ e he y hy
    Rhat Rbar Dhat Shat hRhat hRbar hDhat hShat

end Reciprocity
