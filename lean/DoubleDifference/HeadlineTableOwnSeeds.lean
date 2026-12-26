import DoubleDifference.OwnRounds
/-! # Headline: the error bar from two-way tables when every fit draws its own randomness

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAtL ov recip ownD glL freshL)

namespace DoubleDifference

/-- **Two-way tables read the variance of repeated cross-validation for every randomised learner.** Here `loss (u, w) l z` is the loss at the row `z`
of the model trained on the list of rows `l`. The model may depend on the order of the list, as with minibatches or the bootstrap. The seed `u` is
shared by all fits; `w (r, k)` is the randomness that the model of the fold `k` in round `r` draws afresh. The one symmetry that is assumed is
`hsym`: the loss averaged over the fresh randomness does not depend on the order in which the training rows are listed. (`w` with a single value
gives one common seed and a symmetric learner; `u` with a single value gives fits that share nothing but rows.) The loss is square integrable at
training size `L = (K - 1) b`. `K`-fold cross-validation is run `R ≥ 2` times on `n = K b` independent rows; `f r i` is the fold of the row `i` in
round `r`, fixed in advance, and each two folds of two different rounds have exactly `a = b / K ≥ 2` rows in common. `ord` is any fixed way to list a
set of rows. `e` are the held-out losses, `ρ` the risks of the `R K` models, `J` the losses minus the risk of the same model, `Rhat` the mean score,
`Rbar` the mean risk, `Dhat` the average within-fold sample variance, and `C` the covariance that one round omits. For two rounds `r ≠ s` lay the
differences `e ω r i - e ω s i` out in the `K × K` table of the two folds, with cell means `c ω r s k l`. `Ghat` is half the mean square within the
cells and `Hhat` half the mean square of the interaction, both averaged over the pairs of rounds. Then `(K - 1)² (Ghat - Hhat)` is exactly unbiased
for `n (1 - 1 / K)²` times the covariance of `J ω r i` and `J ω s j` for two rows that both rounds separate. The mean of
`Vhat = Dhat + ((K + 1) / R - 1) Ghat + (1 - 1 / R) (K - 1)² (Ghat - Hhat)` is the variance of `√n (Rhat - Rbar)` plus `(K E Ghat - C) / R`, this
excess is nonnegative and at most `2 K E Ghat / R`, and the bar is still not too short on average if the last part is cut off at zero. No stability
is assumed and the sample size is arbitrary.
In the library: `two_fits`, `own_products`, `own_cross_abs`, `Products.total`. -/
theorem two_way_tables_own_seeds {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (ord : Finset (Fin n) → List (Fin n)) (hord : ∀ S, (ord S : Multiset (Fin n)) = S.val)
    (μ : Measure ((Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲))) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ => κ)))
    (e J : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin n → ℝ)
    (ρ : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin K → ℝ)
    (he : ∀ x u w r i, e (x, u, w) r i = loss (u, w (r, f r i)) ((ord (univ.filter fun j => f r j ≠ f r i)).map x) (x i))
    (hρ : ∀ x u w r k, ρ (x, u, w) r k = ∫ ζ, loss (u, w (r, k)) ((ord (univ.filter fun j => f r j ≠ k)).map x) ζ ∂P)
    (hJ : ∀ ω r i, J ω r i = e ω r i - ρ ω r (f r i))
    (Rhat Rbar Dhat Ghat Hhat Vhat : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n)) (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ρ ω r k) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂μ) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (c : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin R → Fin K → Fin K → ℝ)
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i)) / a)
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i - c ω r s k l) ^ 2) / (a - 1) / 2)
      / (R * (R - 1) * K ^ 2))
    (hHhat : ∀ ω, Hhat ω = (∑ r, ∑ s with s ≠ r, a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K
        + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2) / (R * (R - 1)))
    (hVhat : ∀ ω, Vhat ω = Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * ((K - 1) ^ 2 * (Ghat ω - Hhat ω))) :
    Integrable Vhat μ ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j →
      n * (1 - 1 / K) ^ 2 * ∫ ω, J ω r i * J ω s j ∂μ = ∫ ω, (K - 1) ^ 2 * (Ghat ω - Hhat ω) ∂μ) ∧
    ∫ ω, Vhat ω ∂μ = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] + (K * ∫ ω, Ghat ω ∂μ - C) / R ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂μ - C) / R ∧ (K * ∫ ω, Ghat ω ∂μ - C) / R ≤ 2 * (K * ∫ ω, Ghat ω ∂μ) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ]
      ≤ ∫ ω, (Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * max ((K - 1) ^ 2 * (Ghat ω - Hhat ω)) 0) ∂μ := by
  subst hb hL hμ
  have hs : SqAtL loss P (ν.prod κ) ((K - 1) * (K * a)) := ⟨hmeas, hsq⟩
  obtain ⟨Q, hQ⟩ := Reciprocity.exists_mean hsym
  have hB : Balanced f a := hf
  have hnr : (n : ℝ) = K * (K * a) := by rw [hn]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [hn]; exact_mod_cast (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)) : 0 < K * (K * a)).ne'
  have hP := own_products hs hQ hB hR hord
  have eJ : ∀ ω r i, J ω r i = ownJ loss P f ord r i ω := fun ω r i => by
    obtain ⟨x, u, w⟩ := ω
    rw [hJ, he, hρ]; rfl
  have ee : ∀ r i ω, e ω r i = ownJ loss P f ord r i ω + ρ ω r (f r i) := fun r i ω => by rw [← eJ, hJ]; ring
  obtain ⟨t1, t2, t3, t4, t5⟩ := hP.total (e := fun r i ω => e ω r i) (ρ := fun r k ω => ρ ω r k) ee hB hK hR ha hnr
    ((le_abs_self _).trans (own_cross_abs hs hQ hK (by omega))) hRhat hRbar hDhat hc hGhat hHhat hVhat
  have eC : C = ((K - 1) * (K * a) : ℕ) * recip Q P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) := by
    rw [hC]; simp only [eJ]; rw [hP.cross_sum hB hR r₀]; field_simp
  have g2 := (hP.ghat_total (e := fun r i ω => e ω r i) (ρ := fun r k ω => ρ ω r k) ee hB hR (by omega) ha hc hGhat).2
  have g3 := (neg_le_abs _).trans (own_cross_abs hs hQ hK (by omega : 1 ≤ a))
  rw [← eC, ← g2] at g3
  rw [← eC] at t3 t4
  refine ⟨t1, fun r s i j hrs hi hj => ?_, t3, t4, div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg R), t5⟩
  rw [t2, shared_cast_n (by omega) hnr]
  simp only [eJ]
  rw [hP.cross r s i j hrs fun e => hi (by rw [e]), apart, apart, ite_eq_right hi, ite_eq_right hj]
  ring

end DoubleDifference
