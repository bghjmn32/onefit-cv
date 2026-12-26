import DoubleDifference.UnevenBar
/-! # Headline: the error bar of repeated cross-validation for any folds of one size

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAtL ov recip ownD svar)

namespace DoubleDifference

/-- **Repeated cross-validation reads its own variance for any folds of one size.** No balance is assumed. `loss (u, w) l z` is the loss at the row
`z` of the model trained on the list of rows `l`; the seed `u` is shared by all fits and `w (r, k)` is the randomness that the model of the fold `k`
in round `r` draws afresh. The one symmetry that is assumed is `hsym`: the loss averaged over the fresh randomness does not depend on the order of
the training rows. The loss is square integrable at training size `L = (K - 1) b`. `K`-fold cross-validation with `K ≥ 3` is run `R ≥ 2` times on
`n = K b` independent rows. `f r i` is the fold of the row `i` in round `r`. The folds are fixed without looking at the rows, for example drawn at
random; each has `b` rows, and `a r s k l`, the number of rows that the fold `k` of round `r` and the fold `l` of round `s` have in common, may be
any number `≥ 2`. `e` are the held-out losses, `ρ` the risks of the `R K` models, `J` the losses minus the risk of the same model, `Rhat` the mean
score, `Rbar` the mean risk, `Dhat` the average within-fold sample variance, and `C` the covariance that one round omits. For two rounds `r ≠ s` lay
the differences `e ω r i - e ω s i` out in the `K × K` table of the two folds: `c` are the cell means, `v` the sample variances within the cells, `t`
the interactions of the cell means, and `lam` explicit weights that depend on the cell sizes alone. `Ghat`, `Bhat` and `Mhat` are averages over the
pairs of rounds. Then `Mhat` is exactly unbiased for what two rounds have in common over the pairs of rows that both separate, the mean of
`Vhat = Dhat - (1 - 1 / R) Ghat + Bhat / R + (1 - 1 / R) Mhat` is the variance of `√n (Rhat - Rbar)` plus `(E Bhat - C) / R`, this excess is
nonnegative and at most `2 E Bhat / R`, and the bar is still not too short on average if `Mhat` is cut off at zero. No stability is assumed and the
sample size is arbitrary.
In the library: `plan_products`, `undo_sum`, `PlanProducts.reading`, `plan_gap`, `PlanProducts.total`. -/
theorem any_folds_read_their_variance {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
    (K R b n L : ℕ) (hK : 3 ≤ K) (hR : 2 ≤ R) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hb : ∀ r k, (univ.filter fun i => f r i = k).card = b)
    (a : Fin R → Fin R → Fin K → Fin K → ℕ) (ha : ∀ r s k l, a r s k l = (univ.filter fun i => f r i = k ∧ f s i = l).card)
    (ha2 : ∀ r s, r ≠ s → ∀ k l, 2 ≤ a r s k l)
    (ord : Finset (Fin n) → List (Fin n)) (hord : ∀ S, (ord S : Multiset (Fin n)) = S.val)
    (μ : Measure ((Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲))) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ => κ)))
    (e J : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin n → ℝ)
    (ρ : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin K → ℝ)
    (he : ∀ x u w r i, e (x, u, w) r i = loss (u, w (r, f r i)) ((ord (univ.filter fun j => f r j ≠ f r i)).map x) (x i))
    (hρ : ∀ x u w r k, ρ (x, u, w) r k = ∫ ζ, loss (u, w (r, k)) ((ord (univ.filter fun j => f r j ≠ k)).map x) ζ ∂P)
    (hJ : ∀ ω r i, J ω r i = e ω r i - ρ ω r (f r i))
    (Rhat Rbar Dhat Ghat Bhat Mhat Vhat : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n)) (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ρ ω r k) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂μ) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (c v t : (Fin n → Z) × 𝒰 × (Fin R × Fin K → 𝒲) → Fin R → Fin R → Fin K → Fin K → ℝ) (lam : Fin R → Fin R → Fin K → Fin K → ℝ)
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i)) / a r s k l)
    (hv : ∀ ω r s k l, v ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i - c ω r s k l) ^ 2) / (a r s k l - 1))
    (ht : ∀ ω r s k l, t ω r s k l = c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K + (∑ k', ∑ l', c ω r s k' l') / K ^ 2)
    (hlam : ∀ r s k l, lam r s k l = (K / (K - 2)) ^ 2 * ((b - a r s k l) ^ 2 - (∑ l', ((b : ℝ) - a r s k l') ^ 2) / (K * (K - 1))
      - (∑ k', ((b : ℝ) - a r s k' l) ^ 2) / (K * (K - 1)) + (∑ k', ∑ l', ((b : ℝ) - a r s k' l') ^ 2) / (K * (K - 1)) ^ 2))
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, a r s k l * v ω r s k l) / (2 * n)) / (R * (R - 1)))
    (hBhat : ∀ ω, Bhat ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, L / (b - a r s k l) * v ω r s k l) / (2 * K ^ 2)) / (R * (R - 1)))
    (hMhat : ∀ ω, Mhat ω = (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, (((b : ℝ) - a r s k l) ^ 2 / a r s k l * v ω r s k l - lam r s k l * t ω r s k l ^ 2))
      / (2 * n)) / (R * (R - 1)))
    (hVhat : ∀ ω, Vhat ω = Dhat ω - (1 - 1 / R) * Ghat ω + Bhat ω / R + (1 - 1 / R) * Mhat ω) :
    Integrable Vhat μ ∧
    ∫ ω, Mhat ω ∂μ = (∑ r, ∑ s with s ≠ r, (∑ i, ∑ j with f r i ≠ f r j ∧ f s i ≠ f s j, ∫ ω, J ω r i * J ω s j ∂μ) / n) / (R * (R - 1)) ∧
    ∫ ω, Vhat ω ∂μ = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] + (∫ ω, Bhat ω ∂μ - C) / R ∧
    0 ≤ (∫ ω, Bhat ω ∂μ - C) / R ∧ (∫ ω, Bhat ω ∂μ - C) / R ≤ 2 * (∫ ω, Bhat ω ∂μ) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ]
      ≤ ∫ ω, (Dhat ω - (1 - 1 / R) * Ghat ω + Bhat ω / R + (1 - 1 / R) * max (Mhat ω) 0) ∂μ := by
  subst hL hμ
  have hs : SqAtL loss P (ν.prod κ) ((K - 1) * b) := ⟨hmeas, hsq⟩
  obtain ⟨Q, hQ⟩ := Reciprocity.exists_mean hsym
  have hf : FoldSize f b := hb
  have ha' : ∀ r s k l, a r s k l = (cell f r s k l).card := ha
  have hc2 : ∀ r s, r ≠ s → ∀ k l, 2 ≤ (cell f r s k l).card := fun r s hrs k l => by rw [← ha']; exact ha2 r s hrs k l
  have hb2 : 2 ≤ b := by
    have := hf.cell_lt (by omega) (hc2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)) ⟨0, by omega⟩ ⟨0, by omega⟩
    omega
  have hnr : (n : ℝ) = K * b := by rw [hn]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [hn]; exact_mod_cast (Nat.mul_pos (by omega) (by omega) : 0 < K * b).ne'
  have hP := plan_products hs hQ hf hord
  have eJ : ∀ ω r i, J ω r i = ownJ loss P f ord r i ω := fun ω r i => by
    obtain ⟨x, u, w⟩ := ω
    rw [hJ, he, hρ]; rfl
  have ee : ∀ r i ω, e ω r i = ownJ loss P f ord r i ω + ρ ω r (f r i) := fun r i ω => by rw [← eJ, hJ]; ring
  have eC : C = ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 1) * b - (b - 0)) := by
    rw [hC]; simp only [eJ]; rw [hP.cross_sum hf r₀]; field_simp
  have ev : ∀ ω r s k l, v ω r s k l = svar (cell f r s k l) fun p => e ω r p - e ω s p := fun ω r s k l => by rw [hv, hc, ha]; rfl
  have ec : ∀ ω r s k l, c ω r s k l = cm f (fun r i ω => e ω r i) r s k l ω := fun ω r s k l => by rw [hc, ha]; rfl
  have et : ∀ ω r s k l, t ω r s k l = ∑ k', ∑ l', pr k k' * pr l l' * cm f (fun r i ω => e ω r i) r s k' l' ω := fun ω r s k l => by
    rw [ht, centred_eq (c ω r s)]; simp only [ec]
  have el : ∀ r s k l, lam r s k l = undo (fun k l => (b - (cell f r s k l).card : ℝ) ^ 2) k l := fun r s k l => by
    rw [hlam]; simp only [ha']; rfl
  have eD : ∀ ω, Dhat ω = (∑ r, ∑ k, svar (te f r k) fun p => e ω r p) / (R * K) := fun ω => by
    rw [hDhat]
    refine congrArg (· / ((R : ℝ) * K)) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_)
    have := hf r k
    unfold svar
    rw [this]
    unfold te
    rfl
  have gap := fun r s (hrs : r ≠ s) k l => plan_gap hs hQ (by omega) (c := (cell f r s k l).card)
    (by have := hf.cell_lt (by omega) (hc2 r s hrs) k l; omega)
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hP.total (e := fun r i ω => e ω r i) (ρ := fun r k ω => ρ ω r k) ee hf hK hR hb2 hnr hc2 (C := C)
    (fun r s hrs k l => by rw [eC]; exact (le_abs_self _).trans (gap r s hrs k l))
    (fun r s hrs k l => by rw [eC]; exact (neg_le_abs _).trans (gap r s hrs k l)) eC
    (F := fun ω => √(n : ℝ) * (Rhat ω - Rbar ω)) (D := Dhat) (G := Ghat) (B := Bhat) (M := Mhat) (V := Vhat)
    (fun ω => by rw [hRhat, hRbar]) eD (fun ω => by rw [hGhat]; simp only [ev, ha']) (fun ω => by rw [hBhat]; simp only [ev, ha'])
    (fun ω => by rw [hMhat]; simp only [ev, ha', el, et]) hVhat
  refine ⟨t1, ?_, t3, t4, t5, t6⟩
  rw [t2]
  simp only [eJ]

end DoubleDifference
