import DoubleDifference.Assemble
/-! # Headline: repeated cross-validation reads its own variance

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip svar)

namespace DoubleDifference

attribute [local irreducible] gl

/-- **Repeated cross-validation reads its own variance.** The `n = K b` rows `ω.1` are independent with law `P`, all models use one seed `ω.2`, and
the learner `loss u S z` is symmetric in its training rows `S` and square integrable at training size `L = (K - 1) b`. There are `R ≥ 2` rounds of
`K` folds; `f r i` is the fold of the row `i` in round `r`. The plan is fixed in advance and balanced: each two folds of two different rounds have
exactly `a = b / K ≥ 2` rows in common. `e ω r i` is the loss at the held-out row `i` in round `r` and `J ω r i` this loss minus the risk of the
same model; `Rhat` is the mean score of all rounds and `Rbar` the mean risk of all `R K` models. `C` is the covariance that one round `r₀` omits,
the sum over pairs in different folds. `Dhat` is the usual variance estimate, the average within-fold sample variance. `Ghat` averages, over the
pairs of rounds and the cells of rows that two folds have in common, half the sample variance of the difference of the two losses. For two rows
`i ≠ j` let `δ r i j` be one if round `r` separates them and zero otherwise, `q i j` the number of separating rounds, and `u` the losses minus their
mean over the rounds. `x₁` and `x₂` solve the two linear equations `h1`, `h2`, which depend on the plan alone, and `ghat` is the quadratic form of
`u` with these weights, divided by `N`. Then `N` is positive; the mean of `ghat` is exactly the covariance of `J ω r i` and `J ω s j` for two rows
that the rounds `r ≠ s` both separate; the mean of `Vhat = Dhat + ((K + 1) / R - 1) Ghat + (1 - 1 / R) n (1 - 1 / K)² ghat` is the variance of
`√n (Rhat - Rbar)` plus `(K E Ghat - C) / R`; and this excess is nonnegative, so that the error bar is never too short on average, also after the
last term has been cut off at zero. No stability is assumed and the sample size is arbitrary. In the library: `rounds_var`, `rounds_dhat`,
`rounds_ghat`, `formSum_mean`, `Balanced.size_pos`, `cross_le`. -/
theorem repeated_folds_read_their_variance {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J u : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (hu : ∀ ω r i, u ω r i = e ω r i - (∑ s, e ω s i) / R)
    (Rhat Rbar Dhat Ghat ghat Vhat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ k).val.map ω.1) ζ ∂P) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂(Measure.pi fun _ => P).prod ν) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i
        - (∑ j with f r j = k ∧ f s j = l, (e ω r j - e ω s j)) / a) ^ 2) / (a - 1) / 2) / (R * (R - 1) * K ^ 2))
    (δ : Fin R → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, δ r i j) (x₁ x₂ N : ℝ)
    (h1 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x₁ * (R - 1) + x₂ * ((1 - 1 / R) * q i j)))
    (h2 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
      = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / R) * q i j) + x₂ * (q i j * (1 - 2 / R + q i j / R ^ 2))))
    (hN : N = ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / R) ^ 2 - x₁ * (q i j * (1 - q i j / R)) - x₂ * (q i j * (1 - q i j / R) ^ 2)))
    (hghat : ∀ ω, ghat ω = (∑ i, ∑ j with j ≠ i, ((∑ r, δ r i j * u ω r i) * (∑ s, δ s i j * u ω s j)
        - x₁ * ∑ r, u ω r i * u ω r j - x₂ * ∑ r, δ r i j * (u ω r i * u ω r j))) / N)
    (hVhat : ∀ ω, Vhat ω = Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * (n * (1 - 1 / K) ^ 2 * ghat ω)) :
    0 < N ∧ Integrable Vhat ((Measure.pi fun _ => P).prod ν) ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j →
      ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν = ∫ ω, ghat ω ∂(Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      + (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      ≤ ∫ ω, (Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * max (n * (1 - 1 / K) ^ 2 * ghat ω) 0) ∂(Measure.pi fun _ => P).prod ν := by
  subst hb hL
  have hs : SqAt loss P ν ((K - 1) * (K * a)) := ⟨hmeas, hsq⟩
  have hB : Balanced f a := hf
  have hnr : (n : ℝ) = K * (K * a) := by rw [hn]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [hn]; exact_mod_cast (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)) : 0 < K * (K * a)).ne'
  have ee : ∀ r i ω, e ω r i = ls loss f r i ω := fun r i ω => he ω r i
  have eJ : ∀ r i ω, J ω r i = held loss P (tr f r (f r i)) i ω := fun r i ω => by
    rw [hJ, he]; unfold held gl; rfl
  have eq' : ∀ i j, q i j = sep f i j := fun i j => by
    rw [hq, ← apart_sum]; exact Finset.sum_congr rfl fun r _ => hδ r i j
  simp only [eq'] at h1 h2 hN
  have h1' : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * sep f i j)) = 0 := by
    simp only [sub_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h1
  have h2' : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) ^ 2 - x₁ * ((1 - 1 / R) * sep f i j)
      - x₂ * (sep f i j * (1 - 2 / R + sep f i j / R ^ 2))) = 0 := by
    simp only [sub_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h2
  have Npos : 0 < N := by rw [hN]; exact hB.norm_pos hK hR ha h1' h2'
  have eD : ∀ ω, Dhat ω = _ := fun ω => (hDhat ω).trans (by simp only [ee]; exact dhat_plain hB hR ω)
  have eG : ∀ ω, Ghat ω = _ := fun ω => (hGhat ω).trans (by simp only [ee]; exact ghat_plain hB ω)
  have eg : ∀ ω, ghat ω = formSum f x₁ x₂ (fun r i => ls loss f r i ω) / N := fun ω => by
    rw [hghat]; simp only [hδ, hu, ee]; rfl
  have eC : C = ((K - 1) * (K * a) : ℕ) * recip loss P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) := by
    rw [hC]; simp only [eJ]; rw [cross_rows hs hB hR r₀, ← hnr]; field_simp
  obtain ⟨t1, t2, t3, t4, t5⟩ := rounds_total hs hB hR hK ha Npos.ne' h1' h2' hN hnr eD eG eg eC hVhat
  have eF : (fun ω => √(n : ℝ) * (Rhat ω - Rbar ω)) = fun ω : (Fin n → Z) × 𝒰 =>
      √(n : ℝ) * ((∑ r, ∑ i, ls loss f r i ω) / (R * n) - (∑ r, ∑ k, rk loss P (tr f r k) ω) / (R * K)) := funext fun ω => by
    rw [hRhat, hRbar]; simp only [ee]; rfl
  rw [eF]
  refine ⟨Npos, t1, fun r s i j hrs hi hj => ?_, t3, t4, t5⟩
  rw [t2]
  simp only [eJ]
  exact Reciprocity.pair_eq hs (hB.tr_card hR _ _) (hB.tr_card hR _ _) notMem_tr notMem_tr (mem_tr.2 (Ne.symm hi)) (mem_tr.2 hj)
    (hB.shared hR hrs _ _)

end DoubleDifference
