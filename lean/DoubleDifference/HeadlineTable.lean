import DoubleDifference.Table
/-! # Headline: repeated cross-validation, the error bar from two-way tables

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip svar)

namespace DoubleDifference

attribute [local irreducible] gl

/-- **Repeated cross-validation reads its own variance from two-way tables.** The `n = K b` rows `ω.1` are independent with law `P`, all models use
one seed `ω.2`, and the learner `loss u S z` is symmetric in its training rows `S` and square integrable at training size `L = (K - 1) b`. `K`-fold
cross-validation is run `R ≥ 2` times; `f r i` is the fold of the row `i` in round `r`, fixed in advance, and each two folds of two different rounds
have exactly `a = b / K ≥ 2` rows in common. `e` are the held-out losses, `J` these losses minus the risk of the same model, `Rhat` the mean score,
`Rbar` the mean risk of all `R K` models, `Dhat` the average within-fold sample variance, and `C` the covariance that one round omits. For two rounds
`r ≠ s` lay the differences `e ω r i - e ω s i` out in the `K × K` table of the two folds, with cell means `c ω r s k l`. `Ghat` is half the mean
square within the cells and `Hhat` half the mean square of the interaction, both averaged over the pairs of rounds. Then `(K - 1)² (Ghat - Hhat)` is
exactly unbiased for `n (1 - 1 / K)²` times the covariance of `J ω r i` and `J ω s j` for two rows that both rounds separate. The mean of
`Vhat = Dhat + ((K + 1) / R - 1) Ghat + (1 - 1 / R) (K - 1)² (Ghat - Hhat)` is the variance of `√n (Rhat - Rbar)` plus `(K E Ghat - C) / R`, this
excess is nonnegative, and the bar is still not too short on average if the last part is cut off at zero. No weights have to be solved for, no
stability is assumed, and the sample size is arbitrary. In the library: `table_mean`, `rounds_var`, `rounds_dhat`, `rounds_ghat`, `cross_le`. -/
theorem two_way_tables_read_variance {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (Rhat Rbar Dhat Ghat Hhat Vhat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ k).val.map ω.1) ζ ∂P) / (R * K))
    (r₀ : Fin R) (C : ℝ) (hC : C = (∑ i, ∑ j with f r₀ j ≠ f r₀ i, ∫ ω, J ω r₀ i * J ω r₀ j ∂(Measure.pi fun _ => P).prod ν) / n)
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (c : (Fin n → Z) × 𝒰 → Fin R → Fin R → Fin K → Fin K → ℝ)
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i)) / a)
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i - c ω r s k l) ^ 2) / (a - 1) / 2)
      / (R * (R - 1) * K ^ 2))
    (hHhat : ∀ ω, Hhat ω = (∑ r, ∑ s with s ≠ r, a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K
        + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2) / (R * (R - 1)))
    (hVhat : ∀ ω, Vhat ω = Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * ((K - 1) ^ 2 * (Ghat ω - Hhat ω))) :
    Integrable Vhat ((Measure.pi fun _ => P).prod ν) ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j → n * (1 - 1 / K) ^ 2 * ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν
      = ∫ ω, (K - 1) ^ 2 * (Ghat ω - Hhat ω) ∂(Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      + (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      ≤ ∫ ω, (Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * max ((K - 1) ^ 2 * (Ghat ω - Hhat ω)) 0) ∂(Measure.pi fun _ => P).prod ν := by
  subst hb hL
  have hs : SqAt loss P ν ((K - 1) * (K * a)) := ⟨hmeas, hsq⟩
  have hB : Balanced f a := hf
  have hnr : (n : ℝ) = K * (K * a) := by rw [hn]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [hn]; exact_mod_cast (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)) : 0 < K * (K * a)).ne'
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have hR1 : (R : ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ee : ∀ r i ω, e ω r i = ls loss f r i ω := fun r i ω => he ω r i
  have eJ : ∀ r i ω, J ω r i = held loss P (tr f r (f r i)) i ω := fun r i ω => by
    rw [hJ, he]; unfold held gl; rfl
  have eD : ∀ ω, Dhat ω = _ := fun ω => (hDhat ω).trans (by simp only [ee]; exact dhat_plain hB hR ω)
  have eG : ∀ ω, Ghat ω = _ := fun ω => (hGhat ω).trans (by simp only [hc, ee]; exact ghat_plain hB ω)
  have eC : C = ((K - 1) * (K * a) : ℕ) * recip loss P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) := by
    rw [hC]; simp only [eJ]; rw [cross_rows hs hB hR r₀, ← hnr]; field_simp
  -- the tables
  obtain ⟨g, hg⟩ : ∃ g, g = ((K - 1) * (K * a) - (K * a - a) : ℕ) * recip loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := ⟨_, rfl⟩
  let W : Fin R → Fin R → (Fin n → Z) × 𝒰 → ℝ := fun r s ω => ((K : ℝ) - 1) ^ 2
      * ((∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (ls loss f r i ω - ls loss f s i ω - c ω r s k l) ^ 2) / (a - 1) / 2) / K ^ 2
        - a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2)
          / (K - 1) ^ 2 / 2)
  have w := fun (r s : Fin R) (hrs : r ≠ s) => table_mean (r := r) (s := s) hs hB hK ha hrs (c := fun ω => c ω r s)
    (fun ω k l => by rw [hc]; simp only [ee]) (W := W r s) fun ω => rfl
  rw [← hg] at w
  have eM : (fun ω => ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω)) = fun ω => (∑ r, ∑ s with s ≠ r, W r s ω) / (R * (R - 1)) := funext fun ω => by
    have : ∑ r, ∑ s with s ≠ r, W r s ω = ((K : ℝ) - 1) ^ 2 * (R * (R - 1) * Ghat ω - R * (R - 1) * Hhat ω) := by
      rw [hGhat, hHhat, mul_div_cancel₀ _ (mul_ne_zero hR0 hR1)]
      simp only [W, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ee]
      field_simp
    rw [this]; field_simp
  have i2 : ∀ r ∈ (univ : Finset (Fin R)), Integrable (fun ω => ∑ s with s ≠ r, W r s ω) ((Measure.pi fun _ => P).prod ν) :=
    fun r _ => integrable_finsetSum _ fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).1
  have cR : ∀ r : Fin R, ((univ.filter fun s => s ≠ r).card : ℝ) = R - 1 := fun r => by
    rw [Finset.filter_ne' univ r, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have M1 : Integrable (fun ω => ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω)) ((Measure.pi fun _ => P).prod ν) := by
    rw [eM]; exact (integrable_finsetSum _ i2).div_const _
  have M2 : ∫ ω, ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω) ∂(Measure.pi fun _ => P).prod ν = g := by
    rw [eM, integral_div, integral_finsetSum _ i2, Finset.sum_congr rfl fun r _ => by
      rw [integral_finsetSum _ fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).1,
        Finset.sum_congr rfl fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).2, Finset.sum_const, nsmul_eq_mul, cR]]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- the two other readings and the variance
  obtain ⟨d1, d2⟩ := rounds_dhat hs hB hR (by omega) ha
  obtain ⟨g1, g2⟩ := rounds_ghat hs hB hR (by omega) ha
  rw [← funext eD] at d1
  rw [← funext eG] at g1
  simp only [← eD] at d2
  simp only [← eG] at g2
  have v := rounds_var hs hB hR (by omega) (by omega)
  rw [← hnr, ← hg] at v
  obtain ⟨t1, t2, t3, t4⟩ := total (V := Vhat) (Q := 1) (k := (K : ℝ)) (r := (R : ℝ)) hR2 d1 g1 M1 d2 g2 M2 (v.trans (by rw [one_mul]))
    (cross_le hs hK (by omega)) (fun ω => by rw [hVhat, one_mul])
  rw [← eC] at t2 t3
  have t5 := t4 inferInstance
  simp only [one_mul] at t5
  have eF : (fun ω => √(n : ℝ) * (Rhat ω - Rbar ω)) = fun ω : (Fin n → Z) × 𝒰 =>
      √(n : ℝ) * ((∑ r, ∑ i, loss ω.2 ((tr f r (f r i)).val.map ω.1) (ω.1 i)) / (R * n) - (∑ r, ∑ k, rk loss P (tr f r k) ω) / (R * K)) :=
    funext fun ω => by rw [hRhat, hRbar]; simp only [ee]; rfl
  rw [eF]
  refine ⟨t1, fun r s i j hrs hi hj => ?_, t2, t3, t5⟩
  rw [M2, hg, shared_cast_n (by omega) hnr]
  simp only [eJ]
  congr 1
  exact Reciprocity.pair_eq hs (hB.tr_card hR _ _) (hB.tr_card hR _ _) notMem_tr notMem_tr (mem_tr.2 (Ne.symm hi)) (mem_tr.2 hj)
    (hB.shared hR hrs _ _)

end DoubleDifference
