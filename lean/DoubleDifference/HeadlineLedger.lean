import DoubleDifference.Assemble
/-! # Headline: the parts of the variance of repeated cross-validation, and what the readings read

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip svar)

namespace DoubleDifference

attribute [local irreducible] gl

/-- **The ledger of repeated cross-validation.** The setting is that of `repeated_folds_read_their_variance`: `n = K b` independent rows, one seed
for all models, a learner that is symmetric in its training rows and square integrable, `R ≥ 2` rounds of `K` folds in which each two folds of two
different rounds have exactly `a = b / K ≥ 2` rows in common. `e ω r i` is the loss at the held-out row `i` in round `r` and `J ω r i` this loss
minus the risk of the same model. There are four numbers. `D` is the mean square of every `J ω r i`. `Y` is the covariance of `J ω r i` and
`J ω s i` for two rounds `r ≠ s` at one row. `γ` is the covariance of `J ω r i` and `J ω s j` for two rounds at two rows that both rounds separate.
`C` is the covariance that a single round omits, the same for every round. The variance of `√n` times the difference between the mean score and the
mean risk is `(D + C) / R + (1 - 1 / R) (Y + n (1 - 1 / K)² γ)`. The average within-fold sample variance `Dhat` has mean `D`, the average half
sample variance `Ghat` of the difference of two rounds over a common cell has mean `D - Y`, and `|C| ≤ K (D - Y)`.
In the library: `rounds_var`, `rounds_dhat`, `rounds_ghat`, `cross_rows`, `cross_abs`. -/
theorem repeated_folds_ledger {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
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
    (Rhat Rbar Dhat Ghat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ k).val.map ω.1) ζ ∂P) / (R * K))
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e ω r i - (∑ j with f r j = k, e ω r j) / b) ^ 2) / (b - 1)) / (R * K))
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e ω r i - e ω s i
        - (∑ j with f r j = k ∧ f s j = l, (e ω r j - e ω s j)) / a) ^ 2) / (a - 1) / 2) / (R * (R - 1) * K ^ 2)) :
    ∃ D Y γ C : ℝ, (∀ r i, ∫ ω, J ω r i * J ω r i ∂(Measure.pi fun _ => P).prod ν = D) ∧
    (∀ r s i, r ≠ s → ∫ ω, J ω r i * J ω s i ∂(Measure.pi fun _ => P).prod ν = Y) ∧
    (∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j → ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν = γ) ∧
    (∀ r, (∑ i, ∑ j with f r j ≠ f r i, ∫ ω, J ω r i * J ω r j ∂(Measure.pi fun _ => P).prod ν) / n = C) ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν] = (D + C) / R + (1 - 1 / R) * (Y + n * (1 - 1 / K) ^ 2 * γ) ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod ν = D ∧ ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν = D - Y ∧ |C| ≤ K * (D - Y) := by
  subst hb hL
  have hs : SqAt loss P ν ((K - 1) * (K * a)) := ⟨hmeas, hsq⟩
  have hB : Balanced f a := hf
  have hnr : (n : ℝ) = K * (K * a) := by rw [hn]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [hn]; exact_mod_cast (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)) : 0 < K * (K * a)).ne'
  have ee : ∀ r i ω, e ω r i = ls loss f r i ω := fun r i ω => he ω r i
  have eJ : ∀ r i ω, J ω r i = held loss P (tr f r (f r i)) i ω := fun r i ω => by rw [hJ, he]; unfold held gl; rfl
  have eD : ∀ ω, Dhat ω = _ := fun ω => (hDhat ω).trans (by simp only [ee]; exact dhat_plain hB hR ω)
  have eG : ∀ ω, Ghat ω = _ := fun ω => (hGhat ω).trans (by simp only [ee]; exact ghat_plain hB ω)
  have eF : (fun ω => √(n : ℝ) * (Rhat ω - Rbar ω)) = fun ω : (Fin n → Z) × 𝒰 =>
      √(n : ℝ) * ((∑ r, ∑ i, ls loss f r i ω) / (R * n) - (∑ r, ∑ k, rk loss P (tr f r k) ω) / (R * K)) := funext fun ω => by
    rw [hRhat, hRbar]; simp only [ee]; rfl
  have v := rounds_var hs hB hR (by omega) (by omega)
  rw [← hnr, shared_cast_n (by omega) hnr] at v
  refine ⟨ov loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a)), ov loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)),
    recip loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)),
    ((K - 1) * (K * a) : ℕ) * recip loss P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)), fun r i => ?_, fun r s i hrs => ?_,
    fun r s i j hrs hi hj => ?_, fun r => ?_, ?_, ?_, ?_, cross_abs hs hK (by omega)⟩
  · simp only [eJ]; rw [one_round hs hB hR r i i, ite_eq_left rfl, ite_eq_right notMem_tr, add_zero]
  · simp only [eJ]
    rw [two_rounds hs hB hR hrs i i, ite_eq_left rfl, ite_eq_right fun h => notMem_tr (Finset.mem_inter.1 h).1, add_zero]
  · simp only [eJ]
    exact Reciprocity.pair_eq hs (hB.tr_card hR _ _) (hB.tr_card hR _ _) notMem_tr notMem_tr (mem_tr.2 (Ne.symm hi)) (mem_tr.2 hj)
      (hB.shared hR hrs _ _)
  · simp only [eJ]; rw [cross_rows hs hB hR r, ← hnr]; field_simp
  · rw [eF]; exact v
  · simp only [eD]; exact (rounds_dhat hs hB hR (by omega) ha).2
  · simp only [eG]; exact (rounds_ghat hs hB hR (by omega) ha).2

end DoubleDifference
