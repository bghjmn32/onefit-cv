import DoubleDifference.CorrectedT
/-! # Headline: what the corrected t interval of repeated cross-validation reads

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip)

namespace DoubleDifference

attribute [local irreducible] gl

/-- **The corrected t interval of repeated cross-validation.** `X ω` is a sample of `n = K b` independent rows with the law `P`, `U ω` is one
seed for all models, the learner is symmetric in its training rows and square integrable, and almost all its models have the same risk `ϑ`. There
are `R ≥ 1` rounds of `K` folds with `b` rows each. The plan `f ω r i`, the fold of the row `i` in round `r`, is fixed or random; if it is random,
it is independent of the rows and the seed. `e ω r i` is the loss at the held-out row `i` in round `r` and `J ω r i` this loss minus the risk of the
same model. `x ω r k` is the mean loss of the fold `k` in round `r`, `S2 ω` is the sample variance of all `R K` fold means, and
`Vhat ω = n (1 / (R K) + 1 / (K - 1)) S2 ω` is the variance estimate of the corrected t interval. There are three numbers. `D` is the mean square of
every `J ω r i`. `C` is the covariance between different folds that a single round omits, the same for every round. `W` is `n` times the mean of the
sample variance of the `R` round means. The variance of `√n` times the difference between the mean score and the mean risk is
`D + C - (1 - 1 / R) W`. The estimate has mean `(R K + K - 1) (R ((K - 1) D - C) + (R - 1) W) / (R (K - 1) (R K - 1))`. This mean is at least the
variance if and only if `C ≤ (K - 1) / (R K) D + (1 - 1 / R) W`.
In the library: `pair_own`, `fold_moments`, `choice_const`, `means_moments`. -/
theorem corrected_t_any_plan {Ω Z 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R b n L : ℕ) (hK : 2 ≤ K) (hR : 1 ≤ R) (hb : 1 ≤ b) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ϑ : ℝ) (hrisk : ∀ᵐ q ∂ν.prod (Measure.pi fun _ : Fin L => P), ∫ ζ, loss q.1 (univ.val.map q.2) ζ ∂P = ϑ)
    (X : Ω → Fin n → Z) (U : Ω → 𝒰) (hXU : MeasurePreserving (fun ω => (X ω, U ω)) μ ((Measure.pi fun _ => P).prod ν))
    (f : Ω → Fin R → Fin n → Fin K) (hfm : Measurable f) (hfi : IndepFun (fun ω => (X ω, U ω)) f μ)
    (hf : ∀ ω r k, (univ.filter fun i => f ω r i = k).card = b)
    (e J : Ω → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss (U ω) ((univ.filter fun j => f ω r j ≠ f ω r i).val.map (X ω)) (X ω i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss (U ω) ((univ.filter fun j => f ω r j ≠ f ω r i).val.map (X ω)) ζ ∂P)
    (Rhat Rbar : Ω → ℝ) (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss (U ω) ((univ.filter fun j => f ω r j ≠ k).val.map (X ω)) ζ ∂P) / (R * K))
    (x : Ω → Fin R → Fin K → ℝ) (hx : ∀ ω r k, x ω r k = (∑ i with f ω r i = k, e ω r i) / b)
    (S2 Vhat : Ω → ℝ) (hS2 : ∀ ω, S2 ω = (∑ r, ∑ k, (x ω r k - (∑ s, ∑ l, x ω s l) / (R * K)) ^ 2) / (R * K - 1))
    (hVhat : ∀ ω, Vhat ω = n * (1 / (R * K) + 1 / (K - 1)) * S2 ω)
    (W : ℝ) (hW : W = n * ∫ ω, (∑ r, ((∑ k, x ω r k) / K - (∑ s, ∑ l, x ω s l) / (R * K)) ^ 2) / (R - 1) ∂μ) :
    ∃ D C : ℝ, (∀ r i, ∫ ω, J ω r i * J ω r i ∂μ = D) ∧
    (∀ r, (∑ i, ∑ j, ∫ ω, (if f ω r j ≠ f ω r i then J ω r i * J ω r j else 0) ∂μ) / n = C) ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] = D + C - (1 - 1 / R) * W ∧ Integrable Vhat μ ∧
    ∫ ω, Vhat ω ∂μ = (R * K + K - 1) * (R * ((K - 1) * D - C) + (R - 1) * W) / (R * (K - 1) * (R * K - 1)) ∧
    (Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, Vhat ω ∂μ ↔ C ≤ (K - 1) / (R * K) * D + (1 - 1 / R) * W) := by
  subst hL
  have hs : SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  have hF : ∀ ω, FoldSize (f ω) b := hf
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hnr : ((K * b : ℕ) : ℝ) = n := by rw [hn]
  have hn1 : (0 : ℝ) < n := by rw [hn]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := plan_means hs hb hXU hfm hfi hF
  simp only [hnr] at p3 p4
  have c : ∀ᵐ ω ∂μ, ∀ r k, rk loss P (tr (f ω) r k) (X ω, U ω) = ϑ := by
    have c1 : ∀ᵐ q ∂(Measure.pi fun _ : Fin n => P).prod ν, ∀ g : Fin R → Fin n → Fin K, FoldSize g b → ∀ r k, rk loss P (tr g r k) q = ϑ :=
      ae_all_iff.2 fun g => Filter.eventually_imp_distrib_left.2 fun hg => ae_all_iff.2 fun r => ae_all_iff.2 fun k =>
        risk_ae hrisk (hg.tr_card r k)
    filter_upwards [hXU.quasiMeasurePreserving.ae c1] with ω h using h (f ω) (hF ω)
  have y : ∀ᵐ ω ∂μ, ∀ r k, x ω r k = foldDev loss P b (f ω) r k (X ω, U ω) + ϑ := by
    filter_upwards [c] with ω h r k
    rw [hx]; simp only [he]
    exact fold_mean hb0 (hF ω) h r k
  have w : W = n * ∫ ω, (∑ r, ((∑ k, foldDev loss P b (f ω) r k (X ω, U ω)) / K
      - (∑ s, ∑ l, foldDev loss P b (f ω) s l (X ω, U ω)) / (R * K)) ^ 2) / (R - 1) ∂μ := by
    rw [hW]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [y] with ω h
    simp only [(shift_means hK0 hR0 h).1, (shift_means hK0 hR0 h).2, add_sub_add_right_eq_sub]
  have z : Vhat =ᵐ[μ] fun ω => n * (1 / (R * K) + 1 / (K - 1)) * ((∑ r, ∑ k, (foldDev loss P b (f ω) r k (X ω, U ω)
      - (∑ s, ∑ l, foldDev loss P b (f ω) s l (X ω, U ω)) / (R * K)) ^ 2) / (R * K - 1)) := by
    filter_upwards [y] with ω h
    rw [hVhat, hS2, (shift_means hK0 hR0 h).1]
    simp only [h, add_sub_add_right_eq_sub]
  obtain ⟨q1, q2, q3⟩ := means_moments hK hR p1 p3 p4 w
  have v : Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] = ov loss P ν ((K - 1) * b) ((K - 1) * b)
      + ((K - 1) * b : ℕ) * recip loss P ν ((K - 1) * b) ((K - 1) * b - b) - (1 - 1 / R) * W := by
    have d : (fun ω => √(n : ℝ) * (Rhat ω - Rbar ω))
        =ᵐ[μ] fun ω => √(n : ℝ) * ((∑ r, ∑ k, foldDev loss P b (f ω) r k (X ω, U ω)) / (R * K)) := by
      filter_upwards [c, y] with ω h h'
      have a1 : Rbar ω = ϑ := by
        rw [hRbar, Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ =>
          show ∫ ζ, loss (U ω) ((univ.filter fun j => f ω r j ≠ k).val.map (X ω)) ζ ∂P = ϑ from h r k]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      have a2 : Rhat ω = (∑ r, ∑ k, x ω r k) / (R * K) := by
        rw [hRhat, ← hnr]
        simp only [hx, ← Finset.sum_div, Finset.sum_fiberwise]
        push_cast; field_simp
      simp only [a1, a2, (shift_means hK0 hR0 h').1, add_sub_cancel_right]
    have i := fun r k => (p1 r k).integrable one_le_two
    have m0 : ∫ ω, √(n : ℝ) * ((∑ r, ∑ k, foldDev loss P b (f ω) r k (X ω, U ω)) / (R * K)) ∂μ = 0 := by
      rw [integral_const_mul, integral_div, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun k _ => i r k,
        Finset.sum_eq_zero fun r _ => by rw [integral_finsetSum _ fun k _ => i r k, Finset.sum_eq_zero fun k _ => p2 r k], zero_div, mul_zero]
    have m1 := (memLp_finsetSum univ fun r (_ : r ∈ univ) => memLp_finsetSum univ fun k (_ : k ∈ univ) => p1 r k)
    rw [variance_congr d, variance_of_integral_eq_zero ((m1.aestronglyMeasurable.aemeasurable.div_const _).const_mul _) m0, ← q1]
    simp only [mul_pow, Real.sq_sqrt hn1.le]
    rw [integral_const_mul]
  have g : ∫ ω, Vhat ω ∂μ = _ := (integral_congr_ae z).trans ((integral_const_mul _ _).trans q3)
  have j : ∀ ω r i, J ω r i = roundDev loss P (f ω) r i (X ω, U ω) := fun ω r i => by rw [hJ, he]; unfold roundDev held gl; rfl
  refine ⟨_, _, fun r i => ?_, fun r => ?_, v, (q2.const_mul _).congr z.symm, g, ?_⟩
  · simp only [j]
    refine choice_const (F := fun g q => roundDev loss P g r i q * roundDev loss P g r i q) hXU hfm hfi
      (fun ω => Ladder.int_mul (memLp_roundDev hs (hF ω) r i) (memLp_roundDev hs (hF ω) r i)) fun ω => ?_
    rw [pair_own hs (hF ω), ite_eq_left rfl, ite_eq_right fun h => h rfl, add_zero]
  · have t : ∀ ω i j, Integrable (fun q => if f ω r j ≠ f ω r i then roundDev loss P (f ω) r i q * roundDev loss P (f ω) r j q else 0)
        ((Measure.pi fun _ => P).prod ν) := fun ω i j => by
      split_ifs
      exacts [Ladder.int_mul (memLp_roundDev hs (hF ω) r i) (memLp_roundDev hs (hF ω) r j), integrable_zero _ _ _]
    have t' : ∀ i j, Integrable (fun ω => if f ω r j ≠ f ω r i then roundDev loss P (f ω) r i (X ω, U ω) * roundDev loss P (f ω) r j (X ω, U ω)
        else 0) μ := fun i j => memLp_one_iff_integrable.1 (choice_memLp
      (F := fun g q => if g r j ≠ g r i then roundDev loss P g r i q * roundDev loss P g r j q else 0) hXU hfm
      fun ω => memLp_one_iff_integrable.2 (t ω i j))
    simp only [j]
    rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => t' i j).symm,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t' i j,
      choice_const (F := fun g q => ∑ i, ∑ j, if g r j ≠ g r i then roundDev loss P g r i q * roundDev loss P g r j q else 0) hXU hfm hfi
        (fun ω => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t ω i j) fun ω => (fold_moments hs (hF ω) r).1, hnr]
    field_simp
  · rw [v, g]
    exact corrected_iff (by exact_mod_cast hK) (by exact_mod_cast hR)

/-- **The same for the balanced plans of `repeated_folds_ledger`.** `R ≥ 2` rounds of `K` folds in which each two folds of two different rounds have
exactly `a = b / K ≥ 1` rows in common. `D` and `C` are the numbers `D` and `C` of that ledger.
In the library: `corrected_t_any_plan`, `Balanced.te_card`. -/
theorem repeated_folds_corrected_t {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 1 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ϑ : ℝ) (hrisk : ∀ᵐ q ∂ν.prod (Measure.pi fun _ : Fin L => P), ∫ ζ, loss q.1 (univ.val.map q.2) ζ ∂P = ϑ)
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (Rhat Rbar : (Fin n → Z) × 𝒰 → ℝ) (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e ω r i) / (R * n))
    (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ k).val.map ω.1) ζ ∂P) / (R * K))
    (x : (Fin n → Z) × 𝒰 → Fin R → Fin K → ℝ) (hx : ∀ ω r k, x ω r k = (∑ i with f r i = k, e ω r i) / b)
    (S2 Vhat : (Fin n → Z) × 𝒰 → ℝ)
    (hS2 : ∀ ω, S2 ω = (∑ r, ∑ k, (x ω r k - (∑ s, ∑ l, x ω s l) / (R * K)) ^ 2) / (R * K - 1))
    (hVhat : ∀ ω, Vhat ω = n * (1 / (R * K) + 1 / (K - 1)) * S2 ω)
    (W : ℝ) (hW : W = n * ∫ ω, (∑ r, ((∑ k, x ω r k) / K - (∑ s, ∑ l, x ω s l) / (R * K)) ^ 2) / (R - 1) ∂(Measure.pi fun _ => P).prod ν) :
    ∃ D C : ℝ, (∀ r i, ∫ ω, J ω r i * J ω r i ∂(Measure.pi fun _ => P).prod ν = D) ∧
    (∀ r, (∑ i, ∑ j with f r j ≠ f r i, ∫ ω, J ω r i * J ω r j ∂(Measure.pi fun _ => P).prod ν) / n = C) ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν] = D + C - (1 - 1 / R) * W ∧
    Integrable Vhat ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν
      = (R * K + K - 1) * (R * ((K - 1) * D - C) + (R - 1) * W) / (R * (K - 1) * (R * K - 1)) ∧
    (Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν] ≤ ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν
      ↔ C ≤ (K - 1) / (R * K) * D + (1 - 1 / R) * W) := by
  subst hb
  have hB : Balanced f a := hf
  obtain ⟨D, C, h1, h2, h3⟩ := corrected_t_any_plan ((Measure.pi fun _ => P).prod ν) P ν K R (K * a) n L hK (by omega)
    (Nat.mul_pos (by omega) (by omega)) hn hL loss hmeas hsq ϑ hrisk Prod.fst Prod.snd (MeasurePreserving.id _) (fun _ => f) measurable_const
    (indepFun_const_right _ _) (fun _ r k => hB.te_card hR r k) e J he hJ Rhat Rbar hRhat hRbar x hx S2 Vhat hS2 hVhat W hW
  refine ⟨D, C, h1, fun r => ?_, h3⟩
  rw [← h2 r]
  refine congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

end DoubleDifference
