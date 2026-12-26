import Reciprocity.Mix
import Reciprocity.Bridge
/-! # Headline: one more fit from a second split never makes the error bar too short on average

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl

section Swap
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K b β : ℕ} {s : Finset (Fin K × Fin b)}

/-- A held-out set that takes `β` rows from every fold has `K β` rows. -/
lemma card_balanced (hs : ∀ k, (s.filter fun q => q.1 = k).card = β) : s.card = K * β := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _),
    Finset.sum_congr rfl fun k _ => hs k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma card_new (_hK : 1 ≤ K) (hβ : K * β = b) (hs : ∀ k, (s.filter fun q => q.1 = k).card = β) :
    ((univ : Finset (Fin K × Fin b)) \ s).card = (K - 1) * b := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_balanced hs, hβ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.sub_mul, one_mul]

/-- The new model and the model of fold `k` share all but `b - β` of their rows. -/
lemma card_shared (_hK : 1 ≤ K) (hβ : K * β = b) (hs : ∀ k, (s.filter fun q => q.1 = k).card = β) (k : Fin K) :
    (outFold K b k ∩ ((univ : Finset (Fin K × Fin b)) \ s)).card = (K - 1) * b - (b - β) := by
  have e : outFold K b k ∩ ((univ : Finset (Fin K × Fin b)) \ s) = outFold K b k \ (s.filter fun q => q.1 ≠ k) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, mem_outFold]
    tauto
  have h1 : (s.filter fun q => q.1 ≠ k) ⊆ outFold K b k := fun p hp => mem_outFold.2 (Finset.mem_filter.1 hp).2
  have h2 := Finset.card_filter_add_card_filter_not (s := s) (fun q => q.1 = k)
  rw [hs k, card_balanced hs, hβ] at h2
  rw [e, Finset.card_sdiff_of_subset h1, card_outFold]
  have h3 : (s.filter fun q => q.1 ≠ k).card = b - β := by
    have : (s.filter fun q => q.1 ≠ k) = s.filter fun q => ¬ q.1 = k := rfl
    rw [this]; omega
  rw [h3]

/-- The reading of one more fit, for a fixed second split. -/
theorem swap_mean (h : SqAt T P ν ((K - 1) * b)) (hK : 1 ≤ K) (hβ : K * β = b) (hβ2 : 2 ≤ β)
    (hs : ∀ k, (s.filter fun q => q.1 = k).card = β) :
    Integrable (fun w : (Fin K × Fin b → Z) × 𝒰 => (∑ k, svar (s.filter fun q => q.1 = k) fun p =>
      T w.2 ((outFold K b k).val.map w.1) (w.1 p) - T w.2 ((univ \ s).val.map w.1) (w.1 p)) / K) ((Measure.pi fun _ => P).prod ν) ∧
    ∫ w : (Fin K × Fin b → Z) × 𝒰, (∑ k, svar (s.filter fun q => q.1 = k) fun p =>
      T w.2 ((outFold K b k).val.map w.1) (w.1 p) - T w.2 ((univ \ s).val.map w.1) (w.1 p)) / K ∂(Measure.pi fun _ => P).prod ν
      = 2 * (ov T P ν ((K - 1) * b) ((K - 1) * b) - ov T P ν ((K - 1) * b) ((K - 1) * b - (b - β))) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have r := fun k : Fin K => two_reading (B := s.filter fun q => q.1 = k) h h (card_outFold k) (card_new hK hβ hs)
    (by rw [hs k]; exact hβ2) (fun p hp hp' => mem_outFold.1 hp' (Finset.mem_filter.1 hp).2)
    fun p hp hp' => (Finset.mem_sdiff.1 hp').2 (Finset.mem_filter.1 hp).1
  have v := fun k : Fin K => (r k).2.trans (diff_sq h (card_outFold k) (card_new hK hβ hs) (card_shared hK hβ hs k))
  refine ⟨(integrable_finsetSum _ fun k _ => (r k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (r k).1, Finset.sum_congr rfl fun k _ => v k, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  field_simp

end Swap

/-- **A second split never gives too short an error bar on average.** The learner `loss u S z` is symmetric in its training rows `S`,
uses one seed `u` for all fits, and is square integrable at training size `L = (K - 1) b`. After `K`-fold cross-validation the rows
are split once more, independently of the data and of the seed: `N v` is a new held-out set that takes `b / K` rows from every old fold.
One more model is trained on the other `L` rows. `e ω p` is the usual held-out loss at the row `p`, `e' ω p` the loss of the new model.
`Dhat` is the usual variance estimate, the average within-fold sample variance of `e`. `Shat` is `L / (2 h)`, with `h = b - b / K`, times
the average over the folds of the sample variance of `e - e'` on the rows that both models have not seen. Then `Dhat + Shat` is
integrable. Let `R c` be the covariance at a new row of the centred losses of two models that share `c` training rows. The mean of
`Dhat` is `R L`, the mean of `Shat` is `L / h` times the drop of `R` over its last `h` steps, and the mean of the sum is at least the variance of
`√n (Rhat - Rbar)`. No stability is assumed and the law of the second split is arbitrary.
In the library: `swap_mean`, `dhat_mean`, `gap_le`. -/
theorem swap_never_short {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b) (hh : h = b - b / K)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ ω, Shat ω = L / (2 * h) * ((∑ k, (∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω p - e' ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω q - e' ω q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1)) / K)) :
    Integrable (fun ω => Dhat ω + Shat ω) ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = R L ∧
    ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = L / h * (R L - R (L - h)) ∧
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod (ν.prod ρ)]
      ≤ ∫ ω, (Dhat ω + Shat ω) ∂(Measure.pi fun _ => P).prod (ν.prod ρ) := by
  subst hL hh
  have hs : SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  obtain rfl : g = gl loss P := by funext u S z; rw [hg]; unfold gl; rfl
  have eR : ∀ c, R c = ov loss P ν ((K - 1) * b) c := fun c => by rw [hR c]; exact cov_eq_ov loss P ν _ c
  have hβ : K * (b / K) = b := Nat.mul_div_cancel' hKb
  have hK1 : 1 ≤ K := by omega
  have hb2 : 2 ≤ b := hb.trans (Nat.div_le_self b K)
  have hlt : b / K < b := Nat.div_lt_self (by omega) (by omega)
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at he hRbar
  -- the within part
  obtain ⟨d1, d2⟩ := dhat_mean hs hK1 hb2
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => loss ω.2.1 ((outFold K b k).val.map ω.1) (ω.1 p)) / K := fun ω => by
    rw [hDhat]; simp only [svar_foldRows, he]
  have D1 : Integrable Dhat ((Measure.pi fun _ => P).prod (ν.prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = ov loss P ν ((K - 1) * b) ((K - 1) * b) := by
    simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the new model
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × 𝒰 → ℝ, ∀ s w, F s w =
      ((K - 1) * b : ℕ) / (2 * (b - b / K : ℕ)) * ((∑ k, svar (s.filter fun q => q.1 = k) fun p =>
        loss w.2 ((outFold K b k).val.map w.1) (w.1 p) - loss w.2 ((univ \ s).val.map w.1) (w.1 p)) / K) := ⟨_, fun _ _ => rfl⟩
  have r := fun v => swap_mean hs hK1 hβ hb (hN v)
  have F1 : ∀ v, Integrable (F (N v)) ((Measure.pi fun _ => P).prod ν) := fun v =>
    ((r v).1.const_mul _).congr (Filter.Eventually.of_forall fun w => (hF (N v) w).symm)
  have F2 : ∀ v, ∫ w, F (N v) w ∂(Measure.pi fun _ => P).prod ν = ((K - 1) * b : ℕ) / (b - b / K : ℕ)
      * (ov loss P ν ((K - 1) * b) ((K - 1) * b) - ov loss P ν ((K - 1) * b) ((K - 1) * b - (b - b / K))) := fun v => by
    simp only [hF]
    rw [integral_const_mul, (r v).2]
    have : ((b - b / K : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show b - b / K ≠ 0 by omega)
    field_simp
  have eF : ∀ ω, Shat ω = F (N ω.2.2) (ω.1, ω.2.1) := fun ω => by
    rw [hShat, hF]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have c : ∀ p ∈ (N ω.2.2).filter (fun q => q.1 = k), e ω p - e' ω p
        = loss ω.2.1 ((outFold K b k).val.map ω.1) (ω.1 p) - loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p) := fun p hp => by
      rw [he, he', (Finset.mem_filter.1 hp).2]
    rw [← svar_congr c]
    unfold svar
    rw [hN]
  obtain ⟨m1, m2, -⟩ := mix (μ₁ := Measure.pi fun _ : Fin K × Fin b => P) (μ₂ := ν) (ρ := ρ) hNm F1
  have S1 : Integrable Shat ((Measure.pi fun _ => P).prod (ν.prod ρ)) := m1.congr (Filter.Eventually.of_forall fun ω => (eF ω).symm)
  have S2 : ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = ((K - 1) * b : ℕ) / (b - b / K : ℕ)
      * (ov loss P ν ((K - 1) * b) ((K - 1) * b) - ov loss P ν ((K - 1) * b) ((K - 1) * b - (b - b / K))) := by
    simp only [eF]
    rw [m2]
    simp only [F2, integral_const, probReal_univ, one_smul]
  refine ⟨D1.add S1, by rw [D2, eR], by rw [S2, eR, eR], ?_⟩
  rw [integral_add D1 S1, D2, S2]
  simp only [hRhat, hRbar, he]
  rw [cv_var_forget hs hK1 (by omega)]
  have := gap_le hs hK (by omega) (t := b - b / K) (by omega) (Nat.sub_le _ _)
  linarith

end Reciprocity
