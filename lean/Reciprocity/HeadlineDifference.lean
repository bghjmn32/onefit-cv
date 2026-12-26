import Reciprocity.HeadlineSwap
/-! # Headline: one more fit for the difference of two learners

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Raw
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ} {ι : Type*} [Fintype ι]

/-- For almost every sample and seed the loss of the model trained on the rows `A` is integrable over a fresh row. -/
lemma SqAt.raw_ae (h : SqAt T P ν n) (A : Finset ι) (hA : A.card = n) :
    ∀ᵐ w : (ι → Z) × 𝒰 ∂(Measure.pi fun _ : ι => P).prod ν, Integrable (T w.2 (A.val.map w.1)) P := by
  have mp : MeasurePreserving (fun q : (ι → Z) × (𝒰 × Z) => (q.2.1, (q.1 ∘ enum A hA, q.2.2)))
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) :=
    (mp_left_comm (Measure.pi fun _ : Fin n => P) ν P).comp
      ((PriceOfTable.mp_comp_inj P (enum_injective A hA)).prod (MeasurePreserving.id (ν.prod P)))
  have i := ((mp.integrable_comp_of_integrable (h.sq.integrable one_le_two)))
  filter_upwards [((measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P).integrable_comp_of_integrable i).prod_right_ae] with w hw
  have e : ∀ z, T w.2 (rows (w.1 ∘ enum A hA)) z = T w.2 (A.val.map w.1) z := fun z => by rw [rows_enum]
  exact hw.congr (Filter.Eventually.of_forall e)

/-- The deviation of the cross-validation average from the mean risk of the fold models is square integrable. -/
lemma SqAt.dev_sq {K b : ℕ} (h : SqAt T P ν ((K - 1) * b)) (hK : 1 ≤ K) (hb : 1 ≤ b) :
    MemLp (fun q : (Fin K × Fin b → Z) × 𝒰 => (∑ p, T q.2 ((outFold K b p.1).val.map q.1) (q.1 p)) / (K * b)
      - (∑ k, ∫ ζ, T q.2 ((outFold K b k).val.map q.1) ζ ∂P) / K) 2 ((Measure.pi fun _ => P).prod ν) := by
  have h2 : ∀ p ∈ (univ : Finset (Fin K × Fin b)), MemLp (Reciprocity.held T P (outFold K b p.1) p) 2 ((Measure.pi fun _ => P).prod ν) :=
    fun p _ => (h.held (card_outFold _) (notMem_own p)).2
  refine ((memLp_finsetSum _ h2).const_mul ((K : ℝ) * b)⁻¹).ae_eq (Filter.Eventually.of_forall fun q => ?_)
  exact ((cv_dev hK hb q).trans (div_eq_inv_mul _ _)).symm

end Raw

/-- **The reading of one more fit, for the difference of two learners.** Two learners `lossA` and `lossB` are run on the same `K` folds, each
symmetric in its training rows and square integrable at training size `L = (K - 1) b`. They read one random element `u`, whose law is
arbitrary, so the two learners may use the same seed, independent seeds or dependent ones. After the cross-validation the rows are split once
more, independently of the data and of the seeds: `N v` is a new held-out set that takes `b / K` rows from every old fold, and each learner
is trained once more on the other `L` rows. `e` is the difference of the two held-out losses at a row, `e'` the difference of the losses of
the two new models. `Δhat` is the average of `e`, and `Δbar` the difference of the mean true risks of the `K` models of each learner.
`Dhat` is the average within-fold sample variance of `e`, and `Ghat` the average over the folds of half the sample variance of `e - e'` on
the `b / K` rows that no model involved has seen. Then `Δhat - Δbar` is square integrable, `Dhat + K * Ghat` is integrable, and the mean of
`Dhat + K * Ghat` is at least the variance of `√n (Δhat - Δbar)`: on average the reading for the difference is not below the true variance
of the difference. No stability is assumed.
In the library: `swap_never_short`, applied to `lossA - lossB`. -/
theorem swap_never_short_difference {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b)
    (lossA lossB : 𝒰 → Multiset Z → Z → ℝ)
    (hmeasA : Measurable fun q : 𝒰 × (Fin L → Z) × Z => lossA q.1 (univ.val.map q.2.1) q.2.2)
    (hmeasB : Measurable fun q : 𝒰 × (Fin L → Z) × Z => lossB q.1 (univ.val.map q.2.1) q.2.2)
    (hsqA : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => lossA q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (hsqB : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => lossB q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = lossA ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)
      - lossB ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = lossA ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p) - lossB ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Δhat Δbar Dhat Ghat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hΔhat : ∀ ω, Δhat ω = (∑ p, e ω p) / (K * b))
    (hΔbar : ∀ ω, Δbar ω = (∑ k, ∫ ζ, lossA ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K
      - (∑ k, ∫ ζ, lossB ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hGhat : ∀ ω, Ghat ω = (∑ k, (∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω p - e' ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω q - e' ω q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1) / 2) / K) :
    MemLp (fun ω => Δhat ω - Δbar ω) 2 ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    Integrable (fun ω => Dhat ω + K * Ghat ω) ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    Var[fun ω => √((K : ℝ) * b) * (Δhat ω - Δbar ω); (Measure.pi fun _ => P).prod (ν.prod ρ)]
      ≤ ∫ ω, (Dhat ω + K * Ghat ω) ∂(Measure.pi fun _ => P).prod (ν.prod ρ) := by
  have hsA : SqAt lossA P ν ((K - 1) * b) := hL ▸ ⟨hmeasA, hsqA⟩
  have hsB : SqAt lossB P ν ((K - 1) * b) := hL ▸ ⟨hmeasB, hsqB⟩
  have hβ : K * (b / K) = b := Nat.mul_div_cancel' hKb
  have hlt : b / K < b := Nat.div_lt_self (by have := hb.trans (Nat.div_le_self b K); omega) (by omega)
  -- the coefficient of the reading
  have co : (L : ℝ) / (2 * (b - b / K : ℕ)) = K / 2 := by
    have h1 : ((b - b / K : ℕ) : ℝ) = (K - 1) * (b / K : ℕ) := by
      rw [Nat.cast_sub hlt.le]; nth_rewrite 1 [← hβ]; push_cast; ring
    have h2 : (L : ℝ) = (K - 1) * (K * (b / K : ℕ)) := by
      rw [hL, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; nth_rewrite 1 [← hβ]; push_cast; ring
    have h3 : (0 : ℝ) < ((b / K : ℕ) : ℝ) := by exact_mod_cast (show 0 < b / K by omega)
    have h4 : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [h1, h2]; field_simp
  obtain ⟨a1, -, -, a4⟩ := swap_never_short P ν ρ K b L (b - b / K) hK hKb hb hL rfl (fun u S z => lossA u S z - lossB u S z)
    (hmeasA.sub hmeasB) (hsqA.sub hsqB) _ (fun _ _ _ => rfl) _ (fun _ => rfl) N hNm hN e e' he he' Δhat
    (fun ω => (∑ k, ∫ ζ, (lossA ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ
      - lossB ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ) ∂P) / K)
    Dhat (fun ω => K * Ghat ω) hΔhat (fun _ => rfl) hDhat fun ω => by
      rw [co, hGhat, ← Finset.sum_div]; ring
  -- the difference of the mean risks
  have f := mp_forget (μ₁ := Measure.pi fun _ : Fin K × Fin b => P) (μ₂ := ν) (ρ := ρ)
  have r : ∀ᵐ ω ∂(Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod ρ), ∀ k : Fin K,
      Integrable (lossA ω.2.1 ((outFold K b k).val.map ω.1)) P ∧ Integrable (lossB ω.2.1 ((outFold K b k).val.map ω.1)) P :=
    ae_all_iff.2 fun k => (f.quasiMeasurePreserving.ae (hsA.raw_ae _ (card_outFold k))).and
      (f.quasiMeasurePreserving.ae (hsB.raw_ae _ (card_outFold k)))
  have E : (fun ω => Δhat ω - Δbar ω) =ᵐ[(Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod ρ)] fun ω => Δhat ω
      - (∑ k, ∫ ζ, (lossA ω.2.1 ((outFold K b k).val.map ω.1) ζ - lossB ω.2.1 ((outFold K b k).val.map ω.1) ζ) ∂P) / K := by
    filter_upwards [r] with ω hω
    rw [hΔbar, ← sub_div, ← Finset.sum_sub_distrib]
    exact congrArg (fun s => Δhat ω - s / K) (Finset.sum_congr rfl fun k _ => (integral_sub (hω k).1 (hω k).2).symm)
  have hs : SqAt (fun u S z => lossA u S z - lossB u S z) P ν ((K - 1) * b) := ⟨hsA.meas.sub hsB.meas, hsA.sq.sub hsB.sq⟩
  refine ⟨(memLp_congr_ae E).2 ?_, a1, le_trans (le_of_eq (variance_congr ?_)) a4⟩
  · refine ((hs.dev_sq (by omega) (by omega)).comp_measurePreserving f).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
    show _ = Δhat ω - _
    rw [hΔhat, Finset.sum_congr rfl fun p _ => he ω p]
    rfl
  · filter_upwards [E] with ω hω
    exact congrArg (fun a => √((K : ℝ) * b) * a) hω

end Reciprocity
