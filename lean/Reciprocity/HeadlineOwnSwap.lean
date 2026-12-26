import Reciprocity.OwnReadings
import Reciprocity.OwnCurve
import Reciprocity.HeadlineSwap
/-! # Headline: a second split when every fit draws its own randomness

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl glL

section Swap
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {K b β : ℕ}
  {s : Finset (Fin K × Fin b)} {l : Fin K → List (Fin K × Fin b)} {l' : List (Fin K × Fin b)}

/-- The reading of one more fit with its own seed, for a fixed second split. -/
theorem own_swap_mean (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hQ : IsMean T κ Q) (hK : 1 ≤ K) (hβ : K * β = b) (hβ2 : 2 ≤ β)
    (hs : ∀ k, (s.filter fun q => q.1 = k).card = β) (hl : ∀ k, (l k : Multiset (Fin K × Fin b)) = (outFold K b k).val)
    (hl' : (l' : Multiset (Fin K × Fin b)) = (univ \ s).val) :
    Integrable (fun w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => (∑ k, svar (s.filter fun q => q.1 = k) fun p =>
      foldFit T k w.2 ((l k).map w.1) (w.1 p) - newFit K T w.2 (l'.map w.1) (w.1 p)) / K)
        ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) ∧
    ∫ w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)), (∑ k, svar (s.filter fun q => q.1 = k) fun p =>
        foldFit T k w.2 ((l k).map w.1) (w.1 p) - newFit K T w.2 (l'.map w.1) (w.1 p)) / K ∂(Measure.pi fun _ => P).prod (seedLaw ν κ K)
      = 2 * (ownD T P (ν.prod κ) ((K - 1) * b) - ov Q P ν ((K - 1) * b) ((K - 1) * b - (b - β))) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have r := fun k : Fin K => two_readingL (B := s.filter fun q => q.1 = k) (h.foldFit k) (h.newFit (K := K)) (hl k) hl' (card_outFold k)
    (card_new hK hβ hs) (by rw [hs k]; exact hβ2) (fun p hp hp' => mem_outFold.1 hp' (Finset.mem_filter.1 hp).2)
    fun p hp hp' => (Finset.mem_sdiff.1 hp').2 (Finset.mem_filter.1 hp).1
  have v := fun k : Fin K => (r k).2.trans
    (own_diff_eq h hQ (hl k) hl' (card_outFold k) (card_new hK hβ hs) (card_shared hK hβ hs k) k)
  refine ⟨(integrable_finsetSum _ fun k _ => (r k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (r k).1, Finset.sum_congr rfl fun k _ => v k, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  field_simp

end Swap

/-- **A second split never gives too short an error bar on average, for every randomised learner.** Here `loss (u, w) l z` is the loss at
the row `z` of the model trained on the list of rows `l`. The model may depend on the order of the list, as with minibatches or the
bootstrap. The seed `u` is shared by all fits; `w` is the randomness that every fit draws afresh: `w k` for the model of fold `k` and `w'`
for the model of the second split. The one symmetry that is assumed is `hsym`: the loss averaged over the fresh randomness does not
depend on the order in which the training rows are listed. (`w` with a single value gives one common seed and a symmetric learner; `u`
with a single value gives fits that share nothing but rows.) The loss is square integrable at training size `L = (K - 1) b`. `ord`
is any fixed way to list a set of rows. `N v` is a new held-out set that takes `b / K` rows from every old fold, drawn independently of
the data and of the seeds. `e` is the usual held-out loss, `e'` the loss of the new model, `Dhat` the average within-fold sample variance
of `e`, and `Shat` is `L / (2 h)`, with `h = b - b / K`, times the average over the folds of the sample variance of `e - e'` on the rows
that both models have not seen. `D` is the second moment of the centred loss of one model at a new row, and `R c` the covariance, at one
new row, of the centred losses of two models that share `u` and exactly `c` of their `L` training rows and draw their own `w`. Then
`Dhat + Shat` is integrable, the mean of `Dhat` is `D`, the mean of `Shat` is `L / h` times `D - R (L - h)`, and the mean of the sum is at
least the variance of `√n (Rhat - Rbar)`. No stability is assumed. In the library: `own_swap_mean`, `own_dhat_mean`,
`own_cv_var_forget`, `gap_le`. -/
theorem swap_never_short_own_seeds {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
    (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b) (hh : h = b - b / K)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 × 𝒲 → List Z → Z → ℝ) (hg : ∀ s l z, g s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (D : ℝ) (hD : D = ∫ q : (𝒰 × 𝒲) × (Fin L → Z) × Z, g q.1 (List.ofFn q.2.1) q.2.2 ^ 2
        ∂(ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × ((Fin (L - c) → Z) × 𝒲) × ((Fin (L - c) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))])
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱))
    (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod κ)).prod ρ))
    (e e' : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u w w' v p, e (x, (u, w, w'), v) p = loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (he' : ∀ x u w w' v p, e' (x, (u, w, w'), v) p = loss (u, w') ((ord (univ \ N v)).map x) (x p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u w w' v, Rbar (x, (u, w, w'), v)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ x s v, Shat (x, s, v) = L / (2 * h) * ((∑ k, (∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) p - e' (x, s, v) p
        - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) q - e' (x, s, v) q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1)) / K)) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ ∫ ω, Dhat ω ∂μ = D ∧ ∫ ω, Shat ω ∂μ = L / h * (D - R (L - h)) ∧
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  subst hL hh hμ
  have hs : SqAtL loss P (ν.prod κ) ((K - 1) * b) := ⟨hmeas, hsq⟩
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  obtain rfl : g = glL loss P := by funext u S z; rw [hg, glL_eq]
  have eD0 : D = ownD loss P (ν.prod κ) ((K - 1) * b) := hD
  have eR : ∀ c ≤ (K - 1) * b, R c = ov Q P ν ((K - 1) * b) c := fun c hc => by rw [hR c]; exact own_cov hs hQ hc
  have hl : ∀ k : Fin K, (ord (outFold K b k) : Multiset (Fin K × Fin b)) = (outFold K b k).val := fun k => hord _
  have hβ : K * (b / K) = b := Nat.mul_div_cancel' hKb
  have hK1 : 1 ≤ K := by omega
  have hb2 : 2 ≤ b := hb.trans (Nat.div_le_self b K)
  have hlt : b / K < b := Nat.div_lt_self (by omega) (by omega)
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at he hRbar
  have he1 : ∀ ω p, e ω p = foldFit loss p.1 ω.2.1 ((ord (outFold K b p.1)).map ω.1) (ω.1 p) :=
    fun ω p => he ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 p
  have he2 : ∀ ω p, e' ω p = newFit K loss ω.2.1 ((ord (univ \ N ω.2.2)).map ω.1) (ω.1 p) :=
    fun ω p => he' ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 p
  have hRb : ∀ ω, Rbar ω = (∑ k, ∫ ζ, foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) ζ ∂P) / K :=
    fun ω => hRbar ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2
  -- the within part
  obtain ⟨d1, d2⟩ := own_dhat_mean hs hK1 hb2 hl
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) (ω.1 p)) / K :=
    fun ω => by rw [hDhat]; simp only [svar_foldRows, he1]
  have D1 : Integrable Dhat ((Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)
      = ownD loss P (ν.prod κ) ((K - 1) * b) := by
    simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the new model
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) → ℝ, ∀ s w, F s w =
      ((K - 1) * b : ℕ) / (2 * (b - b / K : ℕ)) * ((∑ k, svar (s.filter fun q => q.1 = k) fun p =>
        foldFit loss k w.2 ((ord (outFold K b k)).map w.1) (w.1 p) - newFit K loss w.2 ((ord (univ \ s)).map w.1) (w.1 p)) / K) :=
    ⟨_, fun _ _ => rfl⟩
  have r := fun v => own_swap_mean hs hQ hK1 hβ hb (hN v) hl (hord (univ \ N v))
  have F1 : ∀ v, Integrable (F (N v)) ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) := fun v =>
    ((r v).1.const_mul _).congr (Filter.Eventually.of_forall fun w => (hF (N v) w).symm)
  have hh0 : (0 : ℝ) < ((b - b / K : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - b / K by omega)
  have F2 : ∀ v, ∫ w, F (N v) w ∂(Measure.pi fun _ => P).prod (seedLaw ν κ K) = ((K - 1) * b : ℕ) / (b - b / K : ℕ)
      * (ownD loss P (ν.prod κ) ((K - 1) * b) - ov Q P ν ((K - 1) * b) ((K - 1) * b - (b - b / K))) := fun v => by
    simp only [hF]
    rw [integral_const_mul, (r v).2]
    field_simp
  have eF : ∀ ω, Shat ω = F (N ω.2.2) (ω.1, ω.2.1) := fun ω => by
    rw [show Shat ω = Shat (ω.1, ω.2.1, ω.2.2) from rfl, hShat, hF]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have c : ∀ p ∈ (N ω.2.2).filter (fun q => q.1 = k), e (ω.1, ω.2.1, ω.2.2) p - e' (ω.1, ω.2.1, ω.2.2) p
        = foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) (ω.1 p)
          - newFit K loss ω.2.1 ((ord (univ \ N ω.2.2)).map ω.1) (ω.1 p) := fun p hp => by
      rw [he1, he2, (Finset.mem_filter.1 hp).2]
    rw [← svar_congr c]
    unfold svar
    rw [hN]
  obtain ⟨m1, m2, -⟩ := mix (μ₁ := Measure.pi fun _ : Fin K × Fin b => P) (μ₂ := seedLaw ν κ K) (ρ := ρ) hNm F1
  have S1 : Integrable Shat ((Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)) :=
    m1.congr (Filter.Eventually.of_forall fun ω => (eF ω).symm)
  have S2 : ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ) = ((K - 1) * b : ℕ) / (b - b / K : ℕ)
      * (ownD loss P (ν.prod κ) ((K - 1) * b) - ov Q P ν ((K - 1) * b) ((K - 1) * b - (b - b / K))) := by
    simp only [eF]
    rw [m2]
    simp only [F2, integral_const, probReal_univ, one_smul]
  refine ⟨D1.add S1, D2.trans eD0.symm, by rw [eD0, eR _ (Nat.sub_le _ _)]; exact S2, ?_⟩
  rw [integral_add D1 S1, D2, S2]
  simp only [hRhat, hRb, he1]
  rw [own_cv_var_forget hs hQ hK1 (by omega) hl]
  have g1 := gap_le (hs.mean hQ) hK (by omega) (t := b - b / K) (by omega) (Nat.sub_le _ _)
  have g2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (own_mean_le hs hQ) (ov Q P ν ((K - 1) * b) ((K - 1) * b - (b - b / K))))
    (div_nonneg (Nat.cast_nonneg ((K - 1) * b)) hh0.le)
  linarith

end Reciprocity
