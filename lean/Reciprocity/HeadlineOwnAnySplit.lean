import Reciprocity.OwnReadings
/-! # Headline: any second split

One more fit from a second split of the rows that need not be balanced over the first one. The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl glL

section Split
variable {K b : ℕ} {s : Finset (Fin K × Fin b)}

lemma card_split (hs : s.card = b) : ((univ : Finset (Fin K × Fin b)) \ s).card = (K - 1) * b := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hs, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.sub_mul, one_mul]

/-- The new model and the model of fold `k` share all but `b - β` rows, where `β` is the number of rows that both hold out. -/
lemma card_split_shared (hs : s.card = b) (k : Fin K) :
    (outFold K b k ∩ ((univ : Finset (Fin K × Fin b)) \ s)).card = (K - 1) * b - (b - (s.filter fun q => q.1 = k).card) := by
  have e : outFold K b k ∩ ((univ : Finset (Fin K × Fin b)) \ s) = outFold K b k \ (s.filter fun q => ¬ q.1 = k) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, mem_outFold]
    tauto
  have h1 : (s.filter fun q => ¬ q.1 = k) ⊆ outFold K b k := fun p hp => mem_outFold.2 (Finset.mem_filter.1 hp).2
  have h2 := Finset.card_filter_add_card_filter_not (s := s) (fun q => q.1 = k)
  rw [e, Finset.card_sdiff_of_subset h1, card_outFold]
  omega

variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {l l' : List (Fin K × Fin b)}

/-- What one fold reads, for a fixed second split: at least the omitted covariance. -/
theorem own_split_fold (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hQ : IsMean T κ Q) (hK : 2 ≤ K) (hs : s.card = b) {k : Fin K} {β : ℕ}
    (hβ : (s.filter fun q => q.1 = k).card = β) (hβ2 : 2 ≤ β) (hβb : β < b) (hl : (l : Multiset (Fin K × Fin b)) = (outFold K b k).val)
    (hl' : (l' : Multiset (Fin K × Fin b)) = (univ \ s).val) :
    Integrable (fun w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => svar (s.filter fun q => q.1 = k) fun p =>
      foldFit T k w.2 (l.map w.1) (w.1 p) - newFit K T w.2 (l'.map w.1) (w.1 p)) ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) ∧
    ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b) ≤ ((K - 1) * b : ℕ) / (2 * ((b : ℝ) - β))
      * ∫ w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)), svar (s.filter fun q => q.1 = k) (fun p =>
        foldFit T k w.2 (l.map w.1) (w.1 p) - newFit K T w.2 (l'.map w.1) (w.1 p)) ∂(Measure.pi fun _ => P).prod (seedLaw ν κ K) := by
  obtain ⟨r1, r2⟩ := two_readingL (B := s.filter fun q => q.1 = k) (h.foldFit k) (h.newFit (K := K)) hl hl' (card_outFold k)
    (card_split hs) (by rw [hβ]; exact hβ2) (fun p hp hp' => mem_outFold.1 hp' (Finset.mem_filter.1 hp).2)
    fun p hp hp' => (Finset.mem_sdiff.1 hp').2 (Finset.mem_filter.1 hp).1
  have c := card_split_shared hs k
  rw [hβ] at c
  refine ⟨r1, ?_⟩
  rw [r2, own_diff_eq h hQ hl hl' (card_outFold k) (card_split hs) c k]
  have g1 := gap_le (h.mean hQ) hK (by omega) (t := b - β) (by omega) (Nat.sub_le _ _)
  have h0 : (0 : ℝ) < ((b - β : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - β by omega)
  have g2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (own_mean_le h hQ) (ov Q P ν ((K - 1) * b) ((K - 1) * b - (b - β))))
    (div_nonneg (Nat.cast_nonneg ((K - 1) * b)) h0.le)
  refine (g1.trans g2).trans (le_of_eq ?_)
  rw [← Nat.cast_sub hβb.le]
  field_simp

end Split

/-- **Any second split of the rows.** The setting is that of `swap_never_short_own_seeds`: the model may depend on the order of its training
rows, `u` is shared by all fits, every fit draws its own `w`, and only the loss averaged over `w` is assumed not to depend on the order
(`hsym`). (`w` with a single value gives one common seed and a symmetric learner.) The number of folds need not divide the fold size and
the second split need not be balanced over the first: `N v` is any new held-out set of `b` rows, drawn independently of the data and of
the seeds, for instance one fold of an ordinary second round of `K`-fold cross-validation. It has `β (N v) k` rows in the old fold `k`,
and the new model shares all but `b - β (N v) k` training rows with the model of this fold. `Shat` is a weighted average over the old
folds of `L / (2 (b - β))` times the sample variance of `e - e'` on the `β` rows that both models have not seen. The weights `r` are
nonnegative, sum to one, may depend on the split, and vanish for folds with `β < 2` or `β = b`. Then `Dhat + Shat` is integrable and its
mean is at least the variance of `√n (Rhat - Rbar)`. No stability is assumed. In the library: `own_split_fold`, `own_dhat_mean`,
`own_cv_var_forget`, `gap_le`. -/
theorem any_second_split_never_short_own_seeds {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒱] (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (κ : Measure 𝒲) [IsProbabilityMeasure κ] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hN : ∀ v, (N v).card = b)
    (β : Finset (Fin K × Fin b) → Fin K → ℕ) (hβ : ∀ s k, β s k = (s.filter fun q => q.1 = k).card)
    (r : Finset (Fin K × Fin b) → Fin K → ℝ) (hr0 : ∀ v k, 0 ≤ r (N v) k) (hr1 : ∀ v, ∑ k, r (N v) k = 1)
    (hr : ∀ v k, r (N v) k ≠ 0 → 2 ≤ β (N v) k ∧ β (N v) k < b)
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
    (hShat : ∀ x s v, Shat (x, s, v) = ∑ k, r (N v) k * (L / (2 * ((b : ℝ) - β (N v) k))
        * ((∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) p - e' (x, s, v) p
          - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, s, v) q - e' (x, s, v) q)) / β (N v) k) ^ 2) / ((β (N v) k : ℝ) - 1)))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  subst hL hμ
  have hs : SqAtL loss P (ν.prod κ) ((K - 1) * b) := ⟨hmeas, hsq⟩
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  have hl : ∀ k : Fin K, (ord (outFold K b k) : Multiset (Fin K × Fin b)) = (outFold K b k).val := fun k => hord _
  have hK1 : 1 ≤ K := by omega
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at he hRbar
  have he1 : ∀ ω p, e ω p = foldFit loss p.1 ω.2.1 ((ord (outFold K b p.1)).map ω.1) (ω.1 p) :=
    fun ω p => he ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 p
  have he2 : ∀ ω p, e' ω p = newFit K loss ω.2.1 ((ord (univ \ N ω.2.2)).map ω.1) (ω.1 p) :=
    fun ω p => he' ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 p
  have hRb : ∀ ω, Rbar ω = (∑ k, ∫ ζ, foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) ζ ∂P) / K :=
    fun ω => hRbar ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2
  -- the within part
  obtain ⟨d1, d2⟩ := own_dhat_mean hs hK1 hb hl
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) (ω.1 p)) / K :=
    fun ω => by rw [hDhat]; simp only [svar_foldRows, he1]
  have D1 : Integrable Dhat ((Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ) = ownD loss P (ν.prod κ) ((K - 1) * b) := by
    simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the new model
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin K × Fin b) → Fin K → (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) → ℝ, ∀ s k w, G s k w =
      svar (s.filter fun q => q.1 = k) fun p =>
        foldFit loss k w.2 ((ord (outFold K b k)).map w.1) (w.1 p) - newFit K loss w.2 ((ord (univ \ s)).map w.1) (w.1 p) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) → ℝ, ∀ s w, F s w =
      ∑ k, r s k * (((K - 1) * b : ℕ) / (2 * ((b : ℝ) - β s k)) * G s k w) := ⟨_, fun _ _ => rfl⟩
  have rd := fun v k (h : r (N v) k ≠ 0) => own_split_fold hs hQ hK (hN v) (hβ (N v) k).symm (hr v k h).1 (hr v k h).2 (hl k)
    (hord (univ \ N v))
  simp only [← hG] at rd
  have G1 : ∀ v k, Integrable (fun w => r (N v) k * (((K - 1) * b : ℕ) / (2 * ((b : ℝ) - β (N v) k)) * G (N v) k w))
      ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) := fun v k => by
    by_cases h : r (N v) k = 0
    · simp only [h, zero_mul]; exact integrable_zero _ _ _
    · exact ((rd v k h).1.const_mul _).const_mul _
  have F1 : ∀ v, Integrable (F (N v)) ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) := fun v =>
    (integrable_finsetSum univ fun k _ => G1 v k).congr (Filter.Eventually.of_forall fun w => (hF (N v) w).symm)
  have F2 : ∀ v, ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b)
      ≤ ∫ w, F (N v) w ∂(Measure.pi fun _ => P).prod (seedLaw ν κ K) := fun v => by
    simp only [hF]
    rw [integral_finsetSum _ fun k _ => G1 v k]
    calc ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b)
        = ∑ k, r (N v) k * (((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b)) := by rw [← Finset.sum_mul, hr1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        rw [integral_const_mul, integral_const_mul]
        by_cases h : r (N v) k = 0
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (rd v k h).2 (hr0 v k)
  have eF : ∀ ω, Shat ω = F (N ω.2.2) (ω.1, ω.2.1) := fun ω => by
    rw [show Shat ω = Shat (ω.1, ω.2.1, ω.2.2) from rfl, hShat, hF]
    refine Finset.sum_congr rfl fun k _ => ?_
    have c : ∀ p ∈ (N ω.2.2).filter (fun q => q.1 = k), e (ω.1, ω.2.1, ω.2.2) p - e' (ω.1, ω.2.1, ω.2.2) p
        = foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) (ω.1 p)
          - newFit K loss ω.2.1 ((ord (univ \ N ω.2.2)).map ω.1) (ω.1 p) := fun p hp => by
      rw [he1, he2, (Finset.mem_filter.1 hp).2]
    rw [hG, ← svar_congr c]
    unfold svar
    rw [hβ]
  obtain ⟨m1, m2, m3⟩ := mix (μ₁ := Measure.pi fun _ : Fin K × Fin b => P) (μ₂ := seedLaw ν κ K) (ρ := ρ) hNm F1
  have S1 : Integrable Shat ((Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)) :=
    m1.congr (Filter.Eventually.of_forall fun ω => (eF ω).symm)
  have S2 : ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b)
      ≤ ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ) := by
    simp only [eF]
    rw [m2]
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) m3 F2)
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨D1.add S1, ?_⟩
  rw [integral_add D1 S1, D2]
  simp only [hRhat, hRb, he1]
  rw [own_cv_var_forget hs hQ hK1 (by omega) hl]
  linarith

end Reciprocity
