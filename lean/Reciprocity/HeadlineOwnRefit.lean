import Reciprocity.OwnReadings
import Reciprocity.OwnCurve
/-! # Headline: one planned refit when every fit draws its own randomness

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl glL

section Refit
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {K b t : ℕ}
  {G : Finset (Fin K × Fin b)} {l l' : List (Fin K × Fin b)}

/-- The reading of the planned refit with its own seed, for a fixed fold and fixed removed rows. -/
theorem own_refit_mean (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (h' : SqAtL T P (ν.prod κ) ((K - 1) * b - t)) (hQ : IsMean T κ Q)
    (hb : 2 ≤ b) {k : Fin K} (hG : G.card = t) (hGk : ∀ q ∈ G, q.1 ≠ k) (hl : (l : Multiset (Fin K × Fin b)) = (outFold K b k).val)
    (hl' : (l' : Multiset (Fin K × Fin b)) = (outFold K b k \ G).val) :
    Integrable (fun w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => svar (foldRows b k) fun p =>
      foldFit T k w.2 (l.map w.1) (w.1 p) - newFit K T w.2 (l'.map w.1) (w.1 p))
        ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) ∧
    ownD T P (ν.prod κ) ((K - 1) * b) - ov Q P ν ((K - 1) * b) ((K - 1) * b - t)
      ≤ ∫ w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)), svar (foldRows b k) (fun p =>
        foldFit T k w.2 (l.map w.1) (w.1 p) - newFit K T w.2 (l'.map w.1) (w.1 p))
          ∂(Measure.pi fun _ => P).prod (seedLaw ν κ K) := by
  have hs : G ⊆ outFold K b k := fun q hq => mem_outFold.2 (hGk q hq)
  have c : (outFold K b k \ G).card = (K - 1) * b - t := by rw [Finset.card_sdiff_of_subset hs, card_outFold, hG]
  obtain ⟨r1, r2⟩ := two_readingL (B := foldRows b k) (h.foldFit k) (h'.newFit (K := K)) hl hl' (card_outFold k) c
    (by rw [card_foldRows]; exact hb) (fun p hp => foldRows_out hp) fun p hp hp' => foldRows_out hp (Finset.mem_sdiff.1 hp').1
  refine ⟨r1, ?_⟩
  rw [r2]
  exact own_drop_sq h h' hQ hl hl' (card_outFold k) c Finset.sdiff_subset k

end Refit

/-- **One planned refit never gives too short an error bar on average, for every randomised learner.** Here `loss (u, w) l z` is the loss at
the row `z` of the model trained on the list of rows `l`. The model may depend on the order of the list, as with minibatches or the
bootstrap. The seed `u` is shared by all fits; `w` is the randomness that every fit draws afresh: `w k` for the model of fold `k` and `w'`
for the refit. The one symmetry that is assumed is `hsym`: the loss averaged over the fresh randomness does not depend on the order in which
the training rows are listed. The loss is square integrable at the training sizes `L = (K - 1) b` and `L - h`. `ord` is any fixed way to
list a set of rows. Before the data are seen, a fold `k v` and `h ≤ b` rows `G v` outside this fold are chosen, by any rule that is
independent of the data and of the seeds. The model of fold `k v` is trained once more without the rows `G v`, and `y ω i` is the change of
the loss at the `i`-th held-out row of this fold. `Dhat` is the average within-fold sample variance of the held-out losses `e`; `Shat` is `L
/ h` times the sample variance of `y`. `D` is the second moment of the centred loss of one model at a new row, and `R c` the covariance, at
one new row, of the centred losses of two models that share `u` and exactly `c` of their `L` training rows and draw their own `w`. Then
`Dhat + Shat` is integrable, the mean of `Dhat` is `D`, the mean of `Shat` is at least `L / h` times `D - R (L - h)`, which is what one more
fit from a second split reads in `swap_never_short_own_seeds`, and the mean of the sum is at least the variance of `√n (Rhat - Rbar)`. No
stability is assumed and neither `h` nor `b` has to grow. In the library: `own_refit_mean`, `own_dhat_mean`, `own_cv_var_forget`, `gap_le`.
-/
theorem planned_refit_never_short_own_seeds {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒱] (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (κ : Measure 𝒲) [IsProbabilityMeasure κ] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (hh : 1 ≤ h) (hhb : h ≤ b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (hmeas' : Measurable fun q : (𝒰 × 𝒲) × (Fin (L - h) → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq' : MemLp (fun q : (𝒰 × 𝒲) × (Fin (L - h) → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin (L - h) => P).prod P)))
    (g : 𝒰 × 𝒲 → List Z → Z → ℝ) (hg : ∀ s l z, g s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (D : ℝ) (hD : D = ∫ q : (𝒰 × 𝒲) × (Fin L → Z) × Z, g q.1 (List.ofFn q.2.1) q.2.2 ^ 2
        ∂(ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × ((Fin (L - c) → Z) × 𝒲) × ((Fin (L - c) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))])
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (k : 𝒱 → Fin K) (G : 𝒱 → Finset (Fin K × Fin b)) (hkG : ∀ l s, MeasurableSet {v | k v = l ∧ G v = s})
    (hG : ∀ v, (G v).card = h) (hGk : ∀ v, ∀ q ∈ G v, q.1 ≠ k v)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱))
    (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod κ)).prod ρ))
    (e : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u w w' v p, e (x, (u, w, w'), v) p = loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (y : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin b → ℝ)
    (hy : ∀ x u w w' v i, y (x, (u, w, w'), v) i = e (x, (u, w, w'), v) (k v, i)
      - loss (u, w') ((ord (univ.filter fun q => q.1 ≠ k v ∧ q ∉ G v)).map x) (x (k v, i)))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u w w' v, Rbar (x, (u, w, w'), v)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ ω, Shat ω = L / h * ((∑ i, (y ω i - (∑ j, y ω j) / b) ^ 2) / (b - 1))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ ∫ ω, Dhat ω ∂μ = D ∧ L / h * (D - R (L - h)) ≤ ∫ ω, Shat ω ∂μ ∧
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  subst hL hμ
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  have hl : ∀ k : Fin K, (ord (outFold K b k) : Multiset (Fin K × Fin b)) = (outFold K b k).val := fun k => hord _
  have hs : SqAtL loss P (ν.prod κ) ((K - 1) * b) := ⟨hmeas, hsq⟩
  have hs' : SqAtL loss P (ν.prod κ) ((K - 1) * b - h) := ⟨hmeas', hsq'⟩
  obtain rfl : g = glL loss P := by funext u S z; rw [hg, glL_eq]
  have eD0 : D = ownD loss P (ν.prod κ) ((K - 1) * b) := hD
  have eR : ∀ c ≤ (K - 1) * b, R c = ov Q P ν ((K - 1) * b) c := fun c hc => by rw [hR c]; exact own_cov hs hQ hc
  have hK1 : 1 ≤ K := by omega
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  have eG : ∀ (l : Fin K) (s : Finset (Fin K × Fin b)), (univ.filter fun q : Fin K × Fin b => q.1 ≠ l ∧ q ∉ s) = outFold K b l \ s :=
    fun l s => by ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_outFold]
  simp only [eS] at he hRbar
  simp only [eG] at hy
  have he1 : ∀ ω p, e ω p = foldFit loss p.1 ω.2.1 ((ord (outFold K b p.1)).map ω.1) (ω.1 p) :=
    fun ω p => he ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 p
  have hy1 : ∀ ω i, y ω i = e ω (k ω.2.2, i)
      - newFit K loss ω.2.1 ((ord (outFold K b (k ω.2.2) \ G ω.2.2)).map ω.1) (ω.1 (k ω.2.2, i)) :=
    fun ω i => hy ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 i
  have hRb : ∀ ω, Rbar ω = (∑ k, ∫ ζ, foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) ζ ∂P) / K :=
    fun ω => hRbar ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2
  -- the within part
  obtain ⟨d1, d2⟩ := own_dhat_mean hs hK1 hb hl
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => foldFit loss k ω.2.1 ((ord (outFold K b k)).map ω.1) (ω.1 p)) / K :=
    fun ω => by rw [hDhat]; simp only [svar_foldRows, he1]
  have D1 : Integrable Dhat ((Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)
      = ownD loss P (ν.prod κ) ((K - 1) * b) := by
    simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the refit
  obtain ⟨F, hF⟩ : ∃ F : Fin K × Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) → ℝ, ∀ s w, F s w =
      ((K - 1) * b : ℕ) / h * svar (foldRows b s.1) fun p =>
        foldFit loss s.1 w.2 ((ord (outFold K b s.1)).map w.1) (w.1 p)
          - newFit K loss w.2 ((ord (outFold K b s.1 \ s.2)).map w.1) (w.1 p) := ⟨_, fun _ _ => rfl⟩
  have r := fun v => own_refit_mean hs hs' hQ hb (hG v) (hGk v) (hl (k v)) (hord (outFold K b (k v) \ G v))
  have F1 : ∀ v, Integrable (F (k v, G v)) ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) := fun v =>
    ((r v).1.const_mul _).congr (Filter.Eventually.of_forall fun w => (hF (k v, G v) w).symm)
  have hc : (0 : ℝ) ≤ ((K - 1) * b : ℕ) / h := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have F2 : ∀ v, ((K - 1) * b : ℕ) / h
      * (ownD loss P (ν.prod κ) ((K - 1) * b) - ov Q P ν ((K - 1) * b) ((K - 1) * b - h))
      ≤ ∫ w, F (k v, G v) w ∂(Measure.pi fun _ => P).prod (seedLaw ν κ K) := fun v => by
    simp only [hF]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (r v).2 hc
  have eF : ∀ ω, Shat ω = F (k ω.2.2, G ω.2.2) (ω.1, ω.2.1) := fun ω => by
    rw [hShat, hF, svar_foldRows]
    simp only [hy1, he1]
  have hm : ∀ s : Fin K × Finset (Fin K × Fin b), MeasurableSet {v | (k v, G v) = s} := fun s => by
    have : {v | (k v, G v) = s} = {v | k v = s.1 ∧ G v = s.2} := by ext v; exact Prod.ext_iff
    rw [this]; exact hkG s.1 s.2
  obtain ⟨m1, m2, m3⟩ := mix (μ₁ := Measure.pi fun _ : Fin K × Fin b => P) (μ₂ := seedLaw ν κ K) (ρ := ρ) hm F1
  have S1 : Integrable Shat ((Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ)) :=
    m1.congr (Filter.Eventually.of_forall fun ω => (eF ω).symm)
  have S2 : ((K - 1) * b : ℕ) / h
      * (ownD loss P (ν.prod κ) ((K - 1) * b) - ov Q P ν ((K - 1) * b) ((K - 1) * b - h))
      ≤ ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod ((seedLaw ν κ K).prod ρ) := by
    simp only [eF]
    rw [m2]
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) m3 F2)
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨D1.add S1, D2.trans eD0.symm, by rw [eD0, eR _ (Nat.sub_le _ _)]; exact S2, ?_⟩
  rw [integral_add D1 S1, D2]
  simp only [hRhat, hRb, he1]
  rw [own_cv_var_forget hs hQ hK1 (by omega) hl]
  have g1 := gap_le (hs.mean hQ) hK (by omega) hh hhb
  have g2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (own_mean_le hs hQ) (ov Q P ν ((K - 1) * b) ((K - 1) * b - h))) hc
  linarith

end Reciprocity
