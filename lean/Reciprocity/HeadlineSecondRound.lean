import Reciprocity.HeadlineOwnAnySplit
/-! # Headline: a second round of cross-validation

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold)

namespace Reciprocity

/-- The deviation of cross-validation is a measurable function of the data and the seeds. -/
lemma own_dev_measurable {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] [MeasurableSpace 𝒱] {K b : ℕ}
    {T : 𝒰 × 𝒲 → List Z → Z → ℝ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰} [IsProbabilityMeasure ν] {κ : Measure 𝒲}
    [IsProbabilityMeasure κ] (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hK : 1 ≤ K) (hb : 1 ≤ b) {l : Fin K → List (Fin K × Fin b)}
    (hl : ∀ k, (l k : Multiset (Fin K × Fin b)) = (outFold K b k).val) :
    Measurable fun ω : (Fin K × Fin b → Z) × ((𝒰 × ((Fin K → 𝒲) × 𝒲)) × 𝒱) => √((K : ℝ) * b) *
      ((∑ p : Fin K × Fin b, foldFit T p.1 ω.2.1 ((l p.1).map ω.1) (ω.1 p)) / (K * b)
        - (∑ k, ∫ ζ, foldFit T k ω.2.1 ((l k).map ω.1) ζ ∂P) / K) := by
  have m : Measurable fun q : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => √((K : ℝ) * b) *
      ((∑ p : Fin K × Fin b, atRow (freshL (foldFit T p.1) P (l p.1)) p q) / (K * b)) := by
    refine ((Finset.measurable_fun_sum _ fun p _ => ?_).div_const _).const_mul _
    exact ((h.foldFit p.1).train (hl p.1) (card_outFold p.1)).1.comp
      (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_pi_apply p).comp measurable_fst)))
  have e : (fun ω : (Fin K × Fin b → Z) × ((𝒰 × ((Fin K → 𝒲) × 𝒲)) × 𝒱) => √((K : ℝ) * b) *
        ((∑ p : Fin K × Fin b, foldFit T p.1 ω.2.1 ((l p.1).map ω.1) (ω.1 p)) / (K * b)
          - (∑ k, ∫ ζ, foldFit T k ω.2.1 ((l k).map ω.1) ζ ∂P) / K))
      = fun ω => √((K : ℝ) * b) *
        ((∑ p : Fin K × Fin b, atRow (freshL (foldFit T p.1) P (l p.1)) p (ω.1, ω.2.1)) / (K * b)) :=
    funext fun ω => by rw [← family_dev (foldFit T) l hK hb (ω.1, ω.2.1)]
  rw [e]
  exact m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- **All models of a second round.** The setting is that of `any_second_split_never_short_own_seeds`: the model may depend on the order
of its training rows, `u` is shared by all fits, every fit draws its own `w`, and only the loss averaged over `w` is assumed not to depend
on the order (`hsym`). (`w` with a single value gives one common seed and a symmetric learner.) After the `K` models of the first round,
`J` more models are trained. The `j`-th of them holds out the `b` rows `N v j`, which are drawn independently of the data and of the
seeds; the sets for different `j` may depend on each other in any way, as the `K` folds of a complete second round of `K`-fold
cross-validation do. `Shat` is the mean over the `J` new models of the reading of `any_second_split_never_short_own_seeds`: a weighted
average over the old folds of `L / (2 (b - β))` times the sample variance of `e - e'` on the `β` rows that both models have not seen.
Then `Dhat + Shat` is integrable and its mean is at least the variance of `√n (Rhat - Rbar)`. No stability is assumed.
In the library: `any_second_split_never_short_own_seeds`. -/
theorem second_round_never_short_own_seeds {Z 𝒰 𝒲 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒱] (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (κ : Measure 𝒲) [IsProbabilityMeasure κ] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L J : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (hJ : 1 ≤ J)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (N : 𝒱 → Fin J → Finset (Fin K × Fin b)) (hNm : ∀ j s, MeasurableSet {v | N v j = s}) (hN : ∀ v j, (N v j).card = b)
    (β : Finset (Fin K × Fin b) → Fin K → ℕ) (hβ : ∀ s k, β s k = (s.filter fun q => q.1 = k).card)
    (r : Finset (Fin K × Fin b) → Fin K → ℝ) (hr0 : ∀ v j k, 0 ≤ r (N v j) k) (hr1 : ∀ v j, ∑ k, r (N v j) k = 1)
    (hr : ∀ v j k, r (N v j) k ≠ 0 → 2 ≤ β (N v j) k ∧ β (N v j) k < b)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × (Fin J → 𝒲)) × 𝒱))
    (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod (Measure.pi fun _ => κ))).prod ρ))
    (e : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × (Fin J → 𝒲)) × 𝒱 → Fin K × Fin b → ℝ)
    (e' : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × (Fin J → 𝒲)) × 𝒱 → Fin J → Fin K × Fin b → ℝ)
    (he : ∀ x u w w' v p, e (x, (u, w, w'), v) p = loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (he' : ∀ x u w w' v j p, e' (x, (u, w, w'), v) j p = loss (u, w' j) ((ord (univ \ N v j)).map x) (x p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × (Fin J → 𝒲)) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u w w' v, Rbar (x, (u, w, w'), v)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ x s v, Shat (x, s, v) = (∑ j, ∑ k, r (N v j) k * (L / (2 * ((b : ℝ) - β (N v j) k))
        * ((∑ p ∈ (N v j).filter (fun q => q.1 = k), (e (x, s, v) p - e' (x, s, v) j p
          - (∑ q ∈ (N v j).filter (fun q => q.1 = k), (e (x, s, v) q - e' (x, s, v) j q)) / β (N v j) k) ^ 2)
            / ((β (N v j) k : ℝ) - 1)))) / J) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  subst hμ
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  -- forget the randomness of all new models but one
  have mp : ∀ j : Fin J, MeasurePreserving
      (fun ω : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × (Fin J → 𝒲)) × 𝒱 => (ω.1, (ω.2.1.1, ω.2.1.2.1, ω.2.1.2.2 j), ω.2.2))
      ((Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod (Measure.pi fun _ => κ))).prod ρ))
      ((Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod κ)).prod ρ)) := fun j =>
    (MeasurePreserving.id _).prod (((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
      (measurePreserving_eval (fun _ : Fin J => κ) j))).prod (MeasurePreserving.id _))
  -- the reading of one new model
  have one : ∀ j : Fin J, ∃ S : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × (Fin J → 𝒲)) × 𝒱 → ℝ,
      (∀ x s v, S (x, s, v) = ∑ k, r (N v j) k * (L / (2 * ((b : ℝ) - β (N v j) k))
        * ((∑ p ∈ (N v j).filter (fun q => q.1 = k), (e (x, s, v) p - e' (x, s, v) j p
          - (∑ q ∈ (N v j).filter (fun q => q.1 = k), (e (x, s, v) q - e' (x, s, v) j q)) / β (N v j) k) ^ 2)
            / ((β (N v j) k : ℝ) - 1)))) ∧
      Integrable (fun ω => Dhat ω + S ω)
        ((Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod (Measure.pi fun _ => κ))).prod ρ)) ∧
      Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω);
        (Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod (Measure.pi fun _ => κ))).prod ρ)]
        ≤ ∫ ω, (Dhat ω + S ω) ∂(Measure.pi fun _ => P).prod ((ν.prod ((Measure.pi fun _ => κ).prod (Measure.pi fun _ => κ))).prod ρ) := by
    intro j
    let e₁ : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin K × Fin b → ℝ := fun ω p =>
      loss (ω.2.1.1, ω.2.1.2.1 p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map ω.1) (ω.1 p)
    let e₂ : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → Fin K × Fin b → ℝ := fun ω p =>
      loss (ω.2.1.1, ω.2.1.2.2) ((ord (univ \ N ω.2.2 j)).map ω.1) (ω.1 p)
    let S₁ : (Fin K × Fin b → Z) × (𝒰 × (Fin K → 𝒲) × 𝒲) × 𝒱 → ℝ := fun ω => ∑ k, r (N ω.2.2 j) k * (L / (2 * ((b : ℝ) - β (N ω.2.2 j) k))
        * ((∑ p ∈ (N ω.2.2 j).filter (fun q => q.1 = k), (e₁ ω p - e₂ ω p
          - (∑ q ∈ (N ω.2.2 j).filter (fun q => q.1 = k), (e₁ ω q - e₂ ω q)) / β (N ω.2.2 j) k) ^ 2) / ((β (N ω.2.2 j) k : ℝ) - 1)))
    have a := any_second_split_never_short_own_seeds P ν κ ρ K b L hK hb hL loss hsym hmeas hsq ord hord (fun v => N v j) (hNm j)
      (fun v => hN v j) β hβ r (fun v => hr0 v j) (fun v => hr1 v j) (fun v => hr v j) _ rfl e₁ e₂ (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => rfl) (fun ω => (∑ p, e₁ ω p) / (K * b))
      (fun ω => (∑ k, ∫ ζ, loss (ω.2.1.1, ω.2.1.2.1 k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map ω.1) ζ ∂P) / K)
      (fun ω => (∑ k, (∑ i, (e₁ ω (k, i) - (∑ j, e₁ ω (k, j)) / b) ^ 2) / (b - 1)) / K) S₁ (fun _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ => rfl) (fun _ _ _ => rfl)
    have x1 : ∀ ω p, e ω p = e₁ (ω.1, (ω.2.1.1, ω.2.1.2.1, ω.2.1.2.2 j), ω.2.2) p := fun ω p => he ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 p
    have x2 : ∀ ω p, e' ω j p = e₂ (ω.1, (ω.2.1.1, ω.2.1.2.1, ω.2.1.2.2 j), ω.2.2) p := fun ω p =>
      he' ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2 j p
    have x3 : ∀ ω, Rbar ω = _ := fun ω => hRbar ω.1 ω.2.1.1 ω.2.1.2.1 ω.2.1.2.2 ω.2.2
    refine ⟨fun ω => S₁ (ω.1, (ω.2.1.1, ω.2.1.2.1, ω.2.1.2.2 j), ω.2.2), fun x s v => ?_, ?_, ?_⟩
    · simp only [x1, x2]; rfl
    · simp only [hDhat, x1]; exact (mp j).integrable_comp_of_integrable a.1
    · simp only [hDhat, hRhat, x1, x3]
      have hs : SqAtL loss P (ν.prod κ) ((K - 1) * b) := by rw [← hL]; exact ⟨hmeas, hsq⟩
      have m := own_dev_measurable (𝒱 := 𝒱) hs (by omega) (by omega) (l := fun k => ord (outFold K b k)) fun k => hord _
      exact (le_of_eq ((mp j).variance_fun_comp m.aemeasurable)).trans
        (a.2.trans (le_of_eq (Ladder.mp_integral (mp j) a.1.aestronglyMeasurable).symm))
  choose S s1 s2 s3 using one
  have eS : (fun ω => Dhat ω + Shat ω) = fun ω => (∑ j, (Dhat ω + S j ω)) / J := by
    funext ω
    rw [show Shat ω = _ from hShat ω.1 ω.2.1 ω.2.2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hJ0.ne']
    exact congrArg (fun t => Dhat ω + t / J) (Finset.sum_congr rfl fun j _ => (s1 j ω.1 ω.2.1 ω.2.2).symm)
  rw [eS]
  refine ⟨(integrable_finsetSum _ fun j _ => s2 j).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun j _ => s2 j, le_div_iff₀ hJ0]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => s3 j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Reciprocity
