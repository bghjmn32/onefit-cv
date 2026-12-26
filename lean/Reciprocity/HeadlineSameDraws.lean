import Reciprocity.HeadlineSharedState
/-! # Headline: the same places of the training list are drawn in every fit

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

/-- Draws with replacement: when all places are equally likely, the law of the draws does not change when the places are renamed. -/
lemma renamed_draws {L B : ℕ} (κ : Measure (Fin L)) [IsProbabilityMeasure κ] (hκ : ∀ i j, κ {i} = κ {j}) (σ : Equiv.Perm (Fin L)) :
    MeasurePreserving (fun (t : Fin B → Fin L) j => σ (t j)) (Measure.pi fun _ => κ) (Measure.pi fun _ => κ) := by
  have h : MeasurePreserving σ κ κ := ⟨measurable_of_finite _, Measure.ext_of_singleton fun i => by
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton i),
      show σ ⁻¹' {i} = {σ.symm i} by ext j; simp [Equiv.eq_symm_apply]]
    exact hκ _ _⟩
  exact measurePreserving_pi (fun _ => κ) (fun _ => κ) fun _ => h

/-- **One more fit when every fit draws the same places of its training list.** The random state has two parts, and both are shared by all
fits: `t` is a list of `B` places between `1` and `L`, and `s` is any further randomness, such as initial weights. The model is `fit s d`,
where `d` is the list of rows that stand at the places `t` of the training list; `ord S` lists the training rows `S`. This is a bagged
ensemble, a forest or a network trained by minibatches with a fixed random state. The one symmetry that is assumed is `hτ`: the law of `t`
does not change when the places are renamed. It holds for draws with replacement (`renamed_draws`), for subsamples and for shuffles. `N v`
is any new held-out set of `b` rows, drawn independently of the data and of the random state, with `β (N v) k` rows in the old fold `k`. `e`
is the usual held-out loss, `e'` the loss of the new model, `Dhat` the average within-fold sample variance of `e`, and `Shat` a weighted
average over the old folds of `L / (2 (b - β))` times the sample variance of `e - e'` on the `β` rows that both models have not seen, with
weights `r` that vanish for folds with `β < 2` or `β = b`. Then `Dhat + Shat` is integrable and its mean is at least the variance of `√n
(Rhat - Rbar)`. No stability is assumed. In the library: `any_second_split_never_short_shared_state`. -/
theorem any_second_split_never_short_same_draws {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L B : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b)
    (τ : Measure (Fin B → Fin L)) [IsProbabilityMeasure τ]
    (hτ : ∀ σ : Equiv.Perm (Fin L), MeasurePreserving (fun (t : Fin B → Fin L) j => σ (t j)) τ τ)
    (fit : 𝒰 → (Fin B → Z) → Z → ℝ) (hmeas : Measurable fun q : 𝒰 × (Fin B → Z) × Z => fit q.1 q.2.1 q.2.2)
    (hsq : MemLp (fun q : (𝒰 × (Fin B → Fin L)) × (Fin L → Z) × Z => fit q.1.1 (fun j => q.2.1 (q.1.2 j)) q.2.2) 2
      ((ν.prod τ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (ord : Finset (Fin K × Fin b) → Fin L → Fin K × Fin b) (hord : ∀ S, S.card = L → univ.image (ord S) = S)
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hN : ∀ v, (N v).card = b)
    (β : Finset (Fin K × Fin b) → Fin K → ℕ) (hβ : ∀ s k, β s k = (s.filter fun q => q.1 = k).card)
    (r : Finset (Fin K × Fin b) → Fin K → ℝ) (hr0 : ∀ v k, 0 ≤ r (N v) k) (hr1 : ∀ v, ∑ k, r (N v) k = 1)
    (hr : ∀ v k, r (N v) k ≠ 0 → 2 ≤ β (N v) k ∧ β (N v) k < b)
    (μ : Measure ((Fin K × Fin b → Z) × (𝒰 × (Fin B → Fin L)) × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod ((ν.prod τ).prod ρ))
    (e e' : (Fin K × Fin b → Z) × (𝒰 × (Fin B → Fin L)) × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x s t v p, e (x, (s, t), v) p = fit s (fun j => x (ord (univ.filter fun q => q.1 ≠ p.1) (t j))) (x p))
    (he' : ∀ x s t v p, e' (x, (s, t), v) p = fit s (fun j => x (ord (univ \ N v) (t j))) (x p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × (𝒰 × (Fin B → Fin L)) × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x s t v, Rbar (x, (s, t), v)
      = (∑ k, ∫ ζ, fit s (fun j => x (ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) (t j))) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ x u v, Shat (x, u, v) = ∑ k, r (N v) k * (L / (2 * ((b : ℝ) - β (N v) k))
        * ((∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) p - e' (x, u, v) p
          - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) q - e' (x, u, v) q)) / β (N v) k) ^ 2) / ((β (N v) k : ℝ) - 1)))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  obtain ⟨z₀⟩ : Nonempty Z := P.nonempty_of_neZero
  have gd : ∀ (y : Fin L → Z) (i : Fin L), (List.ofFn y).getD i z₀ = y i := fun y i => by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  -- the lists of rows
  classical
  let ord' : Finset (Fin K × Fin b) → List (Fin K × Fin b) := fun S => if S.card = L then List.ofFn (ord S) else S.toList
  have ho : ∀ S, S.card = L → ord' S = List.ofFn (ord S) := fun S hS => ite_eq_left hS
  have hord' : ∀ S, (ord' S : Multiset (Fin K × Fin b)) = S.val := fun S => by
    by_cases hS : S.card = L
    · have inj : Function.Injective (ord S) := fun i j h => Finset.card_image_iff.1 (show (univ.image (ord S)).card = (univ : Finset (Fin L)).card
        by rw [hord S hS, hS, Finset.card_univ, Fintype.card_fin]) (by simp) (by simp) h
      rw [ho S hS, ← congrArg Finset.val (hord S hS), Finset.image_val_of_injOn inj.injOn]
      simp [List.ofFn_eq_map]
    · rw [show ord' S = S.toList from ite_eq_right hS, Finset.coe_toList]
  let loss : 𝒰 × (Fin B → Fin L) → List Z → Z → ℝ := fun u l z => fit u.1 (fun j => l.getD (u.2 j) z₀) z
  have el : ∀ (u : 𝒰 × (Fin B → Fin L)) (y : Fin L → Z) z, loss u (List.ofFn y) z = fit u.1 (fun j => y (u.2 j)) z := fun u y z => by
    show fit u.1 (fun j => (List.ofFn y).getD (u.2 j) z₀) z = _
    simp only [gd]
  have es : ∀ (u : 𝒰 × (Fin B → Fin L)) (x : Fin K × Fin b → Z) S z, S.card = L →
      loss u ((ord' S).map x) z = fit u.1 (fun j => x (ord S (u.2 j))) z := fun u x S z hS => by
    rw [ho S hS, List.map_ofFn, el]; rfl
  have c1 : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k).card = L := fun k => by
    rw [hL]; exact PriceOfTable.card_outFold k
  have c2 : ∀ v, (univ \ N v).card = L := fun v => by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hN, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hL,
      Nat.sub_mul, one_mul]
  have me : Measurable fun q : (𝒰 × (Fin B → Fin L)) × (Fin L → Z) × Z => fit q.1.1 (fun j => q.2.1 (q.1.2 j)) q.2.2 := by
    have g : Measurable fun w : (Fin L → Z) × Fin L => w.1 w.2 := measurable_from_prod_countable_left fun i => measurable_pi_apply i
    have g' : Measurable fun q : (𝒰 × (Fin B → Fin L)) × (Fin L → Z) × Z => fun j : Fin B => q.2.1 (q.1.2 j) := Measurable.of_eval fun j =>
      g.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
    exact hmeas.comp ((measurable_fst.comp measurable_fst).prodMk (g'.prodMk (measurable_snd.comp measurable_snd)))
  exact any_second_split_never_short_shared_state P (ν.prod τ) ρ K b L hK hb hL loss
    (fun σ => ⟨fun u => (u.1, fun j => σ.symm (u.2 j)), (MeasurePreserving.id ν).prod (hτ σ.symm), fun u x z => by
      rw [el, el]; simp⟩)
    (by simpa only [el] using me) (by simpa only [el] using hsq) ord' hord' N hNm hN β hβ r hr0 hr1 hr μ hμ e e'
    (fun x u v p => (he x u.1 u.2 v p).trans (es u x _ _ (c1 _)).symm) (fun x u v p => (he' x u.1 u.2 v p).trans (es u x _ _ (c2 v)).symm)
    Rhat Rbar Dhat Shat hRhat
    (fun x u v => (hRbar x u.1 u.2 v).trans (by simp only [es _ _ _ _ (c1 _)])) hDhat hShat

end Reciprocity
