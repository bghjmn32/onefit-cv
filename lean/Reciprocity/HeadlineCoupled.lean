import Reciprocity.CoupledDesign
/-! # Headline: rows that are only trained on, any second split, any dependence between the fits

The three statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

/-- The old folds are disjoint, so the cells of the new held-out set have at most as many rows as the set itself. -/
lemma sum_cells {ι : Type*} [DecidableEq ι] {K : ℕ} {I : Fin K → Finset ι} {N : Finset ι} (hId : ∀ k l, k ≠ l → Disjoint (I k) (I l)) :
    ∑ k, (I k ∩ N).card ≤ N.card := by
  rw [← Finset.card_biUnion fun k _ l _ hkl =>
    Finset.disjoint_of_subset_left Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left (hId k l hkl))]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun k _ => Finset.inter_subset_right)

/-- **When the condition on the randomness holds.** Let every fit `t` run one learner `T` with a seed `seed t` of law `μ`; the seeds of
different fits may be equal, independent or dependent in any way. Suppose that for every permutation `σ` of the training places a map `g σ` of
the seeds preserves `μ` and `T s (y ∘ σ) z = T (g σ s) y z`. Then the random maps of all fits have the same law, and this law does not change when
the training places are permuted, which is `hlaw` in `coupled_fits_never_short`. If the learner does not see the order of the rows, `g σ` is the
identity; if the seed contains a uniform permutation by which the learner orders its rows, `g σ` multiplies this permutation by `σ`. -/
theorem same_law_of_seed {Z Ω 𝒮 τ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] {m : ℕ} (ν : Measure Ω) (μ : Measure 𝒮)
    (T : 𝒮 → (Fin m → Z) → Z → ℝ) (hT : ∀ y z, Measurable fun s => T s y z)
    (seed : τ → Ω → 𝒮) (hseed : ∀ t, MeasurePreserving (seed t) ν μ)
    (g : Equiv.Perm (Fin m) → 𝒮 → 𝒮) (hg : ∀ σ, MeasurePreserving (g σ) μ μ) (hTg : ∀ (σ : Equiv.Perm (Fin m)) s y z, T s (y ∘ σ) z = T (g σ s) y z)
    (t t' : τ) (σ : Equiv.Perm (Fin m)) :
    IdentDistrib (fun u (q : (Fin m → Z) × Z) => T (seed t u) (q.1 ∘ σ) q.2) (fun u (q : (Fin m → Z) × Z) => T (seed t' u) q.1 q.2) ν ν := by
  have M : Measurable fun s (q : (Fin m → Z) × Z) => T s q.1 q.2 := Measurable.of_eval fun q => hT q.1 q.2
  have a := (hg σ).comp (hseed t)
  have i : IdentDistrib (g σ ∘ seed t) (seed t') ν ν :=
    ⟨a.measurable.aemeasurable, (hseed t').measurable.aemeasurable, a.map_eq.trans (hseed t').map_eq.symm⟩
  have e : (fun u (q : (Fin m → Z) × Z) => T (seed t u) (q.1 ∘ σ) q.2) = (fun s (q : (Fin m → Z) × Z) => T s q.1 q.2) ∘ (g σ ∘ seed t) :=
    funext fun u => funext fun q => hTg σ (seed t u) q.1 q.2
  rw [e]
  exact i.comp M

/-- **One more fit, with training-only rows, any second split, single shared rows and any dependence between the seeds.** The rows are
independent with law `P`. There are `K b + r` of them: the design `v` gives `K` disjoint old folds `I v k` of `b` rows each, a new held-out
set `N v` of any `b` rows, and weights `w v k`; the old fits only train on the `r` rows outside the old folds. `a v k` is the number of rows
of the old fold `k` that the new held-out set contains. The weights are nonnegative, vanish when `a v k` is `0` or `b`, and satisfy
`∑ k, w v k * (b - a v k) ≥ K b - b`.

There are `K + 1` fits, the old ones `some k` and the new one `none`, each on `m = (K - 1) b + r` rows. `fit t u y z` is the loss at the row
`z` of the `t`-th fit when its randomness is `u` and the rows `y 0, …, y (m - 1)` stand at the `m` places of its training list; `ord S` lists the
training rows `S`. One random element `u` carries the randomness of all `K + 1` fits, so seeds, orders of presentation and minibatches of
different fits may be equal, independent or dependent in any way. Given the design `v` the law of `u` is `κ v`; design and randomness together
are independent of the data. The one assumption on the randomness is `hlaw`: given the design, the random maps `(y, z) ↦ fit t u y z` of all
fits have the same law, and this law does not change when the training places are permuted (`same_law_of_seed` gives the usual case).

`e` is the held-out loss of the old models and `e'` the loss of the new model. `Rhat` is the average of `e` over the `K b` scored rows, `Rbar` the
average true risk of the `K` old models, and `Dhat` the average within-fold sample variance of `e`. `V k` is half the sample variance of `e - e'`
on the rows that the old fold `k` shares with the new held-out set; if there is one such row, it is half the square of `e - e'`.
Then for every design `(Rhat - Rbar) ^ 2` and `Dhat + ∑ k, w k * V k` are integrable given the design, and `K b` times the mean of the first
is at most the mean of the second. The same inequality holds for the means over the design as well; both sides are nonnegative, and these
means are taken in `[0, ∞]`. No stability is assumed. In the library: `coupled_curve`, `Design.never_short`, `design_average`. -/
theorem coupled_fits_never_short {ι Z Ω 𝒱 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (κ : Kernel 𝒱 Ω) [IsMarkovKernel κ]
    (K b r m : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hι : Fintype.card ι = K * b + r) (hm : m = (K - 1) * b + r)
    -- the design
    (I : 𝒱 → Fin K → Finset ι) (N : 𝒱 → Finset ι) (w : 𝒱 → Fin K → ℝ)
    (hIm : ∀ k s, MeasurableSet {v | I v k = s}) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hwm : ∀ k, Measurable fun v => w v k)
    (hI : ∀ v k, (I v k).card = b) (hId : ∀ v k l, k ≠ l → Disjoint (I v k) (I v l))
    (hN : ∀ v, (N v).card = b)
    (a : 𝒱 → Fin K → ℕ) (ha : ∀ v k, a v k = (I v k ∩ N v).card)
    (hw0 : ∀ v k, 0 ≤ w v k) (hwz : ∀ v k, a v k = 0 ∨ a v k = b → w v k = 0)
    (hw : ∀ v, (K : ℝ) * b - b ≤ ∑ k, w v k * ((b : ℝ) - a v k))
    -- the fits
    (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ)
    (hmeas : ∀ t, Measurable fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2)
    (hsq : ∀ v t, MemLp (fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2) 2 ((κ v).prod ((Measure.pi fun _ : Fin m => P).prod P)))
    (hlaw : ∀ v t t' (σ : Equiv.Perm (Fin m)), IdentDistrib (fun u (q : (Fin m → Z) × Z) => fit t u (q.1 ∘ σ) q.2)
      (fun u (q : (Fin m → Z) × Z) => fit t' u q.1 q.2) (κ v) (κ v))
    (ord : Finset ι → Fin m → ι) (hord : ∀ S, S.card = m → univ.image (ord S) = S)
    -- what is computed from the data `x`, the design `v` and the randomness `u`
    (e : (ι → Z) × 𝒱 × Ω → Fin K → ι → ℝ) (e' : (ι → Z) × 𝒱 × Ω → ι → ℝ)
    (he : ∀ x v u k p, e (x, v, u) k p = fit (some k) u (x ∘ ord (univ \ I v k)) (x p))
    (he' : ∀ x v u p, e' (x, v, u) p = fit none u (x ∘ ord (univ \ N v)) (x p))
    (Rhat Rbar Dhat Shat : (ι → Z) × 𝒱 × Ω → ℝ) (V : (ι → Z) × 𝒱 × Ω → Fin K → ℝ)
    (hRhat : ∀ x v u, Rhat (x, v, u) = (∑ k, ∑ p ∈ I v k, e (x, v, u) k p) / (K * b))
    (hRbar : ∀ x v u, Rbar (x, v, u) = (∑ k, ∫ ζ, fit (some k) u (x ∘ ord (univ \ I v k)) ζ ∂P) / K)
    (hDhat : ∀ x v u, Dhat (x, v, u) = (∑ k, (∑ p ∈ I v k, (e (x, v, u) k p - (∑ q ∈ I v k, e (x, v, u) k q) / b) ^ 2) / (b - 1)) / K)
    (hV1 : ∀ x v u k, a v k = 1 → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p) ^ 2) / 2)
    (hV2 : ∀ x v u k, 2 ≤ a v k → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p
      - (∑ q ∈ I v k ∩ N v, (e (x, v, u) k q - e' (x, v, u) q)) / a v k) ^ 2) / (a v k - 1) / 2)
    (hShat : ∀ x v u, Shat (x, v, u) = ∑ k, w v k * V (x, v, u) k) :
    (∀ v, Integrable (fun q : (ι → Z) × Ω => (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2) ((Measure.pi fun _ => P).prod (κ v)) ∧
      Integrable (fun q : (ι → Z) × Ω => Dhat (q.1, v, q.2) + Shat (q.1, v, q.2)) ((Measure.pi fun _ => P).prod (κ v)) ∧
      K * b * ∫ q : (ι → Z) × Ω, (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2 ∂(Measure.pi fun _ => P).prod (κ v)
        ≤ ∫ q : (ι → Z) × Ω, (Dhat (q.1, v, q.2) + Shat (q.1, v, q.2)) ∂(Measure.pi fun _ => P).prod (κ v)) ∧
    ∫⁻ ω, ENNReal.ofReal (K * b * (Rhat ω - Rbar ω) ^ 2) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ)
      ≤ ∫⁻ ω, ENNReal.ofReal (Dhat ω + Shat ω) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ) := by
  have D : ∀ v, ∃ R, Design fit ord P (κ v) b r (I v) R := fun v => by
    obtain ⟨R, hR⟩ := coupled_curve (fun t => ⟨hmeas t, hsq v t⟩) (hlaw v) hord
      (by rw [hι, hm]; exact Nat.add_le_add_right (Nat.mul_le_mul_right b (Nat.sub_le K 1)) r)
    exact ⟨R, hK, hb, hι, hm, fun t => ⟨hmeas t, hsq v t⟩, hord, hI v, hId v, hR⟩
  -- the quantities in the notation of the library
  have e1 : ∀ x v u, Rhat (x, v, u) - Rbar (x, v, u) = devOf fit ord P b (I v) (x, u) := fun x v u => by
    rw [hRhat, hRbar]; simp only [he]; rfl
  have e2 : ∀ x v u, Dhat (x, v, u) = dhatOf fit ord (I v) (x, u) := fun x v u => by
    rw [hDhat]; unfold dhatOf svar; simp only [he, hI]; rfl
  have e3 : ∀ x v u, Shat (x, v, u) = shatOf fit ord (I v) (N v) (w v) (x, u) := fun x v u => by
    rw [hShat]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.lt_trichotomy (a v k) 1 with h | h | h
    · rw [hwz v k (Or.inl (by omega)), zero_mul, zero_mul]
    · rw [hV1 x v u k h]; unfold cellRead; rw [ite_eq_left (by rw [← ha, h])]; simp only [he, he']; rfl
    · rw [hV2 x v u k h]; unfold cellRead svar; rw [ite_eq_right (by rw [← ha]; omega), ← ha]; simp only [he, he']; rfl
  have x := fun v => (D v).choose_spec.never_short (hN v) (w := w v) (hw0 v) (fun k hk => hwz v k (Or.inl (by rw [ha, hk])))
    (by simpa only [ha] using hw v)
  refine ⟨fun v => by simp only [e1, e2, e3]; exact ⟨(D v).choose_spec.dev.1, x v⟩, ?_⟩
  have y := design_average (ρ := ρ) hmeas hIm hNm hwm hw0 D x
  have e1' : ∀ ω, Rhat ω - Rbar ω = devOf fit ord P b (I ω.2.1) (ω.1, ω.2.2) := fun ω => e1 ω.1 ω.2.1 ω.2.2
  have e2' : ∀ ω, Dhat ω + Shat ω = dhatOf fit ord (I ω.2.1) (ω.1, ω.2.2) + shatOf fit ord (I ω.2.1) (N ω.2.1) (w ω.2.1) (ω.1, ω.2.2) :=
    fun ω => congrArg₂ (· + ·) (e2 ω.1 ω.2.1 ω.2.2) (e3 ω.1 ω.2.1 ω.2.2)
  simp only [e1', e2']
  exact y

/-- **The same with equal weights.** If the new held-out set meets every old fold, the weights may all be one, and the reading is
`Dhat + K * Ghat`, where `Ghat` is the average over the old folds of `V k`. The setting is that of `coupled_fits_never_short`. In the
library: `coupled_fits_never_short`, `sum_cells`. -/
theorem coupled_fits_never_short_equal_weights {ι Z Ω 𝒱 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω]
    [MeasurableSpace 𝒱] (P : Measure Z) [IsProbabilityMeasure P] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (κ : Kernel 𝒱 Ω)
    [IsMarkovKernel κ] (K b r m : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hι : Fintype.card ι = K * b + r) (hm : m = (K - 1) * b + r)
    -- the design
    (I : 𝒱 → Fin K → Finset ι) (N : 𝒱 → Finset ι)
    (hIm : ∀ k s, MeasurableSet {v | I v k = s}) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hI : ∀ v k, (I v k).card = b) (hId : ∀ v k l, k ≠ l → Disjoint (I v k) (I v l))
    (hN : ∀ v, (N v).card = b)
    (a : 𝒱 → Fin K → ℕ) (ha : ∀ v k, a v k = (I v k ∩ N v).card) (ha1 : ∀ v k, 1 ≤ a v k)
    -- the fits
    (fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ)
    (hmeas : ∀ t, Measurable fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2)
    (hsq : ∀ v t, MemLp (fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2) 2 ((κ v).prod ((Measure.pi fun _ : Fin m => P).prod P)))
    (hlaw : ∀ v t t' (σ : Equiv.Perm (Fin m)), IdentDistrib (fun u (q : (Fin m → Z) × Z) => fit t u (q.1 ∘ σ) q.2)
      (fun u (q : (Fin m → Z) × Z) => fit t' u q.1 q.2) (κ v) (κ v))
    (ord : Finset ι → Fin m → ι) (hord : ∀ S, S.card = m → univ.image (ord S) = S)
    -- what is computed from the data `x`, the design `v` and the randomness `u`
    (e : (ι → Z) × 𝒱 × Ω → Fin K → ι → ℝ) (e' : (ι → Z) × 𝒱 × Ω → ι → ℝ)
    (he : ∀ x v u k p, e (x, v, u) k p = fit (some k) u (x ∘ ord (univ \ I v k)) (x p))
    (he' : ∀ x v u p, e' (x, v, u) p = fit none u (x ∘ ord (univ \ N v)) (x p))
    (Rhat Rbar Dhat Ghat : (ι → Z) × 𝒱 × Ω → ℝ) (V : (ι → Z) × 𝒱 × Ω → Fin K → ℝ)
    (hRhat : ∀ x v u, Rhat (x, v, u) = (∑ k, ∑ p ∈ I v k, e (x, v, u) k p) / (K * b))
    (hRbar : ∀ x v u, Rbar (x, v, u) = (∑ k, ∫ ζ, fit (some k) u (x ∘ ord (univ \ I v k)) ζ ∂P) / K)
    (hDhat : ∀ x v u, Dhat (x, v, u) = (∑ k, (∑ p ∈ I v k, (e (x, v, u) k p - (∑ q ∈ I v k, e (x, v, u) k q) / b) ^ 2) / (b - 1)) / K)
    (hV1 : ∀ x v u k, a v k = 1 → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p) ^ 2) / 2)
    (hV2 : ∀ x v u k, 2 ≤ a v k → V (x, v, u) k = (∑ p ∈ I v k ∩ N v, (e (x, v, u) k p - e' (x, v, u) p
      - (∑ q ∈ I v k ∩ N v, (e (x, v, u) k q - e' (x, v, u) q)) / a v k) ^ 2) / (a v k - 1) / 2)
    (hGhat : ∀ x v u, Ghat (x, v, u) = (∑ k, V (x, v, u) k) / K) :
    (∀ v, Integrable (fun q : (ι → Z) × Ω => (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2) ((Measure.pi fun _ => P).prod (κ v)) ∧
      Integrable (fun q : (ι → Z) × Ω => Dhat (q.1, v, q.2) + K * Ghat (q.1, v, q.2)) ((Measure.pi fun _ => P).prod (κ v)) ∧
      K * b * ∫ q : (ι → Z) × Ω, (Rhat (q.1, v, q.2) - Rbar (q.1, v, q.2)) ^ 2 ∂(Measure.pi fun _ => P).prod (κ v)
        ≤ ∫ q : (ι → Z) × Ω, (Dhat (q.1, v, q.2) + K * Ghat (q.1, v, q.2)) ∂(Measure.pi fun _ => P).prod (κ v)) ∧
    ∫⁻ ω, ENNReal.ofReal (K * b * (Rhat ω - Rbar ω) ^ 2) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ)
      ≤ ∫⁻ ω, ENNReal.ofReal (Dhat ω + K * Ghat ω) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ) := by
  have K0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have sa : ∀ v, ∑ k, a v k ≤ b := fun v => by
    rw [Finset.sum_congr rfl fun k _ => ha v k, ← hN v]; exact sum_cells (hId v)
  have lt : ∀ v k, a v k < b := fun v k => by
    obtain ⟨l, hl⟩ : ∃ l : Fin K, l ≠ k := by
      have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.2 hK
      exact exists_ne k
    have h1 := Finset.add_le_sum (f := a v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k) (Finset.mem_univ l) hl.symm
    have h2 := ha1 v l
    have h3 := sa v
    omega
  exact coupled_fits_never_short P ρ κ K b r m hK hb hι hm I N (fun _ _ => 1) hIm hNm (fun _ => measurable_const) hI hId hN a ha
    (fun _ _ => zero_le_one) (fun v k h => absurd h (by have := ha1 v k; have := lt v k; omega))
    (fun v => by
      have : (∑ k, (a v k : ℝ)) ≤ b := by exact_mod_cast sa v
      simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith)
    fit hmeas hsq hlaw ord hord e e' he he' Rhat Rbar Dhat (fun ω => K * Ghat ω) V hRhat hRbar hDhat hV1 hV2 fun x v u => by
      simp only [one_mul]
      rw [hGhat, mul_div_cancel₀ _ K0]

end Reciprocity
