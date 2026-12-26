import Reciprocity.OwnReadings
import Reciprocity.OwnCurve
/-! # Headline: slope times reciprocity when every fit draws its own randomness

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Links
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {n c K b : ℕ}

/-- Centring over the second row respects almost sure equality. -/
lemma ae_center {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ] {H H₁ : Ω₀ × (Z × Z) → ℝ}
    (e : ∀ᵐ q ∂μ.prod (P.prod P), H q = H₁ q) :
    ∀ᵐ q ∂μ.prod (P.prod P), H q - ∫ w, H (q.1, (q.2.1, w)) ∂P = H₁ q - ∫ w, H₁ (q.1, (q.2.1, w)) ∂P := by
  have a := Measure.ae_ae_of_ae_prod ((mp_in (μ := μ) (P := P)).quasiMeasurePreserving.ae e)
  filter_upwards [e, (mp_first (μ := μ) (P := P)).quasiMeasurePreserving.ae a] with q h1 h2
  rw [h1, integral_congr_ae h2]

lemma own_pull_of_len {r : ℕ} (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) (hc : c + 1 ≤ n) (e : r = n - (c + 1)) :
    ∀ᵐ q : (𝒰 × (Fin c → Z)) × (Z × Z) ∂pairLaw P ν c,
      ∫ y : (Fin r → Z) × 𝒲, glL T P (q.1.1, y.2) (List.ofFn q.1.2 ++ [q.2.2] ++ List.ofFn y.1) q.2.1 ∂(Measure.pi fun _ => P).prod κ
        = pull₀ Q P n c q.1.1 q.1.2 q.2.1 q.2.2 := by
  subst e; exact own_pull h hQ hc

/-- The seed of fold `k` among the seeds of all folds. -/
lemma mp_kth_seed (k : Fin K) : MeasurePreserving (fun s : 𝒰 × (Fin K → 𝒲) => (s.1, s.2 k)) (ν.prod (Measure.pi fun _ : Fin K => κ))
    (ν.prod κ) := (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : Fin K => κ) k)

lemma SqAtL.kth (h : SqAtL T P (ν.prod κ) n) (k : Fin K) :
    SqAtL (fun s : 𝒰 × (Fin K → 𝒲) => T (s.1, s.2 k)) P (ν.prod (Measure.pi fun _ : Fin K => κ)) n :=
  SqAtL.reseed (T := T) (φ := fun s : 𝒰 × (Fin K → 𝒲) => (s.1, s.2 k)) (mp_kth_seed k) h

lemma mem_foldRows (p : Fin K × Fin b) : p ∈ foldRows b p.1 := Finset.mem_map.2 ⟨p.2, Finset.mem_univ _, rfl⟩

lemma SqAtL.unseen_kth (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) {l : List (Fin K × Fin b)} {k : Fin K}
    (hl : (l : Multiset (Fin K × Fin b)) = (outFold K b k).val) : Unseen P (ν.prod (Measure.pi fun _ : Fin K => κ)) (foldRows b k)
      (freshL (fun s : 𝒰 × (Fin K → 𝒲) => T (s.1, s.2 k)) P l) :=
  unseenL (h.kth k) hl (card_outFold k) fun _ hp => foldRows_out hp

lemma own_cross (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hQ : IsMean T κ Q) {l : Fin K → List (Fin K × Fin b)}
    (hl : ∀ k, (l k : Multiset (Fin K × Fin b)) = (outFold K b k).val) {p q : Fin K × Fin b} (hpq : q.1 ≠ p.1) :
    ∫ ω, atRow (freshL (fun s : 𝒰 × (Fin K → 𝒲) => T (s.1, s.2 p.1)) P (l p.1)) p ω
        * atRow (freshL (fun s : 𝒰 × (Fin K → 𝒲) => T (s.1, s.2 q.1)) P (l q.1)) q ω
        ∂(Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod (Measure.pi fun _ : Fin K => κ))
      = recip Q P ν ((K - 1) * b) ((K - 2) * b) := by
  have f : MeasurePreserving (fun ω : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => (ω.1, (ω.2.1, ω.2.2.1)))
      ((Measure.pi fun _ : Fin K × Fin b => P).prod (seedLaw ν κ K))
      ((Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod (Measure.pi fun _ : Fin K => κ))) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id ν).prod measurePreserving_fst)
  have i := Ladder.int_mul ((h.unseen_kth (hl p.1)).atRow_sq (mem_foldRows p)).1 ((h.unseen_kth (hl q.1)).atRow_sq (mem_foldRows q)).1
  rw [← Ladder.mp_integral f i.aestronglyMeasurable, ← cross_fold (h.mean hQ) hpq,
    ← own_pair h hQ (hl _) (hl _) (card_outFold _) (card_outFold _) (notMem_own p) (notMem_own q) hpq.symm]
  rfl

end Links

/-- **Slope times reciprocity for every randomised learner.** As in `slope_times_reciprocity`, but `loss (u, w) l z` is the loss at the
row `z` of the model trained on the list of rows `l`, and the model may depend on the order of the list, as with minibatches or the
bootstrap. The seed `u` is shared by all fits; `w` is the randomness that every fit draws afresh, `w k` for the model of fold `k`. The one
symmetry that is assumed is `hsym`: the loss averaged over the fresh randomness does not depend on the order in which the training rows
are listed. (`w` with a single value gives one common seed and a symmetric learner.) `ord` is any fixed way to list a set of rows. `R c`
is now the covariance, at one new row, of the centred losses of two models that share `u` and exactly `c` of their `L` training rows and
draw their own `w`. `h u s z w₁` is the mean centred loss at `z` of a model trained on `s`, on the row `w₁` and on `b - 1` further random
rows, averaged over the fresh randomness as well, and `h'` is `h` minus its mean over `w₁`. The variance is again `D + C`; `C` is `L`
times the mean product of the two mutual pulls; `L` times the mean squared pull is the slope `L (R (m+1) - R m)`; and `|C|` is at most
this slope. In the library: `var_of_pairs`, `own_cross`, `own_cov`, `own_pull`, `abs_recip_le`. -/
theorem slope_times_reciprocity_own_seeds {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ]
    (K b L m : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 × 𝒲 → List Z → Z → ℝ) (hg : ∀ s l z, g s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (ord : Finset (Fin K × Fin b) → List (Fin K × Fin b)) (hord : ∀ S, (ord S : Multiset (Fin K × Fin b)) = S.val)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲))) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ => κ)))
    (J : (Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲) → Fin K × Fin b → ℝ)
    (hJ : ∀ x u w p, J (x, u, w) p = g (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p))
    (Rhat Rbar : (Fin K × Fin b → Z) × 𝒰 × (Fin K → 𝒲) → ℝ)
    (hRhat : ∀ x u w, Rhat (x, u, w) = (∑ p, loss (u, w p.1) ((ord (univ.filter fun q => q.1 ≠ p.1)).map x) (x p)) / (K * b))
    (hRbar : ∀ x u w, Rbar (x, u, w)
      = (∑ k, ∫ ζ, loss (u, w k) ((ord (univ.filter fun q : Fin K × Fin b => q.1 ≠ k)).map x) ζ ∂P) / K)
    (D C : ℝ) (hD : D = (∑ p, ∫ ω, J ω p ^ 2 ∂μ) / (K * b)) (hC : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂μ) / (K * b))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × ((Fin (L - c) → Z) × 𝒲) × ((Fin (L - c) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))])
    (h h' : 𝒰 → (Fin m → Z) → Z → Z → ℝ)
    (hh : ∀ u s z w₁, h u s z w₁
      = ∫ r : (Fin (b - 1) → Z) × 𝒲, g (u, r.2) (List.ofFn s ++ [w₁] ++ List.ofFn r.1) z ∂(Measure.pi fun _ => P).prod κ)
    (hh' : ∀ u s z w₁, h' u s z w₁ = h u s z w₁ - ∫ w₂, h u s z w₂ ∂P) :
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] = D + C ∧
    C = L * ∫ q : (𝒰 × (Fin m → Z)) × (Z × Z), h' q.1.1 q.1.2 q.2.1 q.2.2 * h' q.1.1 q.1.2 q.2.2 q.2.1
          ∂(ν.prod (Measure.pi fun _ => P)).prod (P.prod P) ∧
    L * ∫ q : (𝒰 × (Fin m → Z)) × (Z × Z), h' q.1.1 q.1.2 q.2.1 q.2.2 ^ 2
          ∂(ν.prod (Measure.pi fun _ => P)).prod (P.prod P) = L * (R (m + 1) - R m) ∧
    |C| ≤ L * (R (m + 1) - R m) := by
  subst hL hm hμ
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  have hl : ∀ k : Fin K, (ord (outFold K b k) : Multiset (Fin K × Fin b)) = (outFold K b k).val := fun k => hord _
  have hs : SqAtL loss P (ν.prod κ) ((K - 1) * b) := ⟨hmeas, hsq⟩
  obtain rfl : g = glL loss P := by funext u S z; rw [hg]; rfl
  have eR : ∀ c ≤ (K - 1) * b, R c = ov Q P ν ((K - 1) * b) c := fun c hc => by rw [hR c]; exact own_cov hs hQ hc
  have hmL : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have hc1 : (K - 2) * b + 1 ≤ (K - 1) * b := by omega
  have hr : b - 1 = (K - 1) * b - ((K - 2) * b + 1) := by omega
  have hn : ((K : ℝ) * b) ≠ 0 := by
    have : K * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at hJ hRhat hRbar
  let F : Fin K → 𝒰 × (Fin K → 𝒲) → List Z → Z → ℝ := fun k s => loss (s.1, s.2 k)
  have eJ : ∀ p ω, J ω p = atRow (freshL (F p.1) P (ord (outFold K b p.1))) p ω := fun p ω => hJ ω.1 ω.2.1 ω.2.2 p
  have u : ∀ p : Fin K × Fin b, Unseen P (ν.prod (Measure.pi fun _ : Fin K => κ)) (foldRows b p.1)
      (freshL (F p.1) P (ord (outFold K b p.1))) := fun p => hs.unseen_kth (hl p.1)
  have cD : ∀ p : Fin K × Fin b, ∫ ω, atRow (freshL (F p.1) P (ord (outFold K b p.1))) p ω ^ 2
      ∂(Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ : Fin K => κ)) = ownD loss P (ν.prod κ) ((K - 1) * b) := fun p =>
    (((u p).atRow_sq (mem_foldRows p)).2.trans ((hs.kth p.1).train (hl p.1) (card_outFold _)).2.2).trans (ownD_reseed (mp_kth_seed p.1) hs)
  have cC : ∀ p q : Fin K × Fin b, q.1 ≠ p.1 → ∫ ω, atRow (freshL (F p.1) P (ord (outFold K b p.1))) p ω
      * atRow (freshL (F q.1) P (ord (outFold K b q.1))) q ω ∂(Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ : Fin K => κ))
      = recip Q P ν ((K - 1) * b) ((K - 2) * b) := fun p q hpq => own_cross hs hQ (l := fun k => ord (outFold K b k)) hl hpq
  have eD : D = ownD loss P (ν.prod κ) ((K - 1) * b) := by
    rw [hD]; simp only [eJ]
    rw [Finset.sum_congr rfl fun p _ => cD p, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    push_cast; field_simp
  have eC : C = ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b) := by
    rw [hC]; simp only [eJ]
    have c : ∀ p : Fin K × Fin b, (univ.filter fun q : Fin K × Fin b => q.1 ≠ p.1).card = (K - 1) * b := fun p => card_outFold p.1
    rw [Finset.sum_congr rfl fun p _ => (Finset.sum_congr rfl fun q hq => cC p q (Finset.mem_filter.1 hq).2).trans
      ((Finset.sum_const _).trans (by rw [c p, nsmul_eq_mul])), Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    push_cast; field_simp
  have a₀ : ∀ᵐ q : (𝒰 × (Fin ((K - 2) * b) → Z)) × (Z × Z) ∂pairLaw P ν ((K - 2) * b), h q.1.1 q.1.2 q.2.1 q.2.2
      = pull₀ Q P ((K - 1) * b) ((K - 2) * b) q.1.1 q.1.2 q.2.1 q.2.2 := by
    filter_upwards [own_pull_of_len hs hQ hc1 hr] with q hq
    rw [hh]; exact hq
  have a₁ : ∀ᵐ q : (𝒰 × (Fin ((K - 2) * b) → Z)) × (Z × Z) ∂pairLaw P ν ((K - 2) * b), h' q.1.1 q.1.2 q.2.1 q.2.2
      = pull Q P ((K - 1) * b) ((K - 2) * b) q.1.1 q.1.2 q.2.1 q.2.2 := by
    filter_upwards [ae_center (H := fun q : (𝒰 × (Fin ((K - 2) * b) → Z)) × (Z × Z) => h q.1.1 q.1.2 q.2.1 q.2.2)
      (H₁ := fun q => pull₀ Q P ((K - 1) * b) ((K - 2) * b) q.1.1 q.1.2 q.2.1 q.2.2) a₀] with q hq
    rw [hh']; exact hq
  have a₂ := (mp_flip (μ := ν.prod (Measure.pi fun _ : Fin ((K - 2) * b) => P)) (P := P)).quasiMeasurePreserving.ae a₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ∀ ω, Rhat ω - Rbar ω = (∑ p, atRow (freshL (F p.1) P (ord (outFold K b p.1))) p ω) / (K * b) := fun ω => by
      rw [← family_dev F (fun k => ord (outFold K b k)) (by omega) hb ω, show Rhat ω = Rhat (ω.1, ω.2.1, ω.2.2) from rfl,
        show Rbar ω = Rbar (ω.1, ω.2.1, ω.2.2) from rfl, hRhat, hRbar]
    simp only [e]
    rw [eD, eC]
    refine var_of_pairs (by omega) hb (fun p => ((u p).atRow_sq (mem_foldRows p)).1) (fun p => (u p).mean_zero (mem_foldRows p)) cD
      (fun p q hpq hne => ?_) cC
    have := (u p).orth (mem_foldRows p) (show q ∈ foldRows b p.1 from hpq ▸ mem_foldRows q) hne.symm
    rw [hpq]
    exact this
  · rw [eC]
    unfold recip
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [a₁, a₂] with q h1 h2
    have h2' : h' q.1.1 q.1.2 q.2.2 q.2.1 = pull Q P ((K - 1) * b) ((K - 2) * b) q.1.1 q.1.2 q.2.2 q.2.1 := h2
    rw [h1, h2']
  · rw [eR _ hc1, eR _ (by omega), ← (pull_facts (hs.mean hQ) hc1).2.2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [a₁] with q h1
    rw [h1]
  · rw [eC, eR _ hc1, eR _ (by omega), abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_recip_le (hs.mean hQ) hc1) (Nat.cast_nonneg _)

end Reciprocity
