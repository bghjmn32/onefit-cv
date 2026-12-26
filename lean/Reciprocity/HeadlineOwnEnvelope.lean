import Reciprocity.HeadlineOwnSlope
import Reciprocity.Envelope
/-! # Headline: one correlation bounds the omitted covariance when every fit draws its own randomness

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

/-- A concave function with `0 ≤ A 0` that is evaluated at a smaller share of a larger total. -/
lemma concave_rescale {A : ℝ → ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (h0 : 0 ≤ A 0) {x d D : ℝ} (hd : 0 ≤ d) (hD : d ≤ D)
    (hx0 : 0 ≤ x) (hx1 : x ≤ d) : A (x / d) * d ≤ A (x / D) * D := by
  rcases hd.eq_or_lt with h | h
  · subst h
    have : x = 0 := le_antisymm hx1 hx0
    subst this
    rw [mul_zero, zero_div]
    exact mul_nonneg h0 hD
  · have hD0 : 0 < D := h.trans_le hD
    have c : (d / D) • A (x / d) + (1 - d / D) • A 0 ≤ A ((d / D) • (x / d) + (1 - d / D) • 0) :=
      hA.2 ⟨div_nonneg hx0 h.le, (div_le_one h).2 hx1⟩ ⟨le_rfl, zero_le_one⟩ (div_nonneg h.le hD0.le)
        (sub_nonneg.2 ((div_le_one hD0).2 hD)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at c
    rw [show d / D * (x / d) = x / D by field_simp] at c
    have c' : d / D * A (x / d) ≤ A (x / D) :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ((div_le_one hD0).2 hD)) h0)) c
    calc A (x / d) * d = d / D * A (x / d) * D := by field_simp
      _ ≤ A (x / D) * D := mul_le_mul_of_nonneg_right c' hD0.le

/-- **One correlation bounds the omitted covariance of every randomised learner.** The setting is that of
`slope_times_reciprocity_own_seeds`: the model may depend on the order of its training rows, every fit draws its own `w`, and only the loss
averaged over `w` is assumed not to depend on the order (`hsym`). `D` is the within part, which includes the noise of the fresh randomness,
and `C` the omitted part of the variance of `K`-fold cross-validation; `R c / D` is the correlation, at one new row, of the centred losses
of two models that share `u` and exactly `c` of their `L = (K - 1) b` training rows and draw their own `w`. With `m = (K - 2) b` and `a r =
r (m)_{r-1} / (L-1)_{r-1}`, for every `c < L` and every function `A` that is concave on `[0,1]` and lies above the points `((c.choose r) /
(L.choose r), a r)`, `|C| ≤ L (R (m+1) - R m) ≤ A (R c / D) D`. In the library: `own_mean_le`, `concave_rescale`, `envelope_le`. -/
theorem omitted_covariance_le_envelope_own_seeds {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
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
    (D C : ℝ) (hD : D = (∑ p, ∫ ω, J ω p ^ 2 ∂μ) / (K * b)) (hC : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂μ) / (K * b))
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × ((Fin (L - c) → Z) × 𝒲) × ((Fin (L - c) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))])
    (a : ℕ → ℝ) (ha : ∀ r, a r = r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ))
    (c : ℕ) (hc : c < L) (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r)) :
    |C| ≤ L * (R (m + 1) - R m) ∧ L * (R (m + 1) - R m) ≤ A (R c / D) * D := by
  subst hL hm hμ
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  have hl : ∀ k : Fin K, (ord (outFold K b k) : Multiset (Fin K × Fin b)) = (outFold K b k).val := fun k => hord _
  have hs : SqAtL loss P (ν.prod κ) ((K - 1) * b) := ⟨hmeas, hsq⟩
  have hsQ := hs.mean hQ
  obtain rfl : g = glL loss P := by funext u S z; rw [hg]; rfl
  have eR : ∀ c ≤ (K - 1) * b, R c = ov Q P ν ((K - 1) * b) c := fun c hc => by rw [hR c]; exact own_cov hs hQ hc
  have hmL : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have hc1 : (K - 2) * b + 1 ≤ (K - 1) * b := by omega
  have hn : ((K : ℝ) * b) ≠ 0 := by
    have : K * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at hJ
  let F : Fin K → 𝒰 × (Fin K → 𝒲) → List Z → Z → ℝ := fun k s => loss (s.1, s.2 k)
  have eJ : ∀ p ω, J ω p = atRow (freshL (F p.1) P (ord (outFold K b p.1))) p ω := fun p ω => hJ ω.1 ω.2.1 ω.2.2 p
  have cD : ∀ p : Fin K × Fin b, ∫ ω, atRow (freshL (F p.1) P (ord (outFold K b p.1))) p ω ^ 2
      ∂(Measure.pi fun _ => P).prod (ν.prod (Measure.pi fun _ : Fin K => κ)) = ownD loss P (ν.prod κ) ((K - 1) * b) := fun p =>
    (((hs.unseen_kth (hl p.1)).atRow_sq (mem_foldRows p)).2.trans ((hs.kth p.1).train (hl p.1) (card_outFold _)).2.2).trans
      (ownD_reseed (mp_kth_seed p.1) hs)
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
  have ea : ∀ r, a r = ordWt ((K - 1) * b) ((K - 2) * b) r := ha
  -- the value of `A` at zero
  have A0 : 0 ≤ A 0 := by
    have h1 := hA1 ((K - 1) * b) le_rfl
    rw [Nat.choose_eq_zero_of_lt hc, Nat.cast_zero, zero_div] at h1
    refine le_trans ?_ h1
    rw [ha]; positivity
  -- the curve is between zero and its last value
  obtain ⟨p, p0, p1, p2, -⟩ := order_shares hsQ hc1
  have d0 : 0 ≤ ov Q P ν ((K - 1) * b) ((K - 1) * b) := by
    rw [← fresh_sq hsQ (A := (univ : Finset (Fin ((K - 1) * b)))) (by rw [Finset.card_univ, Fintype.card_fin])]
    exact integral_nonneg fun _ => sq_nonneg _
  have r01 : ∀ r ∈ range ((K - 1) * b + 1), (c.choose r : ℝ) / ((K - 1) * b).choose r ∈ Set.Icc (0 : ℝ) 1 := fun r hr =>
    ratio_mem hc.le (by have := Finset.mem_range.1 hr; omega)
  have x0 : 0 ≤ ov Q P ν ((K - 1) * b) c := by
    rw [p2 c hc.le]; exact mul_nonneg d0 (Finset.sum_nonneg fun r hr => mul_nonneg (p0 r) (r01 r hr).1)
  have x1 : ov Q P ν ((K - 1) * b) c ≤ ov Q P ν ((K - 1) * b) ((K - 1) * b) := by
    rw [p2 c hc.le]
    refine mul_le_of_le_one_right d0 (p1 ▸ Finset.sum_le_sum fun r hr => ?_)
    exact mul_le_of_le_one_right (p0 r) (r01 r hr).2
  rw [eC, eR _ hc.le, eR _ hc1, eR _ (by omega), eD, abs_mul, Nat.abs_cast]
  exact ⟨mul_le_mul_of_nonneg_left (abs_recip_le hsQ hc1) (Nat.cast_nonneg _),
    (envelope_le hsQ hc.le hc1 hA fun r hr => (ea r).symm.trans_le (hA1 r hr)).trans
      (concave_rescale hA A0 d0 (own_mean_le hs hQ) x0 x1)⟩

end Reciprocity
