import Reciprocity.RowReadings
import Reciprocity.HeadlineOwnAnySplit
/-! # Headline: any second split when the randomness is attached to rows

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (dataLaw)
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Split
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {loss : 𝒰 → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ} {R : ℕ → ℝ} {s : Finset (Fin K × Fin b)}

/-- What one fold reads, for a fixed second split: at least `L` increments of the curve. -/
theorem row_split_fold (h : RowFit loss P ν ((K - 1) * b)) (hR : IsCurve loss P ν ((K - 1) * b) R) (hK : 2 ≤ K) (hs : s.card = b)
    {k : Fin K} {β : ℕ} (hβ : (s.filter fun q => q.1 = k).card = β) (hβ2 : 2 ≤ β) (hβb : β < b) :
    Integrable (fun w : (Fin K × Fin b → Z) × 𝒰 => svar (s.filter fun q => q.1 = k) fun p =>
      loss w.2 (outFold K b k) w.1 (w.1 p) - loss w.2 (univ \ s) w.1 (w.1 p)) ((dataLaw K b P).prod ν) ∧
    ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) ≤ ((K - 1) * b : ℕ) / (2 * ((b : ℝ) - β))
      * ∫ w : (Fin K × Fin b → Z) × 𝒰, svar (s.filter fun q => q.1 = k) (fun p =>
        loss w.2 (outFold K b k) w.1 (w.1 p) - loss w.2 (univ \ s) w.1 (w.1 p)) ∂(dataLaw K b P).prod ν := by
  obtain ⟨r1, r2⟩ := row_read_two (B := s.filter fun q => q.1 = k) h h (card_outFold k) (card_split hs) (by rw [hβ]; exact hβ2)
    (fun p hp hp' => mem_outFold.1 hp' (Finset.mem_filter.1 hp).2) fun p hp hp' => (Finset.mem_sdiff.1 hp').2 (Finset.mem_filter.1 hp).1
  have c := card_split_shared hs k
  rw [hβ] at c
  refine ⟨r1, ?_⟩
  rw [r2]
  have h0 : (0 : ℝ) < ((b - β : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - β by omega)
  have g1 := slope_le h hR hK (t := b - β) (by omega) (Nat.sub_le _ _)
  have g2 := fit_gap h hR (card_outFold k) (card_split hs) c
  have e : (b : ℝ) - β = ((b - β : ℕ) : ℝ) := (Nat.cast_sub hβb.le).symm
  rw [e]
  have hL : (0 : ℝ) ≤ ((K - 1) * b : ℕ) / (2 * ((b - β : ℕ) : ℝ)) := div_nonneg (Nat.cast_nonneg _) (by positivity)
  refine g1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g2 hL))
  field_simp

end Split

/-- **Any second split of the rows, when the randomness is attached to rows.** `loss u S x z` is the loss at the row `z` of the model that
is trained on the rows `S` of the sample `x` with the randomness `u`; it reads the sample only in `S` (`hloc`). The randomness `u` is
shared by all fits and may refer to the rows by name or by their place in the training list: bootstrap lists, orders of presentation, a
fixed random state. Given `u` the model need not be symmetric in its rows. The one symmetry that is assumed is `hsym`: a renaming of the
rows can be undone by a change of `u` that preserves its law. `N v` is any new held-out set of `b` rows, drawn independently of the data
and of `u`, for instance one fold of a second round of `K`-fold cross-validation. It has `β (N v) k` rows in the old fold `k`. `e` is the
usual held-out loss, `e'` the loss of the new model, `Dhat` the average within-fold sample variance of `e`, and `Shat` a weighted average
over the old folds of `L / (2 (b - β))` times the sample variance of `e - e'` on the `β` rows that both models have not seen. The
weights `r` are nonnegative, sum to one, may depend on the split, and vanish for folds with `β < 2` or `β = b`. Then `Dhat + Shat` is
integrable and its mean is at least the variance of `√n (Rhat - Rbar)`. No stability is assumed.
In the library: `exists_curve`, `row_split_fold`, `rowCross_le`, `row_cv`. -/
theorem any_second_split_never_short_row_randomness {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ)
    (hloc : ∀ u S x y z, (∀ p ∈ S, x p = y p) → loss u S x z = loss u S y z)
    (hsym : ∀ (σ : Equiv.Perm (Fin K × Fin b)) (S : Finset (Fin K × Fin b)), S.card = L → ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
      ∀ u x z, loss (φ u) (S.map σ.toEmbedding) x z = loss u S (x ∘ σ) z)
    (hmeas : ∀ S, S.card = L → Measurable fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2)
    (hsq : ∀ S, S.card = L → MemLp (fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2) 2
      ((Measure.pi fun _ => P).prod (ν.prod P)))
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hN : ∀ v, (N v).card = b)
    (β : Finset (Fin K × Fin b) → Fin K → ℕ) (hβ : ∀ s k, β s k = (s.filter fun q => q.1 = k).card)
    (r : Finset (Fin K × Fin b) → Fin K → ℝ) (hr0 : ∀ v k, 0 ≤ r (N v) k) (hr1 : ∀ v, ∑ k, r (N v) k = 1)
    (hr : ∀ v k, r (N v) k ≠ 0 → 2 ≤ β (N v) k ∧ β (N v) k < b)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u v p, e (x, u, v) p = loss u (univ.filter fun q => q.1 ≠ p.1) x (x p))
    (he' : ∀ x u v p, e' (x, u, v) p = loss u (univ \ N v) x (x p))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u v, Rbar (x, u, v) = (∑ k, ∫ ζ, loss u (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) x ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ x u v, Shat (x, u, v) = ∑ k, r (N v) k * (L / (2 * ((b : ℝ) - β (N v) k))
        * ((∑ p ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) p - e' (x, u, v) p
          - (∑ q ∈ (N v).filter (fun q => q.1 = k), (e (x, u, v) q - e' (x, u, v) q)) / β (N v) k) ^ 2) / ((β (N v) k : ℝ) - 1)))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  obtain rfl : μ = (dataLaw K b P).prod (ν.prod ρ) := hμ
  subst hL
  have h : RowFit loss P ν ((K - 1) * b) := ⟨hloc, hmeas, hsq⟩
  obtain ⟨R, hR⟩ : ∃ R, IsCurve loss P ν ((K - 1) * b) R := exists_curve h hsym
  have hK1 : 1 ≤ K := by omega
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at he hRbar
  have he1 : ∀ ω p, e ω p = loss ω.2.1 (outFold K b p.1) ω.1 (ω.1 p) := fun ω p => he ω.1 ω.2.1 ω.2.2 p
  have he2 : ∀ ω p, e' ω p = loss ω.2.1 (univ \ N ω.2.2) ω.1 (ω.1 p) := fun ω p => he' ω.1 ω.2.1 ω.2.2 p
  have hRb : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 (outFold K b k) ω.1 ζ ∂P) / K := fun ω => hRbar ω.1 ω.2.1 ω.2.2
  -- the within part
  obtain ⟨d1, d2⟩ := row_dhat h hb
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => loss ω.2.1 (outFold K b k) ω.1 (ω.1 p)) / K :=
    fun ω => by rw [hDhat]; simp only [svar_foldRows, he1]
  have D1 : Integrable Dhat ((dataLaw K b P).prod (ν.prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : ∫ ω, Dhat ω ∂(dataLaw K b P).prod (ν.prod ρ)
      = (∑ k, ∫ q, cl loss P (outFold K b k) q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K := by
    simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the new model
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin K × Fin b) → Fin K → (Fin K × Fin b → Z) × 𝒰 → ℝ, ∀ s k w, G s k w =
      svar (s.filter fun q => q.1 = k) fun p => loss w.2 (outFold K b k) w.1 (w.1 p) - loss w.2 (univ \ s) w.1 (w.1 p) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × 𝒰 → ℝ, ∀ s w, F s w =
      ∑ k, r s k * (((K - 1) * b : ℕ) / (2 * ((b : ℝ) - β s k)) * G s k w) := ⟨_, fun _ _ => rfl⟩
  have rd := fun v k (h' : r (N v) k ≠ 0) => row_split_fold h hR hK (hN v) (hβ (N v) k).symm (hr v k h').1 (hr v k h').2
  simp only [← hG] at rd
  have G1 : ∀ v k, Integrable (fun w => r (N v) k * (((K - 1) * b : ℕ) / (2 * ((b : ℝ) - β (N v) k)) * G (N v) k w))
      ((dataLaw K b P).prod ν) := fun v k => by
    by_cases h' : r (N v) k = 0
    · simp only [h', zero_mul]; exact integrable_zero _ _ _
    · exact ((rd v k h').1.const_mul _).const_mul _
  have F1 : ∀ v, Integrable (F (N v)) ((dataLaw K b P).prod ν) := fun v =>
    (integrable_finsetSum univ fun k _ => G1 v k).congr (Filter.Eventually.of_forall fun w => (hF (N v) w).symm)
  have F2 : ∀ v, ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) ≤ ∫ w, F (N v) w ∂(dataLaw K b P).prod ν := fun v => by
    simp only [hF]
    rw [integral_finsetSum _ fun k _ => G1 v k]
    calc ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b))
        = ∑ k, r (N v) k * (((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b))) := by rw [← Finset.sum_mul, hr1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        rw [integral_const_mul, integral_const_mul]
        by_cases h' : r (N v) k = 0
        · rw [h', zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (rd v k h').2 (hr0 v k)
  have eF : ∀ ω, Shat ω = F (N ω.2.2) (ω.1, ω.2.1) := fun ω => by
    rw [show Shat ω = Shat (ω.1, ω.2.1, ω.2.2) from rfl, hShat, hF]
    refine Finset.sum_congr rfl fun k _ => ?_
    have c : ∀ p ∈ (N ω.2.2).filter (fun q => q.1 = k), e (ω.1, ω.2.1, ω.2.2) p - e' (ω.1, ω.2.1, ω.2.2) p
        = loss ω.2.1 (outFold K b k) ω.1 (ω.1 p) - loss ω.2.1 (univ \ N ω.2.2) ω.1 (ω.1 p) := fun p hp => by
      rw [he1, he2, (Finset.mem_filter.1 hp).2]
    rw [hG, ← svar_congr c]
    unfold svar
    rw [hβ]
  obtain ⟨m1, m2, m3⟩ := mix (μ₁ := dataLaw K b P) (μ₂ := ν) (ρ := ρ) hNm F1
  have S1 : Integrable Shat ((dataLaw K b P).prod (ν.prod ρ)) := m1.congr (Filter.Eventually.of_forall fun ω => (eF ω).symm)
  have S2 : ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) ≤ ∫ ω, Shat ω ∂(dataLaw K b P).prod (ν.prod ρ) := by
    simp only [eF]
    rw [m2]
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) m3 F2)
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨D1.add S1, ?_⟩
  rw [integral_add D1 S1, D2]
  simp only [hRhat, hRb, he1]
  rw [row_cv h hK1 (by omega)]
  have c := (le_abs_self _).trans (rowCross_le h hR hK1 (by omega))
  linarith

end Reciprocity
