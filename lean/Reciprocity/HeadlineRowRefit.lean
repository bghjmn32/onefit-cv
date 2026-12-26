import Reciprocity.RowReadings
/-! # Headline: one planned refit when the randomness is attached to rows

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (dataLaw)
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

/-- **One planned refit, when the randomness is attached to rows.** `loss u S x z` is the loss at the row `z` of the model that is trained
on the rows `S` of the sample `x` with the randomness `u`; it reads the sample only in `S` (`hloc`). The randomness `u` is shared by all
fits and may refer to the rows by name or by their place in the training list: bootstrap lists, orders of presentation, a fixed random
state. Given `u` the model need not be symmetric in its rows. The one symmetry that is assumed is `hsym`, at training size
`L = (K - 1) b`: a renaming of the rows can be undone by a change of `u` that preserves its law. Before the data are seen, a fold `k v`
and `h ≤ b` rows `G v` outside this fold are chosen, by any rule that is independent of the data and of `u`. The model of fold `k v` is
trained once more without the rows `G v`, and `y ω i` is the change of the loss at the `i`-th held-out row of this fold. `Dhat` is the
average within-fold sample variance of the held-out losses `e`; `Shat` is `L / h` times the sample variance of `y`. Then `Dhat + Shat`
is integrable and its mean is at least the variance of `√n (Rhat - Rbar)`. No stability is assumed and neither `h` nor `b` has to grow.
In the library: `exists_curve`, `fit_drop`, `slope_le`, `rowCross_le`, `row_cv`. -/
theorem planned_refit_never_short_row_randomness {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (hh : 1 ≤ h) (hhb : h ≤ b)
    (loss : 𝒰 → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Z → ℝ)
    (hloc : ∀ u S x y z, (∀ p ∈ S, x p = y p) → loss u S x z = loss u S y z)
    (hsym : ∀ (σ : Equiv.Perm (Fin K × Fin b)) (S : Finset (Fin K × Fin b)), S.card = L → ∃ φ : 𝒰 → 𝒰, MeasurePreserving φ ν ν ∧
      ∀ u x z, loss (φ u) (S.map σ.toEmbedding) x z = loss u S (x ∘ σ) z)
    (hmeas : ∀ S, S.card = L ∨ S.card = L - h → Measurable fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2)
    (hsq : ∀ S, S.card = L ∨ S.card = L - h → MemLp (fun q : (Fin K × Fin b → Z) × 𝒰 × Z => loss q.2.1 S q.1 q.2.2) 2
      ((Measure.pi fun _ => P).prod (ν.prod P)))
    (k : 𝒱 → Fin K) (G : 𝒱 → Finset (Fin K × Fin b)) (hkG : ∀ l s, MeasurableSet {v | k v = l ∧ G v = s})
    (hG : ∀ v, (G v).card = h) (hGk : ∀ v, ∀ q ∈ G v, q.1 ≠ k v)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (e : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ x u v p, e (x, u, v) p = loss u (univ.filter fun q => q.1 ≠ p.1) x (x p))
    (y : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin b → ℝ)
    (hy : ∀ x u v i, y (x, u, v) i = e (x, u, v) (k v, i) - loss u (univ.filter fun q => q.1 ≠ k v ∧ q ∉ G v) x (x (k v, i)))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ x u v, Rbar (x, u, v) = (∑ k, ∫ ζ, loss u (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) x ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ ω, Shat ω = L / h * ((∑ i, (y ω i - (∑ j, y ω j) / b) ^ 2) / (b - 1))) :
    Integrable (fun ω => Dhat ω + Shat ω) μ ∧ Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); μ] ≤ ∫ ω, (Dhat ω + Shat ω) ∂μ := by
  obtain rfl : μ = (dataLaw K b P).prod (ν.prod ρ) := hμ
  subst hL
  have a : RowFit loss P ν ((K - 1) * b) := ⟨hloc, fun S hS => hmeas S (.inl hS), fun S hS => hsq S (.inl hS)⟩
  have a' : RowFit loss P ν ((K - 1) * b - h) := ⟨hloc, fun S hS => hmeas S (.inr hS), fun S hS => hsq S (.inr hS)⟩
  obtain ⟨R, hR⟩ : ∃ R, IsCurve loss P ν ((K - 1) * b) R := exists_curve a hsym
  have hK1 : 1 ≤ K := by omega
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  have eG : ∀ (l : Fin K) (s : Finset (Fin K × Fin b)), (univ.filter fun q : Fin K × Fin b => q.1 ≠ l ∧ q ∉ s) = outFold K b l \ s :=
    fun l s => by ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_outFold]
  simp only [eS] at he hRbar
  simp only [eG] at hy
  have he1 : ∀ ω p, e ω p = loss ω.2.1 (outFold K b p.1) ω.1 (ω.1 p) := fun ω p => he ω.1 ω.2.1 ω.2.2 p
  have hy1 : ∀ ω i, y ω i = e ω (k ω.2.2, i) - loss ω.2.1 (outFold K b (k ω.2.2) \ G ω.2.2) ω.1 (ω.1 (k ω.2.2, i)) :=
    fun ω i => hy ω.1 ω.2.1 ω.2.2 i
  have hRb : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 (outFold K b k) ω.1 ζ ∂P) / K := fun ω => hRbar ω.1 ω.2.1 ω.2.2
  -- the within part
  obtain ⟨d1, d2⟩ := row_dhat a hb
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => loss ω.2.1 (outFold K b k) ω.1 (ω.1 p)) / K :=
    fun ω => by rw [hDhat]; simp only [svar_foldRows, he1]
  have D1 : Integrable Dhat ((dataLaw K b P).prod (ν.prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : ∫ ω, Dhat ω ∂(dataLaw K b P).prod (ν.prod ρ)
      = (∑ k, ∫ q, cl loss P (outFold K b k) q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K := by
    simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the refit
  obtain ⟨F, hF⟩ : ∃ F : Fin K × Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × 𝒰 → ℝ, ∀ s w, F s w =
      ((K - 1) * b : ℕ) / h * svar (foldRows b s.1) fun p =>
        loss w.2 (outFold K b s.1) w.1 (w.1 p) - loss w.2 (outFold K b s.1 \ s.2) w.1 (w.1 p) := ⟨_, fun _ _ => rfl⟩
  have hs : ∀ v, G v ⊆ outFold K b (k v) := fun v q hq => mem_outFold.2 (hGk v q hq)
  have c : ∀ v, (outFold K b (k v) \ G v).card = (K - 1) * b - h := fun v => by rw [Finset.card_sdiff_of_subset (hs v), card_outFold, hG]
  have rd := fun v => row_read_two (B := foldRows b (k v)) a a' (card_outFold (k v)) (c v) (by rw [card_foldRows]; exact hb)
    (fun p hp => foldRows_out hp) fun p hp hp' => foldRows_out hp (Finset.mem_sdiff.1 hp').1
  have F1 : ∀ v, Integrable (F (k v, G v)) ((dataLaw K b P).prod ν) := fun v =>
    ((rd v).1.const_mul _).congr (Filter.Eventually.of_forall fun w => (hF (k v, G v) w).symm)
  have hc : (0 : ℝ) ≤ ((K - 1) * b : ℕ) / h := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have F2 : ∀ v, ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) ≤ ∫ w, F (k v, G v) w ∂(dataLaw K b P).prod ν := fun v => by
    simp only [hF]
    rw [integral_const_mul, (rd v).2]
    exact (slope_le a hR hK hh hhb).trans
      (mul_le_mul_of_nonneg_left (fit_drop a a' hR (card_outFold (k v)) (c v) Finset.sdiff_subset) hc)
  have eF : ∀ ω, Shat ω = F (k ω.2.2, G ω.2.2) (ω.1, ω.2.1) := fun ω => by
    rw [hShat, hF, svar_foldRows]
    simp only [hy1, he1]
  have hm : ∀ s : Fin K × Finset (Fin K × Fin b), MeasurableSet {v | (k v, G v) = s} := fun s => by
    have : {v | (k v, G v) = s} = {v | k v = s.1 ∧ G v = s.2} := by ext v; exact Prod.ext_iff
    rw [this]; exact hkG s.1 s.2
  obtain ⟨m1, m2, m3⟩ := mix (μ₁ := dataLaw K b P) (μ₂ := ν) (ρ := ρ) hm F1
  have S1 : Integrable Shat ((dataLaw K b P).prod (ν.prod ρ)) := m1.congr (Filter.Eventually.of_forall fun ω => (eF ω).symm)
  have S2 : ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) ≤ ∫ ω, Shat ω ∂(dataLaw K b P).prod (ν.prod ρ) := by
    simp only [eF]
    rw [m2]
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) m3 F2)
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨D1.add S1, ?_⟩
  rw [integral_add D1 S1, D2]
  simp only [hRhat, hRb, he1]
  rw [row_cv a hK1 (by omega)]
  have c := (le_abs_self _).trans (rowCross_le a hR hK1 (by omega))
  linarith

end Reciprocity
