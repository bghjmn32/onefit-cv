import Reciprocity.Mix
import Reciprocity.Bridge
/-! # Headline: one planned refit without some rows never makes the error bar too short on average

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl

section Refit
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K b t : ℕ} {G : Finset (Fin K × Fin b)}

/-- The reading of the planned refit, for a fixed fold and fixed removed rows. -/
theorem refit_mean (h : SqAt T P ν ((K - 1) * b)) (h' : SqAt T P ν ((K - 1) * b - t)) (hb : 2 ≤ b) {k : Fin K} (hG : G.card = t)
    (hGk : ∀ q ∈ G, q.1 ≠ k) :
    Integrable (fun w : (Fin K × Fin b → Z) × 𝒰 => svar (foldRows b k) fun p =>
      T w.2 ((outFold K b k).val.map w.1) (w.1 p) - T w.2 ((outFold K b k \ G).val.map w.1) (w.1 p)) ((Measure.pi fun _ => P).prod ν) ∧
    ov T P ν ((K - 1) * b) ((K - 1) * b) - ov T P ν ((K - 1) * b) ((K - 1) * b - t)
      ≤ ∫ w : (Fin K × Fin b → Z) × 𝒰, svar (foldRows b k) (fun p =>
        T w.2 ((outFold K b k).val.map w.1) (w.1 p) - T w.2 ((outFold K b k \ G).val.map w.1) (w.1 p)) ∂(Measure.pi fun _ => P).prod ν := by
  have hs : G ⊆ outFold K b k := fun q hq => mem_outFold.2 (hGk q hq)
  have c : (outFold K b k \ G).card = (K - 1) * b - t := by rw [Finset.card_sdiff_of_subset hs, card_outFold, hG]
  obtain ⟨r1, r2⟩ := two_reading (B := foldRows b k) h h' (card_outFold k) c (by rw [card_foldRows]; exact hb)
    (fun p hp => foldRows_out hp) fun p hp hp' => foldRows_out hp (Finset.mem_sdiff.1 hp').1
  refine ⟨r1, ?_⟩
  rw [r2]
  exact drop_sq h h' (card_outFold k) c Finset.sdiff_subset

end Refit

/-- **One planned refit never gives too short an error bar on average.** The learner `loss u S z` is symmetric in its training rows `S`,
uses one seed `u` for all fits, and is square integrable at the training sizes `L = (K - 1) b` and `L - h`. Before the data are seen, a
fold `k v` and `h ≤ b` rows `G v` outside this fold are chosen, by any rule that is independent of the data and of the seed. After
`K`-fold cross-validation the model of fold `k v` is trained once more without the rows `G v`, and `y ω i` is the change of the loss at the
`i`-th held-out row of this fold. `Dhat` is the usual variance estimate, the average within-fold sample variance of the held-out losses
`e`; `Shat` is `L / h` times the sample variance of `y`. Then `Dhat + Shat` is integrable and its mean is at least the variance of
`√n (Rhat - Rbar)`, where `Rhat` is the cross-validation average and `Rbar` the mean risk of the `K` fold models. With `R c` the
covariance at a new row of the centred losses of two models that share `c` of their `L` training rows, the mean of `Dhat` is `R L`, and the
mean of `Shat` is at least `L / h` times `R L - R (L - h)`, which is what one more fit from a second split reads in `swap_never_short`.
No stability is assumed and neither `h` nor `b` has to grow. In the library: `refit_mean`, `dhat_mean`, `gap_le`. -/
theorem planned_refit_never_short {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L h : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (hh : 1 ≤ h) (hhb : h ≤ b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (hmeas' : Measurable fun q : 𝒰 × (Fin (L - h) → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq' : MemLp (fun q : 𝒰 × (Fin (L - h) → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin (L - h) => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))])
    (k : 𝒱 → Fin K) (G : 𝒱 → Finset (Fin K × Fin b)) (hkG : ∀ l s, MeasurableSet {v | k v = l ∧ G v = s})
    (hG : ∀ v, (G v).card = h) (hGk : ∀ v, ∀ q ∈ G v, q.1 ≠ k v)
    (e : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (y : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin b → ℝ)
    (hy : ∀ ω i, y ω i = e ω (k ω.2.2, i)
      - loss ω.2.1 ((univ.filter fun q => q.1 ≠ k ω.2.2 ∧ q ∉ G ω.2.2).val.map ω.1) (ω.1 (k ω.2.2, i)))
    (Rhat Rbar Dhat Shat : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hShat : ∀ ω, Shat ω = L / h * ((∑ i, (y ω i - (∑ j, y ω j) / b) ^ 2) / (b - 1))) :
    Integrable (fun ω => Dhat ω + Shat ω) ((Measure.pi fun _ => P).prod (ν.prod ρ)) ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = R L ∧
    L / h * (R L - R (L - h)) ≤ ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) ∧
    Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod (ν.prod ρ)]
      ≤ ∫ ω, (Dhat ω + Shat ω) ∂(Measure.pi fun _ => P).prod (ν.prod ρ) := by
  subst hL
  have hs : SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  have hs' : SqAt loss P ν ((K - 1) * b - h) := ⟨hmeas', hsq'⟩
  obtain rfl : g = gl loss P := by funext u S z; rw [hg]; unfold gl; rfl
  have eR : ∀ c, R c = ov loss P ν ((K - 1) * b) c := fun c => by rw [hR c]; exact cov_eq_ov loss P ν _ c
  have hK1 : 1 ≤ K := by omega
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  have eG : ∀ (l : Fin K) (s : Finset (Fin K × Fin b)), (univ.filter fun q : Fin K × Fin b => q.1 ≠ l ∧ q ∉ s) = outFold K b l \ s :=
    fun l s => by ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_outFold]
  simp only [eS] at he hRbar
  simp only [eG] at hy
  -- the within part
  obtain ⟨d1, d2⟩ := dhat_mean hs hK1 hb
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => loss ω.2.1 ((outFold K b k).val.map ω.1) (ω.1 p)) / K := fun ω => by
    rw [hDhat]; simp only [svar_foldRows, he]
  have D1 : Integrable Dhat ((Measure.pi fun _ => P).prod (ν.prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : ∫ ω, Dhat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) = ov loss P ν ((K - 1) * b) ((K - 1) * b) := by
    simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the refit
  obtain ⟨F, hF⟩ : ∃ F : Fin K × Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × 𝒰 → ℝ, ∀ s w, F s w =
      ((K - 1) * b : ℕ) / h * svar (foldRows b s.1) fun p =>
        loss w.2 ((outFold K b s.1).val.map w.1) (w.1 p) - loss w.2 ((outFold K b s.1 \ s.2).val.map w.1) (w.1 p) := ⟨_, fun _ _ => rfl⟩
  have r := fun v => refit_mean hs hs' hb (hG v) (hGk v)
  have F1 : ∀ v, Integrable (F (k v, G v)) ((Measure.pi fun _ => P).prod ν) := fun v =>
    ((r v).1.const_mul _).congr (Filter.Eventually.of_forall fun w => (hF (k v, G v) w).symm)
  have hc : (0 : ℝ) ≤ ((K - 1) * b : ℕ) / h := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have F2 : ∀ v, ((K - 1) * b : ℕ) / h * (ov loss P ν ((K - 1) * b) ((K - 1) * b) - ov loss P ν ((K - 1) * b) ((K - 1) * b - h))
      ≤ ∫ w, F (k v, G v) w ∂(Measure.pi fun _ => P).prod ν := fun v => by
    simp only [hF]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (r v).2 hc
  have eF : ∀ ω, Shat ω = F (k ω.2.2, G ω.2.2) (ω.1, ω.2.1) := fun ω => by
    rw [hShat, hF, svar_foldRows]
    simp only [hy, he]
  have hm : ∀ s : Fin K × Finset (Fin K × Fin b), MeasurableSet {v | (k v, G v) = s} := fun s => by
    have : {v | (k v, G v) = s} = {v | k v = s.1 ∧ G v = s.2} := by ext v; exact Prod.ext_iff
    rw [this]; exact hkG s.1 s.2
  obtain ⟨m1, m2, m3⟩ := mix (μ₁ := Measure.pi fun _ : Fin K × Fin b => P) (μ₂ := ν) (ρ := ρ) hm F1
  have S1 : Integrable Shat ((Measure.pi fun _ => P).prod (ν.prod ρ)) := m1.congr (Filter.Eventually.of_forall fun ω => (eF ω).symm)
  have S2 : ((K - 1) * b : ℕ) / h * (ov loss P ν ((K - 1) * b) ((K - 1) * b) - ov loss P ν ((K - 1) * b) ((K - 1) * b - h))
      ≤ ∫ ω, Shat ω ∂(Measure.pi fun _ => P).prod (ν.prod ρ) := by
    simp only [eF]
    rw [m2]
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) m3 F2)
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨D1.add S1, by rw [D2, eR], by rw [eR, eR]; exact S2, ?_⟩
  rw [integral_add D1 S1, D2]
  simp only [hRhat, hRbar, he]
  rw [cv_var_forget hs hK1 (by omega)]
  have := gap_le hs hK (by omega) hh hhb
  linarith

end Reciprocity
