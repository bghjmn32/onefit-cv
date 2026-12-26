import Reciprocity.HeadlineSwap
import Reciprocity.EnvelopeReading
import Reciprocity.LevelEnvelope
/-! # Headline: the envelope reading of one more fit, sample by sample and in the mean

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl

namespace Level

section Learner
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K b : ℕ}

/-- The curve is nonnegative and at most its last value. -/
lemma ov_mem {n c : ℕ} (h : SqAt T P ν n) (hc : c ≤ n) : 0 ≤ ov T P ν n c ∧ ov T P ν n c ≤ ov T P ν n n := by
  rw [ov_eq_sum h hc, ov_eq_sum h le_rfl]
  have p : ∀ k ∈ range (n + 1), 0 ≤ coef T P ν n k := fun k hk => coef_nonneg h (by have := Finset.mem_range.1 hk; omega)
  exact ⟨Finset.sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _) (p k hk),
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hc) (p k hk)⟩

/-- The population bound: with `D = R L` and `G = R L - R c`, the variance `D + C` is at most `D (1 + A (1 - G / D))` for every function `A` that is
concave on `[0,1]` and lies above the points. -/
lemma population_bound {L m c : ℕ} (h : SqAt T P ν L) (hc : c ≤ L) (hm : m + 1 ≤ L) {A : ℝ → ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A)
    (hA1 : ∀ j ≤ L, (L : ℝ) * (((m + 1).choose j : ℝ) / L.choose j - (m.choose j : ℝ) / L.choose j) ≤ A ((c.choose j : ℝ) / L.choose j)) :
    ov T P ν L L + L * recip T P ν L m ≤ ov T P ν L L * (1 + A (1 - (ov T P ν L L - ov T P ν L c) / ov T P ν L L)) := by
  have h1 := (le_abs_self _).trans (abs_recip_le h hm)
  have h2 := envelope_le h hc hm hA fun r hr => by
    have := hA1 r hr
    rwa [← sub_div, ← mul_div_assoc, ordWt_eq (by omega) hr] at this
  obtain ⟨c0, c1⟩ := ov_mem h hc
  have h3 : (L : ℝ) * recip T P ν L m ≤ L * (ov T P ν L (m + 1) - ov T P ν L m) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
  rcases (c0.trans c1).eq_or_lt with d | d
  · rw [← d, mul_zero] at h2; rw [← d, zero_mul, zero_add]; exact h3.trans h2
  · rw [show 1 - (ov T P ν L L - ov T P ν L c) / ov T P ν L L = ov T P ν L c / ov T P ν L L by field_simp; ring]
    linarith [h3.trans h2]

end Learner

end Level

/-- **How short the envelope reading of one more fit can be, sample by sample and in the mean.** The learner `loss u S z` is symmetric in its
training rows `S`, uses one seed `u` for all fits, and is square integrable at training size `L = (K - 1) b`; a single point as seed space gives a
fixed seed or no seed. After `K`-fold cross-validation the rows are split once more, independently of the data and of the seed: `N v` is a new
held-out set that takes `b / K` rows from every old fold, and one more model is trained on the other `L` rows. `e ω p` is the usual held-out loss
at the row `p` and `e' ω p` the loss of the new model there. `Dhat` is the pooled within-fold sample variance of `e`, with `K b - K` degrees of
freedom; `Ghat` is half the pooled sample variance of `e' - e` over the `K` cells `N v ∩ fold k`, with `b - K` degrees of freedom.

The new model shares `c = m + b / K` training rows with each old one, `m = (K - 2) b`. `A` is the least concave majorant on `[0,1]` of the points
`(x j, Γ j)`, `Abar u` its supremum over `[u,1]`, `mu` the top value, `lam = mu / (1 + mu)`. The variance reading is `V = Dhat (1 + ψ (Ghat /
Dhat))` with `ψ t = Abar (1 - t)` for `t ≤ 1` and `ψ t = mu` for `t > 1`; it is `0` when `Dhat = 0`.

Let `D`, `G` be the means of `Dhat`, `Ghat` and `s2` the variance of `√n (Rhat - Rbar)`, where `Rhat` is the cross-validation average, `Rbar` the
mean risk of the `K` old models and `n = K b`. Then all three readings are integrable and `s2 ≤ D (1 + ψ (G / D))`. If `s2` and `G` are positive,
then for every sample, seed and split `V / s2 ≥ Y - lam (Y - X)₊ ≥ min (X, Y)`, with `X = Ghat / G` and `Y = Dhat / D`. In the mean,
`E V ≥ s2 (1 - lam E (Y - X)₊)`, and `E (Y - X)₊ = E |Y - X| / 2` when `D` and `G` are positive; if `G = 0` then `E V ≥ s2`. No normality, no
stability and no large sample is assumed. In the library: `Level.population_bound`, `level_envelope`, `envelope_reading_ratio`,
`envelope_reading_mean_of_bound`. -/
theorem envelope_reading_mean {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L m c : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b) (hc : c = m + b / K)
    -- the learner
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    -- the second split
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    -- the envelope
    (x Γ : ℕ → ℝ) (hx : ∀ j, x j = (c.choose j : ℝ) / L.choose j)
    (hΓ : ∀ j, Γ j = L * (((m + 1).choose j : ℝ) / L.choose j - (m.choose j : ℝ) / L.choose j))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ j ≤ L, Γ j ≤ A (x j))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ j ≤ L, Γ j ≤ A' (x j)) → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (Abar ψ : ℝ → ℝ) (hAbar : ∀ u ∈ Set.Icc (0 : ℝ) 1, Abar u = sSup (A '' Set.Icc u 1))
    (mu lam : ℝ) (hmu : mu = (K - 1) * (((K - 2) * b).choose (K - 2) : ℝ) / (((K - 1) * b - 1).choose (K - 2) : ℝ))
    (hlam : lam = mu / (1 + mu)) (hψ : ∀ t, ψ t = if t ≤ 1 then Abar (1 - t) else mu)
    -- what is computed from the data, the seed and the second split
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat Ghat V : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, ∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (K * b - K))
    (hGhat : ∀ ω, Ghat ω = (∑ k, ∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω p - e ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω q - e ω q)) / (b / K : ℕ)) ^ 2) / (2 * (b - K)))
    (hV : ∀ ω, V ω = Dhat ω * (1 + ψ (Ghat ω / Dhat ω)))
    -- the population quantities
    (Q : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hQ : Q = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (D G s2 : ℝ) (hD : D = ∫ ω, Dhat ω ∂Q) (hG : G = ∫ ω, Ghat ω ∂Q)
    (hs2 : s2 = Var[fun ω => √((K : ℝ) * b) * (Rhat ω - Rbar ω); Q]) :
    -- the population bound
    (Integrable Dhat Q ∧ Integrable Ghat Q ∧ Integrable V Q ∧ s2 ≤ D * (1 + ψ (G / D))) ∧
    -- every sample
    (0 < s2 → 0 < G → ∀ ω, Dhat ω / D - lam * max (Dhat ω / D - Ghat ω / G) 0 ≤ V ω / s2 ∧
      min (Ghat ω / G) (Dhat ω / D) ≤ Dhat ω / D - lam * max (Dhat ω / D - Ghat ω / G) 0) ∧
    -- the mean
    s2 * (1 - lam * ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q) ≤ ∫ ω, V ω ∂Q ∧
    (G = 0 → s2 ≤ ∫ ω, V ω ∂Q) ∧
    (0 < D → 0 < G → ∫ ω, max (Dhat ω / D - Ghat ω / G) 0 ∂Q = (∫ ω, |Dhat ω / D - Ghat ω / G| ∂Q) / 2) := by
  obtain ⟨A1, A2, A3, A4, -, A6, -⟩ := level_envelope K b L m c hK hKb hb hL hm hc x Γ hx hΓ A hA hA1 hA2 Abar hAbar mu hmu
  have up := Level.rise_of_concave A1 A2 A3 A4 hψ
  -- sizes
  have hβ : K * (b / K) = b := Nat.mul_div_cancel' hKb
  have hK1 : 1 ≤ K := by omega
  have hb2 : 2 ≤ b := hb.trans (Nat.div_le_self b K)
  have hlt : b / K < b := Nat.div_lt_self (by omega) (by omega)
  have hmL : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have hcL : c = L - (b - b / K) := by omega
  have hcL' : c ≤ L := by omega
  have hmL' : m + 1 ≤ L := by omega
  have K0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have b1 : (0 : ℝ) < b - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    linarith
  have ba : (b : ℝ) = K * (b / K : ℕ) := by exact_mod_cast hβ.symm
  have a1 : (0 : ℝ) < (b / K : ℕ) - 1 := by
    have : (2 : ℝ) ≤ (b / K : ℕ) := by exact_mod_cast hb
    linarith
  subst hL hm hQ
  have hs : SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at he hRbar
  -- the within part
  obtain ⟨d1, d2⟩ := dhat_mean hs hK1 hb2
  have eD : ∀ ω, Dhat ω = (∑ k, svar (foldRows b k) fun p => loss ω.2.1 ((outFold K b k).val.map ω.1) (ω.1 p)) / K := fun ω => by
    rw [hDhat]; simp only [svar_foldRows, he]
    rw [← Finset.sum_div, div_div]; congr 1; ring
  have D1 : Integrable Dhat ((Measure.pi fun _ => P).prod (ν.prod ρ)) :=
    ((mp_forget (ρ := ρ)).integrable_comp_of_integrable d1).congr (Filter.Eventually.of_forall fun ω => (eD ω).symm)
  have D2 : D = ov loss P ν ((K - 1) * b) ((K - 1) * b) := by
    rw [hD]; simp only [eD]
    exact (Ladder.mp_integral (mp_forget (ρ := ρ)) d1.aestronglyMeasurable).trans d2
  -- the reading of the new model
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin K × Fin b) → (Fin K × Fin b → Z) × 𝒰 → ℝ, ∀ s w, F s w =
      1 / 2 * ((∑ k, svar (s.filter fun q => q.1 = k) fun p =>
        loss w.2 ((outFold K b k).val.map w.1) (w.1 p) - loss w.2 ((univ \ s).val.map w.1) (w.1 p)) / K) := ⟨_, fun _ _ => rfl⟩
  have r := fun v => swap_mean hs hK1 hβ hb (hN v)
  have F1 : ∀ v, Integrable (F (N v)) ((Measure.pi fun _ => P).prod ν) := fun v =>
    ((r v).1.const_mul _).congr (Filter.Eventually.of_forall fun w => (hF (N v) w).symm)
  have F2 : ∀ v, ∫ w, F (N v) w ∂(Measure.pi fun _ => P).prod ν
      = ov loss P ν ((K - 1) * b) ((K - 1) * b) - ov loss P ν ((K - 1) * b) c := fun v => by
    simp only [hF]
    rw [integral_const_mul, (r v).2, ← hcL]; ring
  have eG : ∀ ω, Ghat ω = F (N ω.2.2) (ω.1, ω.2.1) := fun ω => by
    have c : ∀ k, svar ((N ω.2.2).filter fun q => q.1 = k) (fun p =>
        loss ω.2.1 ((outFold K b k).val.map ω.1) (ω.1 p) - loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
        = (∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω p - e ω p
          - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω q - e ω q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1) := fun k => by
      have c' : ∀ p ∈ (N ω.2.2).filter (fun q => q.1 = k), e ω p - e' ω p
          = loss ω.2.1 ((outFold K b k).val.map ω.1) (ω.1 p) - loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p) := fun p hp => by
        rw [he, he', (Finset.mem_filter.1 hp).2]
      rw [← svar_congr c']
      unfold svar
      rw [hN]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω q - e ω q) = -∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω q - e' ω q) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
      rw [this]; ring
    have e2 : 2 * ((b : ℝ) - K) = 2 * (K * ((b / K : ℕ) - 1)) := by rw [ba]; ring
    rw [hGhat, hF, e2]
    simp only [c]
    rw [← Finset.sum_div]
    generalize (∑ k, ∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω p - e ω p
      - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e' ω q - e ω q)) / (b / K : ℕ)) ^ 2) = S
    field_simp
  obtain ⟨m1, m2, -⟩ := mix (μ₁ := Measure.pi fun _ : Fin K × Fin b => P) (μ₂ := ν) (ρ := ρ) hNm F1
  have G1 : Integrable Ghat ((Measure.pi fun _ => P).prod (ν.prod ρ)) := m1.congr (Filter.Eventually.of_forall fun ω => (eG ω).symm)
  have G2 : G = ov loss P ν ((K - 1) * b) ((K - 1) * b) - ov loss P ν ((K - 1) * b) c := by
    rw [hG]; simp only [eG]
    rw [m2]
    simp only [F2, integral_const, probReal_univ, one_smul]
  -- signs
  have Dn : ∀ ω, 0 ≤ Dhat ω := fun ω => by
    rw [hDhat]
    refine div_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
    have := mul_pos K0 b1
    linarith
  have Gn : ∀ ω, 0 ≤ Ghat ω := fun ω => by
    rw [hGhat]
    refine div_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
    have := mul_pos K0 a1
    rw [ba]; linarith
  -- the population bound
  obtain ⟨c0, c1⟩ := Level.ov_mem hs hcL'
  have pop : s2 ≤ D * (1 + ψ (G / D)) := by
    have t1 : G / D ≤ 1 := by
      rw [D2, G2]; exact div_le_one_of_le₀ (by linarith) (c0.trans c1)
    rw [hs2]
    simp only [hRhat, hRbar, he]
    rw [cv_var_forget hs hK1 (by omega), hψ, ite_eq_left t1, D2, G2]
    exact Level.population_bound hs hcL' hmL' A1 fun j hj => by rw [← hΓ, ← hx]; exact A6 j hj
  have s0 : 0 ≤ s2 := by rw [hs2]; exact variance_nonneg _ _
  obtain ⟨t1, -, t3, t4, t5, -⟩ := envelope_reading_mean_of_bound ((Measure.pi fun _ => P).prod (ν.prod ρ)) Abar ψ mu A1 A2 A3 A4 hψ
    Dhat Ghat V (fun ω => Ghat ω / G) (fun ω => Dhat ω / D) D1 G1 Dn Gn D G s2 hD hG s0 pop _ lam rfl hlam hV (fun _ => rfl) fun _ => rfl
  refine ⟨⟨D1, G1, t1, pop⟩, fun p2 pG ω => ?_, t3, t4, t5⟩
  have pD : 0 < D := by
    refine lt_of_le_of_ne (by rw [D2]; exact c0.trans c1) fun h => ?_
    rw [← h, zero_mul] at pop; linarith
  obtain ⟨u1, u2, u3⟩ := envelope_reading_ratio Abar ψ mu A1 A2 A3 A4 hψ D G s2 pD pG p2 pop _ lam rfl hlam (Dhat ω) (Ghat ω) (V ω) _ _
    (Dn ω) (Gn ω) (hV ω) rfl rfl
  exact ⟨u2.trans u1, u3⟩

end Reciprocity
