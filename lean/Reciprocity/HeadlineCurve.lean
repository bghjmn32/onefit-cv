import Reciprocity.HeadlineOwnSlope
/-! # Headline: the covariance of two models as a function of the number of shared rows

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

attribute [local irreducible] gl glL

section Curve
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ}

lemma ov_nonneg (h : SqAt T P ν n) {c : ℕ} (hc : c ≤ n) : 0 ≤ ov T P ν n c := by
  rw [ov_eq_sum h hc]
  exact Finset.sum_nonneg fun r hr => mul_nonneg (Nat.cast_nonneg _) (coef_nonneg h (by have := Finset.mem_range.1 hr; omega))

lemma ov_mono (h : SqAt T P ν n) {c c' : ℕ} (hcc : c ≤ c') (hc : c' ≤ n) : ov T P ν n c ≤ ov T P ν n c' := by
  rw [ov_eq_sum h hc, ov_eq_sum h (hcc.trans hc)]
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hcc)
    (coef_nonneg h (by have := Finset.mem_range.1 hk; omega))

/-- The last value of the curve is the second moment of the centred loss. -/
lemma ov_last (h : SqAt T P ν n) : ov T P ν n n
    = ∫ q : 𝒰 × (Fin n → Z) × Z, gl T P q.1 (rows q.2.1) q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ : Fin n => P).prod P) := by
  rw [← fresh_sq h (A := (univ : Finset (Fin n))) (by rw [Finset.card_univ, Fintype.card_fin]),
    ← Ladder.mp_integral (mp_left_comm (Measure.pi fun _ : Fin n => P) ν P) h.gsq.integrable_sq.aestronglyMeasurable]
  rfl

end Curve

/-- **The covariance of two models rises, at a growing rate, with the number of shared rows.** The learner `loss u S z` is symmetric in its
training rows `S` and square integrable at training size `L`; `g` is the loss minus the risk of the same model. `R c` is the covariance, at
one new row, of the centred losses of two models that are trained with the same seed on `L` rows each and share exactly `c` of them. For
`c ≤ L` the curve `R` is nonnegative and nondecreasing, its increments `R (c+1) - R c` do not decrease, and its last value is the second
moment of the centred loss. In the library: `ov_mono`, `ov_convex`, `ov_last`. -/
theorem shared_rows_curve {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] (P : Measure Z) [IsProbabilityMeasure P]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (L : ℕ) (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 → Multiset Z → Z → ℝ) (hg : ∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P)
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
          g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
        fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))]) :
    (∀ c ≤ L, 0 ≤ R c) ∧ (∀ c c', c ≤ c' → c' ≤ L → R c ≤ R c') ∧
    (∀ c c', c ≤ c' → c' + 1 ≤ L → R (c + 1) - R c ≤ R (c' + 1) - R c') ∧
    R L = ∫ q : 𝒰 × (Fin L → Z) × Z, g q.1 (univ.val.map q.2.1) q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ : Fin L => P).prod P) := by
  have hs : SqAt loss P ν L := ⟨hmeas, hsq⟩
  obtain rfl : g = gl loss P := by funext u S z; rw [hg]; unfold gl; rfl
  have eR : ∀ c, R c = ov loss P ν L c := fun c => by rw [hR c]; exact cov_eq_ov loss P ν _ c
  simp only [eR]
  exact ⟨fun c hc => ov_nonneg hs hc, fun c c' h1 h2 => ov_mono hs h1 h2, fun c c' h1 h2 => ov_convex hs h1 h2, ov_last hs⟩

/-- **The same curve for randomised learners.** Here `loss (u, w) l z` may depend on the order of the training rows `l`; two models share
`u` and exactly `c` of their `L` training rows and draw their own `w`; the loss averaged over `w` does not depend on the order (`hsym`).
For `c ≤ L` the curve `R` is again nonnegative and nondecreasing with increments that do not decrease. Its last value is at most the second
moment of the centred loss of one model: the difference is the noise of the fresh randomness. In the library: `own_cov`, `ov_mono`,
`ov_convex`, `own_mean_le`. -/
theorem shared_rows_curve_own_seeds {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] (P : Measure Z)
    [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (κ : Measure 𝒲) [IsProbabilityMeasure κ] (L : ℕ)
    (loss : 𝒰 × 𝒲 → List Z → Z → ℝ)
    (hsym : ∀ u z (l l' : List Z), l.Perm l' → ∫ w, loss (u, w) l z ∂κ = ∫ w, loss (u, w) l' z ∂κ)
    (hmeas : Measurable fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2)
    (hsq : MemLp (fun q : (𝒰 × 𝒲) × (Fin L → Z) × Z => loss q.1 (List.ofFn q.2.1) q.2.2) 2
      ((ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (g : 𝒰 × 𝒲 → List Z → Z → ℝ) (hg : ∀ s l z, g s l z = loss s l z - ∫ ζ, loss s l ζ ∂P)
    (R : ℕ → ℝ)
    (hR : ∀ c, R c = cov[fun ω : 𝒰 × Z × (Fin c → Z) × ((Fin (L - c) → Z) × 𝒲) × ((Fin (L - c) → Z) × 𝒲) =>
          g (ω.1, ω.2.2.2.1.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.1.1) ω.2.1,
        fun ω => g (ω.1, ω.2.2.2.2.2) (List.ofFn ω.2.2.1 ++ List.ofFn ω.2.2.2.2.1) ω.2.1;
        ν.prod (P.prod ((Measure.pi fun _ => P).prod (((Measure.pi fun _ => P).prod κ).prod ((Measure.pi fun _ => P).prod κ))))]) :
    (∀ c ≤ L, 0 ≤ R c) ∧ (∀ c c', c ≤ c' → c' ≤ L → R c ≤ R c') ∧
    (∀ c c', c ≤ c' → c' + 1 ≤ L → R (c + 1) - R c ≤ R (c' + 1) - R c') ∧
    R L ≤ ∫ q : (𝒰 × 𝒲) × (Fin L → Z) × Z, g q.1 (List.ofFn q.2.1) q.2.2 ^ 2
      ∂(ν.prod κ).prod ((Measure.pi fun _ : Fin L => P).prod P) := by
  obtain ⟨Q, hQ⟩ := exists_mean hsym
  have hs : SqAtL loss P (ν.prod κ) L := ⟨hmeas, hsq⟩
  have hq := hs.mean hQ
  obtain rfl : g = glL loss P := by funext u S z; rw [hg, glL_eq]
  have eR : ∀ c ≤ L, R c = ov Q P ν L c := fun c hc => by rw [hR c]; exact own_cov hs hQ hc
  refine ⟨fun c hc => by rw [eR c hc]; exact ov_nonneg hq hc,
    fun c c' h1 h2 => by rw [eR c (h1.trans h2), eR c' h2]; exact ov_mono hq h1 h2,
    fun c c' h1 h2 => by rw [eR _ h2, eR c' (by omega), eR _ (by omega), eR c (by omega)]; exact ov_convex hq h1 h2, ?_⟩
  rw [eR L le_rfl]
  exact own_mean_le hs hQ

end Reciprocity
