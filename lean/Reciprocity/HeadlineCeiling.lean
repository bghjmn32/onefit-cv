import Reciprocity.HeadlineLimit
/-! # Headline: a ceiling for the omitted covariance that depends on the number of folds alone

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

universe u v

/-- The largest value of the limit curve is taken at `1 / e`. -/
lemma limit_le_max {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    x * Real.log x / (q * Real.log q) ≤ 1 / (Real.exp 1 * q * Real.log (1 / q)) := by
  have l : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have k : -(x * Real.log x) ≤ 1 / Real.exp 1 := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul, neg_zero]; positivity
    · have t := Real.log_le_sub_one_of_pos (x := (Real.exp 1 * x)⁻¹) (by positivity)
      rw [Real.log_inv, Real.log_mul (Real.exp_ne_zero 1) h.ne', Real.log_exp] at t
      have t' : x * -Real.log x ≤ x * (Real.exp 1 * x)⁻¹ := mul_le_mul_of_nonneg_left (by linarith) h.le
      have e : x * (Real.exp 1 * x)⁻¹ = 1 / Real.exp 1 := by field_simp
      linarith
  have e1 : x * Real.log x / (q * Real.log q) = -(x * Real.log x) / (q * -Real.log q) := by rw [mul_neg, neg_div_neg_eq]
  have e2 : 1 / (Real.exp 1 * q * Real.log (1 / q)) = 1 / Real.exp 1 / (q * -Real.log q) := by
    rw [one_div q, Real.log_inv, div_div, mul_assoc]
  rw [e1, e2]
  exact div_le_div_of_nonneg_right k (by positivity)

/-- **A ceiling that depends on the number of folds alone.** Fix `K ≥ 3` folds and put `q = (K - 2) / (K - 1)`. For every `ε > 0` there is
a fold size `b₀` that works for all data laws and all learners at once: as soon as `b ≥ b₀`, the omitted part `C` of the variance of
`K`-fold cross-validation satisfies `|C| ≤ (1 / (e q log (1/q)) + ε) D`, where `D` is the within part. Nothing is assumed about the
correlation of the fold models. The learner is symmetric in its rows and square integrable; no stability is assumed. The constant is the
largest value of `x log x / (q log q)` on `[0,1]`, taken at `x = 1 / e`.
In the library: `omitted_covariance_le_envelope`, `points_le_limit`, `limit_le_max`. -/
theorem omitted_covariance_ceiling_large_folds (K : ℕ) (hK : 3 ≤ K) (q : ℝ) (hq : q = ((K : ℝ) - 2) / ((K : ℝ) - 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (Z : Type u) (𝒰 : Type v) [MeasurableSpace Z] [MeasurableSpace 𝒰]
      (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (L : ℕ), L = (K - 1) * b → ∀ loss : 𝒰 → Multiset Z → Z → ℝ,
      (Measurable fun w : 𝒰 × (Fin L → Z) × Z => loss w.1 (univ.val.map w.2.1) w.2.2) →
      MemLp (fun w : 𝒰 × (Fin L → Z) × Z => loss w.1 (univ.val.map w.2.1) w.2.2) 2
        (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)) →
      ∀ g : 𝒰 → Multiset Z → Z → ℝ, (∀ u S z, g u S z = loss u S z - ∫ ζ, loss u S ζ ∂P) →
      ∀ J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ,
      (∀ ω p, J ω p = g ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)) →
      ∀ D C : ℝ, D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b) →
      C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b) →
      |C| ≤ (1 / (Real.exp 1 * q * Real.log (1 / q)) + ε) * D := by
  obtain ⟨b₀, hb₀⟩ := points_le_limit hK hε
  refine ⟨max b₀ 1, fun b hb Z 𝒰 _ _ P _ ν _ L hL loss hmeas hsq g hg J hJ D C hD hC => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hmL : (K - 2) * b ≤ L := by rw [hL]; exact Nat.mul_le_mul_right b (by omega)
  have q0 : 0 < q := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    rw [hq]; exact div_pos (by linarith) (by linarith)
  have q1 : q < 1 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    rw [hq, div_lt_one (by linarith)]; linarith
  have key := (omitted_covariance_le_envelope P ν K b L ((K - 2) * b) (by omega) hb1 hL rfl loss hmeas hsq g hg J hJ D C hD hC
    _ (fun _ => rfl) (fun r => r * (((K - 2) * b).descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)) fun _ => rfl).2
    ((K - 2) * b) hmL (fun _ => 1 / (Real.exp 1 * q * Real.log (1 / q)) + ε) (concaveOn_const _ (convex_Icc 0 1)) fun r hr => by
      have a := hb₀ b (le_trans (le_max_left _ _) hb) r (hL ▸ hr)
      rw [← limitCurve_eq hK hq] at a
      have g0 := (gPt_mem b r (hL ▸ hr)).1
      have a' := a.trans (add_le_add_left (limit_le_max q0 q1 g0) ε)
      unfold aPt at a'
      rw [← hL] at a'
      exact a'
  exact key.1.trans key.2

end Reciprocity
