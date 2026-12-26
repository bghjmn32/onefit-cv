import OneFit.Base
/-! # One more fit is enough

From the mean error of one reading to the interval. One pair of folds is read once with one additional model; the number `Ĉ₁`
estimates the missing term of the variance, and the interval built from it has the nominal coverage. The mean error of one
reading enters as the hypothesis `PairMean`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs MeanClose Reads pairTarget Cn_eq_pairTarget reads_of_mean)

namespace OneFit

universe u

namespace BlkE

theorem rate_pos {K b h : ℕ} {ℓ : ℝ} (hK : 0 < K) (hb : 0 < b) (hh : 0 < h) (hℓ : 0 ≤ ℓ) : 0 < rate K b h ℓ := by
  unfold rate; positivity

/-- For groups of size at least `√n` the error `ℓ² n^{-1/2}` of the within-fold part is at most the error of the reading. -/
theorem sq_div_sqrt_le_rate {K b h : ℕ} {ℓ : ℝ} (hn : 0 < (K : ℝ) * b) (hh : √((K : ℝ) * b) ≤ h) (hℓ : 1 ≤ ℓ) :
    ℓ ^ 2 / √((K : ℝ) * b) ≤ 1 * rate K b h ℓ := by
  have hs := Real.sqrt_pos.mpr hn
  have hh0 : (0 : ℝ) < h := hs.trans_le hh
  have h1 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ (by norm_num)
  have h2 : ℓ ^ 2 / √((K : ℝ) * b) ≤ ℓ ^ 3 * h / ((K : ℝ) * b) := by
    rw [div_le_div_iff₀ hs hn]
    calc ℓ ^ 2 * ((K : ℝ) * b) = ℓ ^ 2 * (√((K : ℝ) * b) * √((K : ℝ) * b)) := by rw [Real.mul_self_sqrt hn.le]
      _ ≤ ℓ ^ 3 * (h * √((K : ℝ) * b)) := mul_le_mul h1 (mul_le_mul_of_nonneg_right hh hs.le) (by positivity) (by positivity)
      _ = _ := by ring
  have h3 : 0 ≤ (K : ℝ) * b / (h * √(h : ℝ)) := by positivity
  unfold rate
  linarith

/-- The group is not empty when its size is at least `√n`. -/
theorem size_pos {K b h : ℕ} (hn : 0 < (K : ℝ) * b) (hh : √((K : ℝ) * b) ≤ h) : 0 < h := by
  exact_mod_cast (Real.sqrt_pos.mpr hn).trans_le hh

theorem mul_pos_of {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) : 0 < (K : ℝ) * b := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h2 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  positivity

end BlkE

/-- **From the mean error of an estimate to the interval, with the rate of one more fit.** The estimate may use any random
numbers that are independent of the data. -/
theorem reads_of_close {K : ℕ} (hK : 2 ≤ K) (A₀ c₀ Cω κ₀ C₂ : ℝ) (hc : 0 < c₀) (hC2 : 0 ≤ C₂) (hκ : 0 ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ)
      (A : CVNet.CVArray Z K b) (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h →
      ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (Ĉ : (CVNet.Pt K b → Z) × Y → ℝ),
        Measurable Ĉ → MeanClose (CVNet.sampleLaw K b P) Q Ĉ (A.Cn P) (C₂ * rate K b h ℓ) →
        Reads A P Q Ĉ κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := reads_of_mean.{u} hK A₀ c₀ (max Cω 0) κ₀ C₂ 1 hc hC2 (le_max_right _ _) hκ le_rfl
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T hh Y _ Q _ Ĉ mC H => ?_⟩
  have hn := BlkE.mul_pos_of hK hb
  have h0 := BlkE.size_pos hn hh
  have T1 := (T.weaken le_rfl (le_max_left Cω 0)).toTables (by omega : 1 ≤ 2 * h)
  exact hC Z P b A ℓ hb T1 Y Q Ĉ _ (BlkE.rate_pos (by omega) (by omega) h0 (by linarith [T.one_le]))
    (BlkE.sq_div_sqrt_le_rate hn hh T.one_le) mC H

/-- **One more fit is enough.** The learner may be any rule whose deletion tables stay bounded after up to `2h` points have been
removed, with pairs of folds that contribute equally. After the `K`-fold run one more model is trained, the model of fold `q`
without a random group of about `h` points of fold `k`, where `√n ≤ h ≤ b / 4`. The number `Ĉ₁` read from it is within
`C (n h^{-3/2} + ℓ³ h / n)` of the missing term in mean, and the intervals built from it have the nominal coverage. -/
theorem one_more_fit_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → Reads A P (dice b) (fun y => Cone A s A₀ h k q y.1 y.2) κ₀ C (rate K b h ℓ)
        (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C₂, hC20, hC₂⟩ := H
  obtain ⟨C, hC0, hC⟩ := reads_of_close.{u} hK A₀ c₀ Cω κ₀ C₂ hc hC20 hκ
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T h1 h2 hE k q hkq => ?_⟩
  refine hC Z P b h A ℓ hb T h1 _ _ _ (measurable_Cone A s A₀ h k q) ?_
  rw [Cn_eq_pairTarget hK (by omega) A P T.bdd hE hkq]
  exact hC₂ Z P b h A c₀ ℓ hb T h1 h2 k q hkq

end OneFit
