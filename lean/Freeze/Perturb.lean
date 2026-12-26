import CVNet.AnyLearner.Restate
/-! # Coverage when the centre and the variance estimate are both perturbed -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze

/-- The standard normal mass of an interval is at most half its length. -/
theorem gauss_Icc_half {u v : ℝ} (huv : u ≤ v) : (gaussianReal 0 1).real (Set.Icc u v) ≤ (v - u) / 2 := by
  have hpdf : ∀ x ∈ Set.Icc u v, gaussianPDFReal 0 1 x ≤ 1 / 2 := by
    intro x _
    have h3 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have h4 : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      refine one_div_le_one_div_of_le zero_lt_two ?_
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.pi_gt_three]
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 / 2 * 1 := mul_le_mul h4 h3 (Real.exp_pos _).le (by norm_num)
      _ = 1 / 2 := mul_one _
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  have h5 : ∫ x in Set.Icc u v, gaussianPDFReal 0 1 x ≤ ∫ _x in Set.Icc u v, (1 / 2 : ℝ) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn continuousOn_const.integrableOn_Icc measurableSet_Icc hpdf
  refine h5.trans (le_of_eq ?_)
  rw [setIntegral_const, Real.volume_real_Icc_of_le huv, smul_eq_mul]
  ring

/-- Widening a symmetric interval by `a` on each side adds at most `a` to its normal mass. -/
theorem gauss_widen_le {z w : ℝ} (hzw : z ≤ w) :
    (gaussianReal 0 1).real (Set.Icc (-w) w) ≤ (gaussianReal 0 1).real (Set.Icc (-z) z) + (w - z) := by
  have hsub : Set.Icc (-w) w ⊆ Set.Icc (-z) z ∪ (Set.Icc z w ∪ Set.Icc (-w) (-z)) := by
    intro x hx
    rcases lt_or_ge x (-z) with h1 | h1
    · exact Or.inr (Or.inr ⟨hx.1, h1.le⟩)
    · rcases lt_or_ge z x with h2 | h2
      · exact Or.inr (Or.inl ⟨h2.le, hx.2⟩)
      · exact Or.inl ⟨h1, h2⟩
  have h1 := gauss_Icc_half hzw
  have h2 := gauss_Icc_half (neg_le_neg hzw)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
  ring

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- **Perturbing the centre.** If the interval built from `F` and `v` has coverage error at most `ε` at every level, `v`
is below `c / 2` with probability at most `ε'`, and `F'` is within `φ` of `F` outside an event of probability `δ`, then
the interval built from `F'` and `v` has coverage error at most `ε + ε' + δ + a` at every level, where `φ ≤ a √(c / 2)`. -/
theorem coverage_perturb_centre {F F' v : X → ℝ} {c ε ε' δ φ a : ℝ} (ha0 : 0 ≤ a) (ha : φ ≤ a * √(c / 2))
    (hcov : ∀ z α : ℝ, IsTwoSided z α → |ν.real {x | |F x| ≤ z * √(v x)} - (1 - α)| ≤ ε)
    (hsmall : ν.real {x | v x < c / 2} ≤ ε') (hclose : ν.real {x | φ < |F' x - F x|} ≤ δ)
    {z α : ℝ} (hz : IsTwoSided z α) :
    |ν.real {x | |F' x| ≤ z * √(v x)} - (1 - α)| ≤ ε + ε' + δ + a := by
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hcov z α hz)
  have e1 : 0 ≤ ε' := measureReal_nonneg.trans hsmall
  have e2 : 0 ≤ δ := measureReal_nonneg.trans hclose
  obtain ⟨hz0, hzα⟩ := hz
  have key : ∀ x, c / 2 ≤ v x → |F' x - F x| ≤ φ → |F' x - F x| ≤ a * √(v x) := fun x h1 h2 =>
    h2.trans (ha.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) ha0))
  have two : ∀ y, 0 < y →
      |ν.real {x | |F x| ≤ y * √(v x)} - (gaussianReal 0 1).real (Set.Icc (-y) y)| ≤ ε := by
    intro y hy
    have := hcov y (1 - (gaussianReal 0 1).real (Set.Icc (-y) y)) ⟨hy, by ring⟩
    rwa [sub_sub_cancel] at this
  have bad : ν.real ({x | v x < c / 2} ∪ {x | φ < |F' x - F x|}) ≤ ε' + δ :=
    (measureReal_union_le _ _).trans (add_le_add hsmall hclose)
  have up : ν.real {x | |F' x| ≤ z * √(v x)} ≤ ν.real {x | |F x| ≤ (z + a) * √(v x)} + (ε' + δ) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bad))
    intro x hx
    by_cases h1 : v x < c / 2
    · exact Or.inr (Or.inl h1)
    by_cases h2 : φ < |F' x - F x|
    · exact Or.inr (Or.inr h2)
    refine Or.inl ?_
    have h3 := key x (not_lt.mp h1) (not_lt.mp h2)
    have hx' : |F' x| ≤ z * √(v x) := hx
    show |F x| ≤ (z + a) * √(v x)
    have h4 : |F x| ≤ |F' x| + |F' x - F x| := by
      have := abs_sub (F' x) (F' x - F x)
      rwa [sub_sub_cancel] at this
    linarith
  have g1 := gauss_widen_le (show z ≤ z + a by linarith)
  have t1 := abs_le.mp (two (z + a) (by linarith))
  rw [← hzα, abs_le]
  refine ⟨?_, by linarith [t1.2]⟩
  rcases le_or_gt z a with hza | hza
  · have h1 := gauss_Icc_half (show -z ≤ z by linarith)
    have h2 : 0 ≤ ν.real {x | |F' x| ≤ z * √(v x)} := measureReal_nonneg
    linarith
  have lo : ν.real {x | |F x| ≤ (z - a) * √(v x)} ≤ ν.real {x | |F' x| ≤ z * √(v x)} + (ε' + δ) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bad))
    intro x hx
    by_cases h1 : v x < c / 2
    · exact Or.inr (Or.inl h1)
    by_cases h2 : φ < |F' x - F x|
    · exact Or.inr (Or.inr h2)
    refine Or.inl ?_
    have h3 := key x (not_lt.mp h1) (not_lt.mp h2)
    have hx' : |F x| ≤ (z - a) * √(v x) := hx
    show |F' x| ≤ z * √(v x)
    have h4 : |F' x| ≤ |F x| + |F' x - F x| := by
      have := abs_add_le (F x) (F' x - F x)
      rwa [add_sub_cancel] at this
    linarith
  have g2 := gauss_widen_le (show z - a ≤ z by linarith)
  have t2 := abs_le.mp (two (z - a) (by linarith))
  linarith [t2.1]

end Freeze
