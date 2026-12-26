import Secret.PostMom
import Secret.CrossCalc
/-! # Averages of products of two linear forms in hidden normals

`y` is a standard normal vector, `ξ` an independent variable, `a ξ`, `b ξ` coefficient vectors.
`quad_fixed`: the mean square, over `y`, of `E_ξ[⟨a ξ, y⟩ ⟨b ξ, y⟩] - c` is an average over two
independent copies of `ξ` of products of covariances (Wick's formula). -/

open MeasureTheory ProbabilityTheory Finset
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret

/-- The positive part dominates. -/
theorem ofReal_integral_le {A : Type*} [MeasurableSpace A] (μ : Measure A) (f : A → ℝ) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  · rw [integral_undef hf]; simp

section Quad
variable {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ] {S : Measure Ξ} [IsProbabilityMeasure S] {a b : Ξ → ι → ℝ}

/-- Mean square of a product of two linear forms. -/
theorem lint_prod_sq (u w : ι → ℝ) : ∫⁻ y, ENNReal.ofReal ((dot u y * dot w y) ^ 2) ∂gs ι ≤ ENNReal.ofReal (2 * dot u u ^ 2 + 2 * dot w w ^ 2) := by
  have e : ∀ y : ι → ℝ, (dot u y * dot w y) ^ 2 = (u ⬝ᵥ y) * (w ⬝ᵥ y) * ((u ⬝ᵥ y) * (w ⬝ᵥ y)) := fun y => by
    show ((u ⬝ᵥ y) * (w ⬝ᵥ y)) ^ 2 = _; ring
  simp only [e]
  have i1 : Integrable (fun y : ι → ℝ => (u ⬝ᵥ y) * (w ⬝ᵥ y) * ((u ⬝ᵥ y) * (w ⬝ᵥ y))) (gs ι) := PriceOfTable.BB.integrable_dot22 u w u w
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun y => mul_self_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := PriceOfTable.BB.wick4 u w u w
  have h2 : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ u w
    simpa only [dotProduct, sq] using h
  have h3 : dot u u = u ⬝ᵥ u := rfl
  have h4 : dot w w = w ⬝ᵥ w := rfl
  have h5 : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm _ _
  refine h1.le.trans ?_
  rw [h3, h4, h5]
  nlinarith [sq_nonneg (u ⬝ᵥ u - w ⬝ᵥ w), sq_nonneg (u ⬝ᵥ u), sq_nonneg (w ⬝ᵥ w)]

theorem memLp_quad (ma : Measurable a) (mb : Measurable b) (ha : ∫⁻ ξ, ENNReal.ofReal (dot (a ξ) (a ξ) ^ 2) ∂S ≠ ∞)
    (hb : ∫⁻ ξ, ENNReal.ofReal (dot (b ξ) (b ξ) ^ 2) ∂S ≠ ∞) :
    MemLp (fun q : (ι → ℝ) × Ξ => dot (a q.2) q.1 * dot (b q.2) q.1) 2 ((gs ι).prod S) := by
  have m1 : Measurable fun q : (ι → ℝ) × Ξ => dot (a q.2) q.1 * dot (b q.2) q.1 :=
    (measurable_dot₂ (ma.comp measurable_snd) measurable_fst).mul (measurable_dot₂ (mb.comp measurable_snd) measurable_fst)
  have m2 : Measurable fun q : (ι → ℝ) × Ξ => ENNReal.ofReal ((dot (a q.2) q.1 * dot (b q.2) q.1) ^ 2) := (m1.pow_const 2).ennreal_ofReal
  refine (memLp_two_iff_integrable_sq m1.aestronglyMeasurable).2 ⟨(m1.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => sq_nonneg _), lintegral_prod_symm _ m2.aemeasurable]
  have h1 : ∀ ξ, ∫⁻ y, ENNReal.ofReal ((dot (a ξ) y * dot (b ξ) y) ^ 2) ∂gs ι
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (dot (a ξ) (a ξ) ^ 2) + ENNReal.ofReal 2 * ENNReal.ofReal (dot (b ξ) (b ξ) ^ 2) := fun ξ => by
    refine (lint_prod_sq _ _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  refine (lintegral_mono h1).trans_lt ?_
  have m3 : Measurable fun ξ => ENNReal.ofReal (dot (a ξ) (a ξ) ^ 2) := ((measurable_dot₂ ma ma).pow_const 2).ennreal_ofReal
  have m4 : Measurable fun ξ => ENNReal.ofReal (dot (b ξ) (b ξ) ^ 2) := ((measurable_dot₂ mb mb).pow_const 2).ennreal_ofReal
  rw [lintegral_add_left (m3.const_mul _), lintegral_const_mul _ m3, lintegral_const_mul _ m4]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.lt_top⟩

/-- Integral over `y` of the product of the two centred copies. -/
theorem wick_pair (u w u' w' : ι → ℝ) (c : ℝ) :
    ∫ y, (dot u y * dot w y - c) * (dot u' y * dot w' y - c) ∂gs ι
      = (dot u w - c) * (dot u' w' - c) + dot u u' * dot w w' + dot u w' * dot w u' := by
  have i1 : Integrable (fun y : ι → ℝ => (u ⬝ᵥ y) * (w ⬝ᵥ y) * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y))) (gs ι) := PriceOfTable.BB.integrable_dot22 u w u' w'
  have i2 : Integrable (fun y : ι → ℝ => (u ⬝ᵥ y) * (w ⬝ᵥ y)) (gs ι) := (PriceOfTable.BB.memLp_dot u).integrable_mul (PriceOfTable.BB.memLp_dot w)
  have i3 : Integrable (fun y : ι → ℝ => (u' ⬝ᵥ y) * (w' ⬝ᵥ y)) (gs ι) := (PriceOfTable.BB.memLp_dot u').integrable_mul (PriceOfTable.BB.memLp_dot w')
  have e : ∀ y : ι → ℝ, (dot u y * dot w y - c) * (dot u' y * dot w' y - c)
      = ((u ⬝ᵥ y) * (w ⬝ᵥ y) * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y)) - (c * ((u ⬝ᵥ y) * (w ⬝ᵥ y)) + c * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y)))) + c * c := fun y => by
    show ((u ⬝ᵥ y) * (w ⬝ᵥ y) - c) * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y) - c) = _; ring
  have i4 : Integrable (fun y : ι → ℝ => c * ((u ⬝ᵥ y) * (w ⬝ᵥ y)) + c * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y))) (gs ι) := (i2.const_mul c).add (i3.const_mul c)
  have i5 : Integrable (fun y : ι → ℝ => (u ⬝ᵥ y) * (w ⬝ᵥ y) * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y)) - (c * ((u ⬝ᵥ y) * (w ⬝ᵥ y)) + c * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y)))) (gs ι) := i1.sub i4
  have h1 : ∫ y, (u ⬝ᵥ y) * (w ⬝ᵥ y) ∂gs ι = u ⬝ᵥ w := PriceOfTable.BB.integral_dot_mul u w
  have h2 : ∫ y, (u' ⬝ᵥ y) * (w' ⬝ᵥ y) ∂gs ι = u' ⬝ᵥ w' := PriceOfTable.BB.integral_dot_mul u' w'
  have h3 : ∫ y, (u ⬝ᵥ y) * (w ⬝ᵥ y) * ((u' ⬝ᵥ y) * (w' ⬝ᵥ y)) ∂gs ι = _ := PriceOfTable.BB.wick4 u w u' w'
  simp only [e]
  rw [integral_add i5 (integrable_const _), integral_sub i1 i4, integral_add (i2.const_mul c) (i3.const_mul c), integral_const_mul,
    integral_const_mul, h1, h2, h3, integral_const, probReal_univ, one_smul]
  show _ = ((u ⬝ᵥ w) - c) * ((u' ⬝ᵥ w') - c) + (u ⬝ᵥ u') * (w ⬝ᵥ w') + (u ⬝ᵥ w') * (w ⬝ᵥ u')
  ring

/-- Product of the two centred copies. -/
def pr2 (a b : Ξ → ι → ℝ) (c : ℝ) (y : ι → ℝ) (p : Ξ × Ξ) : ℝ :=
  (dot (a p.1) y * dot (b p.1) y - c) * (dot (a p.2) y * dot (b p.2) y - c)

theorem integrable_pr2 (ma : Measurable a) (mb : Measurable b) (ha : ∫⁻ ξ, ENNReal.ofReal (dot (a ξ) (a ξ) ^ 2) ∂S ≠ ∞)
    (hb : ∫⁻ ξ, ENNReal.ofReal (dot (b ξ) (b ξ) ^ 2) ∂S ≠ ∞) (c : ℝ) : Integrable (Function.uncurry (pr2 a b c)) ((gs ι).prod (S.prod S)) := by
  have hc : MemLp (fun q : (ι → ℝ) × Ξ => dot (a q.2) q.1 * dot (b q.2) q.1 - c) 2 ((gs ι).prod S) := (memLp_quad ma mb ha hb).sub (memLp_const c)
  have p1 : MeasurePreserving (fun q : (ι → ℝ) × (Ξ × Ξ) => (q.1, q.2.1)) ((gs ι).prod (S.prod S)) ((gs ι).prod S) :=
    (MeasurePreserving.id (gs ι)).prod measurePreserving_fst
  have p2 : MeasurePreserving (fun q : (ι → ℝ) × (Ξ × Ξ) => (q.1, q.2.2)) ((gs ι).prod (S.prod S)) ((gs ι).prod S) :=
    (MeasurePreserving.id (gs ι)).prod measurePreserving_snd
  exact ((hc.comp_measurePreserving p1).integrable_mul (hc.comp_measurePreserving p2)).congr (ae_of_all _ fun q => rfl)

/-- **Mean square of the conditional average, as an average over two independent copies.** -/
theorem quad_fixed (ma : Measurable a) (mb : Measurable b) (ha : ∫⁻ ξ, ENNReal.ofReal (dot (a ξ) (a ξ) ^ 2) ∂S ≠ ∞)
    (hb : ∫⁻ ξ, ENNReal.ofReal (dot (b ξ) (b ξ) ^ 2) ∂S ≠ ∞) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal (((∫ ξ, dot (a ξ) y * dot (b ξ) y ∂S) - c) ^ 2) ∂gs ι
      ≤ ∫⁻ p, ENNReal.ofReal ((dot (a p.1) (b p.1) - c) * (dot (a p.2) (b p.2) - c) + dot (a p.1) (a p.2) * dot (b p.1) (b p.2)
          + dot (a p.1) (b p.2) * dot (b p.1) (a p.2)) ∂S.prod S := by
  have hI : Integrable (fun q : (ι → ℝ) × Ξ => dot (a q.2) q.1 * dot (b q.2) q.1) ((gs ι).prod S) := (memLp_quad ma mb ha hb).integrable one_le_two
  have hf := integrable_pr2 ma mb ha hb c
  have h1 : ∀ᵐ y ∂gs ι, ((∫ ξ, dot (a ξ) y * dot (b ξ) y ∂S) - c) ^ 2 = ∫ p, pr2 a b c y p ∂S.prod S := by
    filter_upwards [hI.prod_right_ae] with y hy
    have h0 := integral_prod_mul (μ := S) (ν := S) (fun ξ => dot (a ξ) y * dot (b ξ) y - c) (fun ξ => dot (a ξ) y * dot (b ξ) y - c)
    rw [integral_sub hy (integrable_const c), integral_const, probReal_univ, one_smul, ← sq] at h0
    exact h0.symm
  have h2 : Integrable (fun y => ((∫ ξ, dot (a ξ) y * dot (b ξ) y ∂S) - c) ^ 2) (gs ι) := by
    refine Integrable.congr ?_ (h1.mono fun y hy => hy.symm)
    exact hf.integral_prod_left
  have h3 : ∫ y, ∫ p, pr2 a b c y p ∂S.prod S ∂gs ι = ∫ p, ∫ y, pr2 a b c y p ∂gs ι ∂S.prod S := integral_integral_swap hf
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun y => sq_nonneg _), integral_congr_ae h1, h3]
  have h4 : ∀ p : Ξ × Ξ, ∫ y, pr2 a b c y p ∂gs ι = (dot (a p.1) (b p.1) - c) * (dot (a p.2) (b p.2) - c) + dot (a p.1) (a p.2) * dot (b p.1) (b p.2)
          + dot (a p.1) (b p.2) * dot (b p.1) (a p.2) := fun p => wick_pair _ _ _ _ _
  simp only [h4]
  exact ofReal_integral_le _ _

end Quad

end Secret
