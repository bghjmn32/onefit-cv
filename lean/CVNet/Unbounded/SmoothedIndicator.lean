import CVNet.Unbounded.SteinSolution
/-! # From a Stein identity to a quantitative bound for distribution functions -/

open MeasureTheory ProbabilityTheory Set

namespace CVNet
namespace Stein

/-- The indicator of `(-∞, z]` smoothed to a piecewise linear function of width `e`: 1 for `t ≤
z`, 0 for `t ≥ z + e`. -/
noncomputable def ramp (z e t : ℝ) : ℝ := max 0 (min 1 ((z + e - t) / e))

theorem ramp_nonneg (z e t : ℝ) : 0 ≤ ramp z e t := le_max_left _ _
theorem ramp_le_one (z e t : ℝ) : ramp z e t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem ramp_eq_one {z e t : ℝ} (he : 0 < e) (h : t ≤ z) : ramp z e t = 1 := by
  have h1 : 1 ≤ (z + e - t) / e := by rw [le_div_iff₀ he]; linarith
  unfold ramp; rw [min_eq_left h1, max_eq_right zero_le_one]
theorem ramp_eq_zero {z e t : ℝ} (he : 0 < e) (h : z + e ≤ t) : ramp z e t = 0 := by
  have h1 : (z + e - t) / e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
  unfold ramp; exact max_eq_left ((min_le_right _ _).trans h1)
theorem ramp_lip {e : ℝ} (he : 0 < e) (z x y : ℝ) : |ramp z e x - ramp z e y| ≤ 1 / e * |x - y| := by
  unfold ramp
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have h1 : (z + e - x) / e - (z + e - y) / e = -(1 / e * (x - y)) := by ring
  rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / e)]
theorem continuous_ramp (z e : ℝ) : Continuous (ramp z e) := by unfold ramp; fun_prop

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integrable_ramp {X : Ω → ℝ} (hX : Measurable X) (z e : ℝ) : Integrable (fun x => ramp z e (X x)) μ :=
  Integrable.of_bound ((continuous_ramp z e).measurable.comp hX).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ _)

theorem le_ramp {X : Ω → ℝ} (hX : Measurable X) {e : ℝ} (he : 0 < e) (z : ℝ) : μ.real {x | X x ≤ z} ≤ ∫ x, ramp z e (X x) ∂μ := by
  have hm : MeasurableSet {x | X x ≤ z} := measurableSet_le hX measurable_const
  rw [← integral_indicator_one hm]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hm) (integrable_ramp μ hX z e) fun x => ?_
  by_cases h : x ∈ {x | X x ≤ z}
  · rw [indicator_of_mem h]
    exact le_of_eq (ramp_eq_one he h).symm
  · rw [indicator_of_notMem h]; exact ramp_nonneg _ _ _

theorem ramp_le {X : Ω → ℝ} (hX : Measurable X) {e : ℝ} (he : 0 < e) (z : ℝ) : ∫ x, ramp z e (X x) ∂μ ≤ μ.real {x | X x ≤ z + e} := by
  have hm : MeasurableSet {x | X x ≤ z + e} := measurableSet_le hX measurable_const
  rw [← integral_indicator_one hm]
  refine integral_mono (integrable_ramp μ hX z e) ((integrable_const (1 : ℝ)).indicator hm) fun x => ?_
  by_cases h : x ∈ {x | X x ≤ z + e}
  · rw [indicator_of_mem h]; exact ramp_le_one _ _ _
  · rw [indicator_of_notMem h]
    exact le_of_eq (ramp_eq_zero he (le_of_lt (not_le.mp h)))

end

theorem gauss_lip {u v : ℝ} (h : u ≤ v) : (gaussianReal 0 1).real (Iic v) ≤ (gaussianReal 0 1).real (Iic u) + (v - u) := by
  have h1 : Iic v ⊆ Iic u ∪ Ioc u v := fun t ht => by
    rcases le_or_gt t u with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2, ht⟩
  refine ((measureReal_mono h1).trans (measureReal_union_le _ _)).trans (add_le_add le_rfl ?_)
  have hpdf : ∀ t, gaussianPDFReal 0 1 t ≤ 1 := fun t => by
    rw [gaussianPDFReal]
    refine (mul_le_mul ?_ (Real.exp_le_one_iff.mpr ?_) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    · refine inv_le_one_of_one_le₀ ?_
      rw [Real.one_le_sqrt]
      have := Real.pi_gt_three
      push_cast; linarith
    · have h3 : 0 ≤ (t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
      rw [neg_div]; linarith
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg 0 1 t)]
  calc ∫ t in Ioc u v, gaussianPDFReal 0 1 t ≤ ∫ _t in Ioc u v, (1 : ℝ) :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn (integrableOn_const (by simp)) measurableSet_Ioc fun t _ => hpdf t
    _ = v - u := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le h]

theorem kolm_of_ramp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {e ρ : ℝ} (he : 0 < e)
    (H : ∀ z, |∫ x, ramp z e (X x) ∂μ - ∫ t, ramp z e t ∂gaussianReal 0 1| ≤ ρ) (u : ℝ) :
    |μ.real {x | X x ≤ u} - (gaussianReal 0 1).real (Iic u)| ≤ ρ + e := by
  have a1 := le_ramp μ hX he u
  have a2 := (abs_le.mp (H u)).2
  have a3 : ∫ t, ramp u e t ∂gaussianReal 0 1 ≤ (gaussianReal 0 1).real (Iic (u + e)) := ramp_le (gaussianReal 0 1) measurable_id he u
  have a4 := gauss_lip (by linarith : u ≤ u + e)
  have b1 := ramp_le μ hX he (u - e)
  have b2 := (abs_le.mp (H (u - e))).1
  have b3 : (gaussianReal 0 1).real (Iic (u - e)) ≤ ∫ t, ramp (u - e) e t ∂gaussianReal 0 1 := le_ramp (gaussianReal 0 1) measurable_id he (u - e)
  have b4 := gauss_lip (by linarith : u - e ≤ u)
  rw [sub_add_cancel] at b1
  rw [abs_le]
  constructor <;> linarith

theorem stein_smooth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {W Lam : Ω → ℝ} (hW : Measurable W) {B : ℝ}
    (hWb : ∀ ω, |W ω| ≤ B) (hL : Measurable Lam) {G : ℝ} (hLb : ∀ ω, |Lam ω| ≤ G) {s r e : ℝ} (hs : 0 < s)
    (hst : NormalApprox.SteinId μ W Lam r) (he : ∫ ω, |Lam ω - s ^ 2| ∂μ ≤ e) {h : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (h0 : ∀ t, 0 ≤ h t) (h1 : ∀ t, h t ≤ 1)
    (hLip : ∀ x y, |h x - h y| ≤ l * |x - y|) :
    |∫ ω, h (W ω / s) ∂μ - ∫ t, h t ∂gaussianReal 0 1| ≤ (2 * l + 3) * (r / s ^ 3) + 3 * (e / s ^ 2) := by
  obtain ⟨f, f', hd, b1, b2, hlip, heq⟩ := exists_sol hl h0 h1 hLip
  set c : ℝ := ∫ t, h t ∂gaussianReal 0 1 with hc
  have hfm : Measurable f := (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
  have hf'c : Continuous f' := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * l + 3, by linarith⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact hlip x y
  have hhm : Measurable h := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨l, hl⟩) fun x y => ?_).continuous.measurable
    rw [Real.dist_eq, Real.dist_eq]; exact hLip x y
  have hint : ∀ {g : Ω → ℝ} (D : ℝ), Measurable g → (∀ ω, |g ω| ≤ D) → Integrable g μ :=
    fun D hg hD => Integrable.of_bound hg.aestronglyMeasurable D (ae_of_all _ hD)
  have hX : Measurable fun ω => W ω / s := hW.div_const s
  set L : ℝ := (2 * l + 3) / (2 * s ^ 2) with hLdef
  have hL0 : 0 ≤ L := by positivity
  have key := hst (fun x => f (x / s) / 2) (fun x => f' (x / s) / (2 * s)) L hL0
    (fun x => by
      have h2 := ((hd (x / s)).comp x ((hasDerivAt_id x).div_const s)).div_const 2
      have e1 : f' (x / s) / (2 * s) = f' (x / s) * (1 / s) / 2 := by field_simp
      rw [e1]; exact h2)
    (fun x y => by
      have h2 := hlip (x / s) (y / s)
      have e1 : f' (x / s) / (2 * s) - f' (y / s) / (2 * s) = (f' (x / s) - f' (y / s)) / (2 * s) := by ring
      have e2 : |x / s - y / s| = |x - y| / s := by rw [← sub_div, abs_div, abs_of_pos hs]
      rw [e1, abs_div, abs_of_pos (by positivity : 0 < 2 * s), div_le_iff₀ (by positivity)]
      rw [e2] at h2
      refine h2.trans (le_of_eq ?_)
      rw [hLdef]; field_simp)
    (fun x => by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_one two_pos]; exact b1 _)
    (fun x => by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
      have h2 : |f' (x / s)| / (2 * s) ≤ 3 / (2 * s) := div_le_div_of_nonneg_right (b2 _) (by positivity)
      refine h2.trans ?_
      have h3 : 3 / (2 * s) ≤ 3 / (2 * s ^ 2) + 1 := by
        rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hs (by nlinarith [sq_nonneg (4 * s - 3)] : (0 : ℝ) < 2 * s ^ 2 - 3 * s + 3)]
      have h4 : 3 / (2 * s ^ 2) ≤ L := div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith)
  have hid : ∀ ω, h (W ω / s) - c = -(2 / s) * (W ω * (f (W ω / s) / 2) - f' (W ω / s) / (2 * s) * Lam ω)
      - f' (W ω / s) * ((Lam ω - s ^ 2) / s ^ 2) := fun ω => by
    rw [← heq (W ω / s)]; field_simp; ring
  have i1 : Integrable (fun ω => W ω * (f (W ω / s) / 2)) μ := hint (|B| * 1) (hW.mul ((hfm.comp hX).div_const 2)) fun ω => by
    rw [abs_mul]
    refine mul_le_mul ((hWb ω).trans (le_abs_self B)) ?_ (abs_nonneg _) (abs_nonneg _)
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_one two_pos]; exact b1 _
  have i2 : Integrable (fun ω => f' (W ω / s) / (2 * s) * Lam ω) μ :=
    hint (3 / (2 * s) * |G|) (((hf'c.measurable.comp hX).div_const _).mul hL) fun ω => by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
      exact mul_le_mul (div_le_div_of_nonneg_right (b2 _) (by positivity)) ((hLb ω).trans (le_abs_self G)) (abs_nonneg _) (by positivity)
  have hLs : Integrable (fun ω => Lam ω - s ^ 2) μ := (hint G hL hLb).sub (integrable_const _)
  have i3 : Integrable (fun ω => f' (W ω / s) * ((Lam ω - s ^ 2) / s ^ 2)) μ := by
    refine (hLs.abs.const_mul (3 / s ^ 2)).mono' ((hf'c.measurable.comp hX).mul ((hL.sub_const _).div_const _)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2)]
    calc |f' (W ω / s)| * (|Lam ω - s ^ 2| / s ^ 2) ≤ 3 * (|Lam ω - s ^ 2| / s ^ 2) := mul_le_mul_of_nonneg_right (b2 _) (by positivity)
      _ = 3 / s ^ 2 * |Lam ω - s ^ 2| := by ring
  have i4 : Integrable (fun ω => h (W ω / s)) μ := hint 1 (hhm.comp hX) fun ω => by rw [abs_of_nonneg (h0 _)]; exact h1 _
  have e1 : ∫ ω, h (W ω / s) ∂μ - c = -(2 / s) * (∫ ω, W ω * (f (W ω / s) / 2) ∂μ - ∫ ω, f' (W ω / s) / (2 * s) * Lam ω ∂μ)
      - ∫ ω, f' (W ω / s) * ((Lam ω - s ^ 2) / s ^ 2) ∂μ := by
    have h2 : ∫ ω, h (W ω / s) ∂μ - c = ∫ ω, (h (W ω / s) - c) ∂μ := by
      rw [integral_sub i4 (integrable_const c), integral_const, probReal_univ, one_smul]
    have i5 : Integrable (fun ω => -(2 / s) * (W ω * (f (W ω / s) / 2) - f' (W ω / s) / (2 * s) * Lam ω)) μ := (i1.sub i2).const_mul _
    rw [h2]
    simp only [hid]
    rw [integral_sub i5 i3, integral_const_mul, integral_sub i1 i2]
  have e2 : |∫ ω, f' (W ω / s) * ((Lam ω - s ^ 2) / s ^ 2) ∂μ| ≤ 3 * (e / s ^ 2) := by
    have h2 : |∫ ω, f' (W ω / s) * ((Lam ω - s ^ 2) / s ^ 2) ∂μ| ≤ ∫ ω, 3 / s ^ 2 * |Lam ω - s ^ 2| ∂μ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hLs.abs.const_mul _) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2)]
      calc |f' (W ω / s)| * (|Lam ω - s ^ 2| / s ^ 2) ≤ 3 * (|Lam ω - s ^ 2| / s ^ 2) := mul_le_mul_of_nonneg_right (b2 _) (by positivity)
        _ = 3 / s ^ 2 * |Lam ω - s ^ 2| := by ring
    refine h2.trans ?_
    rw [integral_const_mul]
    calc 3 / s ^ 2 * ∫ ω, |Lam ω - s ^ 2| ∂μ ≤ 3 / s ^ 2 * e := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 3 * (e / s ^ 2) := by ring
  rw [e1]
  refine (abs_sub _ _).trans (add_le_add ?_ e2)
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / s)]
  calc 2 / s * |∫ ω, W ω * (f (W ω / s) / 2) ∂μ - ∫ ω, f' (W ω / s) / (2 * s) * Lam ω ∂μ| ≤ 2 / s * (L * r) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (2 * l + 3) * (r / s ^ 3) := by rw [hLdef]; field_simp

end Stein
end CVNet
