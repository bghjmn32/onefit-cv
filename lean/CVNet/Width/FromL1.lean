import CVNet.StatD
/-! # Accurate variance estimates give accurate widths -/

open MeasureTheory Finset

namespace CVNet
universe u

theorem wid_sqrt_ratio {v s2 : ℝ} (hs : 0 < s2) : |√v / √s2 - 1| ≤ |v - s2| / s2 := by
  have hr : 0 < √s2 := Real.sqrt_pos.mpr hs
  have hrr : √s2 * √s2 = s2 := Real.mul_self_sqrt hs.le
  have e : √v / √s2 - 1 = (√v - √s2) / √s2 := by field_simp
  rw [e, abs_div, abs_of_pos hr, div_le_div_iff₀ hr hs]
  have key : |√v - √s2| * √s2 ≤ |v - s2| := by
    rcases le_total 0 v with hv | hv
    · have hvv : √v * √v = v := Real.mul_self_sqrt hv
      have h1 : v - s2 = (√v - √s2) * (√v + √s2) := by nlinarith
      rw [h1, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg v) hr.le)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg v)) (abs_nonneg _)
    · rw [Real.sqrt_eq_zero_of_nonpos hv, zero_sub, abs_neg, abs_of_pos hr, hrr,
        abs_of_nonpos (by linarith)]
      linarith
  calc |√v - √s2| * s2 = |√v - √s2| * √s2 * √s2 := by rw [mul_assoc, hrr]
    _ ≤ |v - s2| * √s2 := mul_le_mul_of_nonneg_right key hr.le

theorem wid_width_of_L1 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {V : X → ℝ}
    (hV : Integrable V μ) {s2 : ℝ} (hs : 0 < s2) :
    Integrable (fun x => |√(V x) / √s2 - 1|) μ ∧
    ∫ x, |√(V x) / √s2 - 1| ∂μ ≤ (∫ x, |V x - s2| ∂μ) / s2 := by
  have hb : Integrable (fun x => |V x - s2| / s2) μ := ((hV.sub (integrable_const _)).abs).div_const _
  have hi : Integrable (fun x => |√(V x) / √s2 - 1|) μ := by
    refine hb.mono' ?_ (ae_of_all _ fun x => ?_)
    · have hc : Continuous fun v : ℝ => |√v / √s2 - 1| :=
        ((Real.continuous_sqrt.div_const _).sub continuous_const).abs
      exact hc.comp_aestronglyMeasurable hV.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact wid_sqrt_ratio hs
  refine ⟨hi, ?_⟩
  rw [← integral_div]
  exact integral_mono hi hb fun x => wid_sqrt_ratio hs

theorem wid_width_of_L1_max {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {V : X → ℝ}
    (hV : Integrable V μ) {s2 : ℝ} (hs : 0 < s2) :
    ∫ x, |√(max (V x) 0) / √s2 - 1| ∂μ ≤ (∫ x, |V x - s2| ∂μ) / s2 := by
  have e : ∀ v : ℝ, √(max v 0) = √v := by
    intro v
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv]
    · rw [max_eq_right hv, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hv]
  simp only [e]
  exact (wid_width_of_L1 hV hs).2

theorem wid_width_of_L1_cv {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
    (A : CVArray Z K b) {σ : ℝ} (hσ : 0 < σ) (hs : σ ^ 2 ≤ A.s2 P) {V : (Pt K b → Z) → ℝ}
    (hV : Integrable V (sampleLaw K b P)) :
    ∫ x, |√(V x) / √(A.s2 P) - 1| ∂sampleLaw K b P ≤ (∫ x, |V x - A.s2 P| ∂sampleLaw K b P) / σ ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  refine (wid_width_of_L1 hV (hσ2.trans_le hs)).2.trans ?_
  exact div_le_div_of_nonneg_left (integral_nonneg fun x => abs_nonneg _) hσ2 hs

theorem wid_Vraw_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ,
    Integrable (fun x : I.Ω => I.cv.Dhat x + Qform (I.cv.delTable x)) I.law ∧
    ∫ x, |I.cv.Dhat x + Qform (I.cv.delTable x) - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨C₁, hC₁, h1⟩ := Dhat_L1.{u} κ hε
  obtain ⟨C₂, hC₂, h2⟩ := Qd_L1.{u} κ hε
  refine ⟨C₁ + C₂, by positivity, fun I => ?_⟩
  obtain ⟨i1, b1⟩ := h1 I
  obtain ⟨i2, b2⟩ := h2 I
  refine ⟨i1.add i2, ?_⟩
  have hs := (s2_decomp κ.two_le_K (le_trans one_le_two I.two_le_b) I.P I.cv (cond_bdd κ I)).1
  have j1 : Integrable (fun x => |I.cv.Dhat x - I.cv.Dn I.P|) I.law := (i1.sub (integrable_const _)).abs
  have j2 : Integrable (fun x => |Qform (I.cv.delTable x) - I.cv.Cn I.P|) I.law :=
    (i2.sub (integrable_const _)).abs
  have h3 : ∫ x, |I.cv.Dhat x + Qform (I.cv.delTable x) - I.cv.s2 I.P| ∂I.law
      ≤ ∫ x, (|I.cv.Dhat x - I.cv.Dn I.P| + |Qform (I.cv.delTable x) - I.cv.Cn I.P|) ∂I.law := by
    refine integral_mono ((i1.add i2).sub (integrable_const _)).abs (j1.add j2) fun x => ?_
    show |I.cv.Dhat x + Qform (I.cv.delTable x) - I.cv.s2 I.P|
      ≤ |I.cv.Dhat x - I.cv.Dn I.P| + |Qform (I.cv.delTable x) - I.cv.Cn I.P|
    have e : I.cv.Dhat x + Qform (I.cv.delTable x) - I.cv.s2 I.P
        = (I.cv.Dhat x - I.cv.Dn I.P) + (Qform (I.cv.delTable x) - I.cv.Cn I.P) := by rw [hs]; ring
    rw [e]
    exact abs_add_le _ _
  rw [integral_add j1 j2] at h3
  refine h3.trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

end CVNet
