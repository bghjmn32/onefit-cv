import CVNet.NetData
import CVNet.Nondeg.Adjoint
/-! # Mean of the normalised operator norm of the data -/

open MeasureTheory Finset

namespace CVNet

theorem nd_avg_dev_le {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure Z) [IsProbabilityMeasure P] {F : Ω × Z → ℝ} (hF : BM F) {g : Z → ℝ} (hg : BM g) {β : Ω → ℝ}
    (hβ : Integrable β μ) (h : ∀ x, ∫ z, |F (x, z) - g z| ∂P ≤ β x) :
    ∫ z, |(∫ x, F (x, z) ∂μ) - g z| ∂P ≤ ∫ x, β x ∂μ := by
  have hJ : BM fun p : Z × Ω => |F (p.2, p.1) - g p.1| :=
    ((hF.comp measurable_swap).sub (hg.comp measurable_fst)).abs
  have hJ' : BM fun p : Ω × Z => |F p - g p.2| := (hF.sub (hg.comp measurable_snd)).abs
  have hFz : ∀ z, BM fun x => F (x, z) := fun z => hF.comp (measurable_id.prodMk measurable_const)
  have hm : BM fun z => ∫ x, F (x, z) ∂μ :=
    BM.integral_right (F := fun p : Z × Ω => F (p.2, p.1)) (hF.comp measurable_swap) μ
  have h1 : ∀ z, |(∫ x, F (x, z) ∂μ) - g z| ≤ ∫ x, |F (x, z) - g z| ∂μ := by
    intro z
    have h2 : (∫ x, F (x, z) ∂μ) - g z = ∫ x, (F (x, z) - g z) ∂μ := by
      rw [integral_sub (hFz z).integrable (BM.const _).integrable]; simp
    rw [h2]
    exact abs_integral_le_integral_abs
  calc ∫ z, |(∫ x, F (x, z) ∂μ) - g z| ∂P ≤ ∫ z, ∫ x, |F (x, z) - g z| ∂μ ∂P :=
        integral_mono (hm.sub hg).abs.integrable (BM.integral_right hJ μ).integrable h1
    _ = ∫ x, ∫ z, |F (x, z) - g z| ∂P ∂μ :=
        integral_integral_swap (f := fun z x => |F (x, z) - g z|) hJ.integrable
    _ ≤ ∫ x, β x ∂μ := integral_mono (BM.integral_right hJ' P).integrable hβ h

theorem nd_Xt_mean (m H : ℕ) (C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P],
      SubG C₁ P → Integrable (fun x : Pt K b → Smp d => nd_Xt d m H x) (sampleLaw K b P) ∧
        ∫ x : Pt K b → Smp d, nd_Xt d m H x ∂sampleLaw K b P ≤ C := by
  obtain ⟨Co, hCo1, hCo⟩ := subG_op m H C₀ C₁ hC₀ hC₁ 1
  have hCo0 : 0 ≤ Co := zero_le_one.trans hCo1
  refine ⟨2 * Co, by positivity, fun K b d hK hb hd P _ hP => ?_⟩
  obtain ⟨hoi, hom⟩ := hCo K b d P (by omega) hb hd hP
  simp only [pow_one] at hoi hom
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL0 : 0 < ((K : ℝ) - 1) * b := by nlinarith
  refine ⟨hoi.div_const _, ?_⟩
  unfold nd_Xt
  rw [integral_div, div_le_iff₀ (Real.sqrt_pos.mpr hL0)]
  refine hom.trans ?_
  have h1 : √((K : ℝ) * b) ≤ 2 * √(((K : ℝ) - 1) * b) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hL0.le]
    nlinarith
  calc Co * √((K : ℝ) * b) ≤ Co * (2 * √(((K : ℝ) - 1) * b)) := mul_le_mul_of_nonneg_left h1 hCo0
    _ = 2 * Co * √(((K : ℝ) - 1) * b) := by ring

end CVNet
