import BB.World
import BB.Master
/-! # From identities for the loss table to the whole observation -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BB

theorem lift_target {Γ 𝒵 𝒯₀ 𝒯 : Type*} [MeasurableSpace Γ] [MeasurableSpace 𝒵] [MeasurableSpace 𝒯₀]
    [MeasurableSpace 𝒯] (ρ : Measure Γ) [IsProbabilityMeasure ρ] (κ : Measure 𝒵)
    [IsProbabilityMeasure κ] {T : Γ → 𝒯₀} (hT : Measurable T) {R : Γ → ℝ} (hR : Measurable R)
    {f : 𝒯₀ → ℝ} (hf : Measurable f) {v : ℝ≥0}
    (h : ρ.map (fun γ => (T γ, R γ)) = gaussTarget (ρ.map T) f v)
    {Ψ : 𝒯₀ × 𝒵 → 𝒯} (hΨ : Measurable Ψ) {rd : 𝒯 → 𝒯₀} (hrd : Measurable rd)
    (hl : ∀ t z, rd (Ψ (t, z)) = t) :
    (ρ.prod κ).map (fun ω => (Ψ (T ω.1, ω.2), R ω.1))
      = gaussTarget ((ρ.prod κ).map fun ω => Ψ (T ω.1, ω.2)) (fun o => f (rd o)) v := by
  have mo : Measurable fun ω : Γ × 𝒵 => Ψ (T ω.1, ω.2) := by fun_prop
  have mg : Measurable fun o => f (rd o) := hf.comp hrd
  have : IsProbabilityMeasure (ρ.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((ρ.prod κ).map fun ω => Ψ (T ω.1, ω.2)) :=
    (Measure.isProbabilityMeasure_map_iff mo.aemeasurable).2 inferInstance
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mp : Measurable fun ω : Γ × 𝒵 => (Ψ (T ω.1, ω.2), R ω.1) :=
    mo.prodMk (hR.comp measurable_fst)
  have mL : Measurable fun ω : Γ × 𝒵 => F (Ψ (T ω.1, ω.2), R ω.1) := hF.comp mp
  rw [lintegral_map hF mp, lintegral_prod_symm' _ mL]
  have e1 : ∀ z, ∫⁻ γ, F (Ψ (T γ, z), R γ) ∂ρ
      = ∫⁻ γ, ∫⁻ w, F (Ψ (T γ, z), f (T γ) + w) ∂(gaussianReal 0 v) ∂ρ := fun z => by
    have m2 : Measurable fun p : 𝒯₀ × ℝ => F (Ψ (p.1, z), p.2) :=
      hF.comp ((hΨ.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
    have m3 : Measurable fun p : 𝒯₀ × ℝ => F (Ψ (p.1, z), f p.1 + p.2) := m2.comp (measurable_gaussShift hf)
    calc ∫⁻ γ, F (Ψ (T γ, z), R γ) ∂ρ
        = ∫⁻ p, F (Ψ (p.1, z), p.2) ∂(ρ.map fun γ => (T γ, R γ)) :=
          (lintegral_map m2 (hT.prodMk hR)).symm
      _ = ∫⁻ p : 𝒯₀ × ℝ, F (Ψ (p.1, z), f p.1 + p.2) ∂((ρ.map T).prod (gaussianReal 0 v)) := by
          rw [h, gaussTarget, lintegral_map m2 (measurable_gaussShift hf)]
      _ = ∫⁻ t, ∫⁻ w, F (Ψ (t, z), f t + w) ∂(gaussianReal 0 v) ∂(ρ.map T) :=
          lintegral_prod _ m3.aemeasurable
      _ = _ := lintegral_map m3.lintegral_prod_right' hT
  simp only [e1]
  have m4 : Measurable fun p : 𝒯 × ℝ => F (p.1, f (rd p.1) + p.2) := hF.comp (measurable_gaussShift mg)
  have m5 : Measurable fun o : 𝒯 => ∫⁻ w, F (o, f (rd o) + w) ∂(gaussianReal 0 v) :=
    m4.lintegral_prod_right'
  have e2 : ∫⁻ a, F a ∂gaussTarget ((ρ.prod κ).map fun ω => Ψ (T ω.1, ω.2)) (fun o => f (rd o)) v
      = ∫⁻ ω : Γ × 𝒵, ∫⁻ w, F (Ψ (T ω.1, ω.2), f (rd (Ψ (T ω.1, ω.2))) + w) ∂(gaussianReal 0 v)
          ∂(ρ.prod κ) := by
    rw [gaussTarget, lintegral_map hF (measurable_gaussShift mg)]
    exact (lintegral_prod _ m4.aemeasurable).trans (lintegral_map m5 mo)
  have m6 : Measurable fun ω : Γ × 𝒵 => ∫⁻ w, F (Ψ (T ω.1, ω.2), f (rd (Ψ (T ω.1, ω.2))) + w)
      ∂(gaussianReal 0 v) := m5.comp mo
  rw [e2, lintegral_prod_symm' _ m6]
  simp only [hl]

theorem solve_width {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) {α δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {cov W : ℝ≥0∞} (hcov : ENNReal.ofReal (1 - α) ≤ cov)
    (h : ∀ ℓ : ℝ, 0 ≤ ℓ → cov + gaussianPDF 0 v₀ (ℓ / 2) * ENNReal.ofReal ℓ
      ≤ ENNReal.ofReal δ + ENNReal.ofReal ε + gaussianReal 0 v₀ (Icc (-(ℓ / 2)) (ℓ / 2))
        + gaussianPDF 0 v₀ (ℓ / 2) * W) :
    ENNReal.ofReal (2 * √v₀ * zq ((α + δ + ε) / 2)) ≤ W := by
  set q := (α + δ + ε) / 2 with hq
  rcases le_or_gt (zq q) 0 with hz | hz
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)]
    exact zero_le
  obtain ⟨hq0, hq1⟩ := zq_pos_iff.1 hz
  set ℓ := 2 * √(v₀ : ℝ) * zq q with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  have h1 := h ℓ hℓ0
  have mass : gaussianReal 0 v₀ (Icc (-(ℓ / 2)) (ℓ / 2)) = ENNReal.ofReal (1 - 2 * q) := by
    rw [show ℓ / 2 = √(v₀ : ℝ) * zq q by rw [hℓ]; ring]; exact gauss_central_mass hv₀ hq0 hq1
  rw [mass, ← ENNReal.ofReal_add hδ hε, ← ENNReal.ofReal_add (by linarith) (by linarith),
    show δ + ε + (1 - 2 * q) = 1 - α by rw [hq]; ring] at h1
  have h2 : ENNReal.ofReal (1 - α) + gaussianPDF 0 v₀ (ℓ / 2) * ENNReal.ofReal ℓ
      ≤ ENNReal.ofReal (1 - α) + gaussianPDF 0 v₀ (ℓ / 2) * W := (add_le_add hcov le_rfl).trans h1
  have h3 := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h2
  exact (ENNReal.mul_le_mul_iff_right (gaussianPDF_pos 0 hv₀ _).ne' gaussianPDF_ne_top).1 h3

end PriceOfTable.BB
