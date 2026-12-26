import PriceLean.TV
import PriceLean.Normal
/-! # The abstract lower bound for widths -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

variable {𝒯 𝒰 : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒰]

/-- Reference experiment: table `t ~ Q`, target `g t` plus `N(0,v)` noise independent of the
table; this is the joint law of (table, target). -/
noncomputable def gaussTarget (Q : Measure 𝒯) (g : 𝒯 → ℝ) (v : ℝ≥0) : Measure (𝒯 × ℝ) :=
  (Q.prod (gaussianReal 0 v)).map (fun p => (p.1, g p.1 + p.2))

lemma measurable_gaussShift {g : 𝒯 → ℝ} (hg : Measurable g) :
    Measurable (fun p : 𝒯 × ℝ => (p.1, g p.1 + p.2)) :=
  measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)

lemma isProbabilityMeasure_gaussTarget (Q : Measure 𝒯) [IsProbabilityMeasure Q] {g : 𝒯 → ℝ}
    (hg : Measurable g) (v : ℝ≥0) : IsProbabilityMeasure (gaussTarget Q g v) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_gaussShift hg).aemeasurable).2 inferInstance

/-- Abstract lower bound for the width of an arbitrary measurable confidence set, with
randomisation allowed. -/
theorem width_lower_bound
    (P₀ Q : Measure 𝒯) (J : Measure (𝒯 × ℝ)) (ν : Measure 𝒰)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q] [IsProbabilityMeasure J]
    [IsProbabilityMeasure ν]
    {g : 𝒯 → ℝ} (hg : Measurable g) {v : ℝ≥0} (hv : v ≠ 0) {α ε₁ ε₂ : ℝ}
    (hT : TVLe Q P₀ ε₁) (hJ : TVLe J (gaussTarget Q g v) ε₂)
    {C : Set ((𝒯 × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ (J.prod ν).real {q | ((q.1.1, q.2), q.1.2) ∈ C}) :
    ENNReal.ofReal (2 * √v * zq ((α + ε₁ + ε₂) / 2))
      ≤ ∫⁻ p, volume {r : ℝ | (p, r) ∈ C} ∂(P₀.prod ν) := by
  set q := (α + ε₁ + ε₂) / 2 with hq
  rcases le_or_gt (zq q) 0 with hz | hz
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)]
    exact zero_le
  obtain ⟨hq0, hq1⟩ := zq_pos_iff.1 hz
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  set ℓ := 2 * √(v : ℝ) * zq q with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  set γ := gaussianReal 0 v with hγ
  have hpt := isProbabilityMeasure_gaussTarget Q hg v
  set S : Set ((𝒯 × ℝ) × 𝒰) := {q | ((q.1.1, q.2), q.1.2) ∈ C} with hS
  have mS : MeasurableSet S := by
    have : Measurable (fun q : (𝒯 × ℝ) × 𝒰 => ((q.1.1, q.2), q.1.2)) := by fun_prop
    exact this hC
  have m1 : Measurable (fun p : 𝒯 × ℝ => ν (Prod.mk p ⁻¹' S)) := measurable_measure_prodMk_left mS
  have s1 : (J.prod ν) S ≤ ∫⁻ p, ν (Prod.mk p ⁻¹' S) ∂(gaussTarget Q g v) + ENNReal.ofReal ε₂ := by
    rw [Measure.prod_apply mS]
    exact hJ.lintegral_le m1 fun _ => prob_le_one
  set H : 𝒯 × 𝒰 → ℝ≥0∞ := fun p => γ {w : ℝ | (p, g p.1 + w) ∈ C} with hH
  have mshift : Measurable (fun p : (𝒯 × 𝒰) × ℝ => (p.1, g p.1.1 + p.2)) := by fun_prop
  have mH : Measurable H := measurable_measure_prodMk_left (mshift hC)
  have s2 : ∫⁻ p, ν (Prod.mk p ⁻¹' S) ∂(gaussTarget Q g v) = ∫⁻ t, ∫⁻ u, H (t, u) ∂ν ∂Q := by
    have e0 := lintegral_prod (μ := Q) (ν := γ)
      (fun p : 𝒯 × ℝ => ν (Prod.mk (p.1, g p.1 + p.2) ⁻¹' S))
      (m1.comp (measurable_gaussShift hg)).aemeasurable
    rw [gaussTarget, lintegral_map m1 (measurable_gaussShift hg), e0]
    refine lintegral_congr fun t => ?_
    have mt : MeasurableSet {x : ℝ × 𝒰 | ((t, x.2), g t + x.1) ∈ C} := by
      have : Measurable (fun x : ℝ × 𝒰 => ((t, x.2), g t + x.1)) := by fun_prop
      exact this hC
    have e1 := Measure.prod_apply (μ := γ) (ν := ν) mt
    have e2 := Measure.prod_apply_symm (μ := γ) (ν := ν) mt
    exact e1.symm.trans e2
  have s3 : ∫⁻ t, ∫⁻ u, H (t, u) ∂ν ∂Q ≤ ∫⁻ p, H p ∂(P₀.prod ν) + ENNReal.ofReal ε₁ := by
    rw [lintegral_prod _ mH.aemeasurable]
    refine hT.lintegral_le mH.lintegral_prod_right' fun t => ?_
    calc ∫⁻ u, H (t, u) ∂ν ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun _ => prob_le_one
      _ = 1 := by simp
  set m := gaussianPDF 0 v (ℓ / 2) with hm
  have mV : Measurable (fun p : 𝒯 × 𝒰 => volume {r : ℝ | (p, r) ∈ C}) :=
    measurable_measure_prodMk_left hC
  have s4 : ∫⁻ p, H p ∂(P₀.prod ν) + m * ENNReal.ofReal ℓ
      ≤ γ (Icc (-(ℓ / 2)) (ℓ / 2)) + m * ∫⁻ p, volume {r : ℝ | (p, r) ∈ C} ∂(P₀.prod ν) := by
    have pt : ∀ p : 𝒯 × 𝒰, H p + m * ENNReal.ofReal ℓ
        ≤ γ (Icc (-(ℓ / 2)) (ℓ / 2)) + m * volume {r : ℝ | (p, r) ∈ C} := fun p => by
      have mw : MeasurableSet {w : ℝ | (p, g p.1 + w) ∈ C} := by
        have : Measurable (fun w : ℝ => (p, g p.1 + w)) := by fun_prop
        exact this hC
      have hvol : volume {w : ℝ | (p, g p.1 + w) ∈ C} = volume {r : ℝ | (p, r) ∈ C} :=
        measure_preimage_add volume (g p.1) {r : ℝ | (p, r) ∈ C}
      rw [← hvol]
      exact bathtub hv hℓ0 mw
    calc ∫⁻ p, H p ∂(P₀.prod ν) + m * ENNReal.ofReal ℓ
        = ∫⁻ p, (H p + m * ENNReal.ofReal ℓ) ∂(P₀.prod ν) := by
          rw [lintegral_add_left mH]; simp
      _ ≤ ∫⁻ p, (γ (Icc (-(ℓ / 2)) (ℓ / 2)) + m * volume {r : ℝ | (p, r) ∈ C}) ∂(P₀.prod ν) :=
          lintegral_mono pt
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ mV]; simp
  have mass : γ (Icc (-(ℓ / 2)) (ℓ / 2)) = ENNReal.ofReal (1 - 2 * q) := by
    rw [show ℓ / 2 = √(v : ℝ) * zq q by rw [hℓ]; ring]; exact gauss_central_mass hv hq0 hq1
  have hε₁ := hT.nonneg
  have hε₂ := hJ.nonneg
  have cov : ENNReal.ofReal (1 - 2 * q) + ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂
      ≤ (J.prod ν) S := by
    rw [← ENNReal.ofReal_add (by linarith) hε₁, ← ENNReal.ofReal_add (by linarith) hε₂,
      ← ofReal_measureReal (μ := J.prod ν)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have cov' : ENNReal.ofReal (1 - 2 * q) + ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂
      ≤ ∫⁻ p, H p ∂(P₀.prod ν) + ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂ :=
    cov.trans (s1.trans (by rw [s2]; exact add_le_add s3 le_rfl))
  have tot : (ENNReal.ofReal (1 - 2 * q) + ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂)
        + m * ENNReal.ofReal ℓ
      ≤ (ENNReal.ofReal (1 - 2 * q) + ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂)
        + m * ∫⁻ p, volume {r : ℝ | (p, r) ∈ C} ∂(P₀.prod ν) := by
    calc _ ≤ (∫⁻ p, H p ∂(P₀.prod ν) + ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂)
          + m * ENNReal.ofReal ℓ := add_le_add cov' le_rfl
      _ = (∫⁻ p, H p ∂(P₀.prod ν) + m * ENNReal.ofReal ℓ)
          + (ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂) := by ring
      _ ≤ (γ (Icc (-(ℓ / 2)) (ℓ / 2)) + m * ∫⁻ p, volume {r : ℝ | (p, r) ∈ C} ∂(P₀.prod ν))
          + (ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂) := by gcongr
      _ = _ := by rw [mass]; ring
  have fin : ENNReal.ofReal (1 - 2 * q) + ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂ ≠ ∞ := by simp
  have key := (ENNReal.add_le_add_iff_left fin).1 tot
  exact (ENNReal.mul_le_mul_iff_right (gaussianPDF_pos 0 hv _).ne' gaussianPDF_ne_top).1 key

theorem width_lower_bound_eps
    (P₀ : Measure 𝒯) (J : Measure (𝒯 × ℝ)) (ν : Measure 𝒰)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure J] [IsProbabilityMeasure ν]
    {g : 𝒯 → ℝ} (hg : Measurable g) {v : ℝ≥0} (hv : v ≠ 0) {α ε : ℝ}
    (hT : TVLe J.fst P₀ ε) (hJ : TVLe J (gaussTarget J.fst g v) ε)
    {C : Set ((𝒯 × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ (J.prod ν).real {q | ((q.1.1, q.2), q.1.2) ∈ C}) :
    ENNReal.ofReal (2 * √v * zq (α / 2 + ε))
      ≤ ∫⁻ p, volume {r : ℝ | (p, r) ∈ C} ∂(P₀.prod ν) := by
  have h := width_lower_bound P₀ J.fst J ν hg hv hT hJ hC hcov
  rwa [show (α + ε + ε) / 2 = α / 2 + ε by ring] at h

end PriceOfTable
