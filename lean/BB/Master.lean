import PriceLean.Width
/-! # The main inequality for given identifiers -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BB

theorem bathtub_ge {v₀ v : ℝ≥0} (hv₀ : v₀ ≠ 0) (h : v₀ ≤ v) {ℓ : ℝ} (h0 : 0 ≤ ℓ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    gaussianReal 0 v S + gaussianPDF 0 v₀ (ℓ / 2) * ENNReal.ofReal ℓ
      ≤ gaussianReal 0 v₀ (Icc (-(ℓ / 2)) (ℓ / 2)) + gaussianPDF 0 v₀ (ℓ / 2) * volume S := by
  have e : gaussianReal 0 v = (gaussianReal 0 (v - v₀)).conv (gaussianReal 0 v₀) := by
    rw [gaussianReal_conv_gaussianReal, add_zero, tsub_add_cancel_of_le h]
  have mS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ S} := by
    have : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    exact this hS
  have e2 : gaussianReal 0 v S
      = ∫⁻ x, gaussianReal 0 v₀ {y | x + y ∈ S} ∂(gaussianReal 0 (v - v₀)) := by
    rw [e, Measure.conv, Measure.map_apply (by fun_prop) hS]
    exact Measure.prod_apply mS
  have mf : Measurable fun x => gaussianReal 0 v₀ {y | x + y ∈ S} :=
    measurable_measure_prodMk_left mS
  calc gaussianReal 0 v S + gaussianPDF 0 v₀ (ℓ / 2) * ENNReal.ofReal ℓ
      = ∫⁻ x, (gaussianReal 0 v₀ {y | x + y ∈ S} + gaussianPDF 0 v₀ (ℓ / 2) * ENNReal.ofReal ℓ)
          ∂(gaussianReal 0 (v - v₀)) := by
        rw [lintegral_add_left mf, e2]; simp
    _ ≤ ∫⁻ _, (gaussianReal 0 v₀ (Icc (-(ℓ / 2)) (ℓ / 2)) + gaussianPDF 0 v₀ (ℓ / 2) * volume S)
          ∂(gaussianReal 0 (v - v₀)) := by
        refine lintegral_mono fun x => ?_
        have mx : MeasurableSet {y | x + y ∈ S} := by
          have : Measurable fun y : ℝ => x + y := by fun_prop
          exact this hS
        have hv : volume {y : ℝ | x + y ∈ S} = volume S := measure_preimage_add volume x S
        rw [← hv]
        exact bathtub hv₀ h0 mx
    _ = _ := by simp

variable {𝒯 𝒰 Ω₀ Ω₁ : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒰] [MeasurableSpace Ω₀]
  [MeasurableSpace Ω₁]

theorem per_index (π₀ : Measure Ω₀) (π₁ : Measure Ω₁) (ν : Measure 𝒰)
    [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁] [IsProbabilityMeasure ν]
    {o₀ : Ω₀ → 𝒯} {o₁ : Ω₁ → 𝒯} {r₁ : Ω₁ → ℝ} (h₀ : Measurable o₀) (h₁ : Measurable o₁)
    (hr : Measurable r₁) (hO : π₀.map o₀ = π₁.map o₁) {g : 𝒯 → ℝ} (hg : Measurable g) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v₀ ≤ v)
    (hJ : π₁.map (fun ω => (o₁ ω, r₁ ω)) = gaussTarget (π₁.map o₁) g v)
    {C : Set ((𝒯 × 𝒰) × ℝ)} (hC : MeasurableSet C) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {E : Set Ω₀} (hE : MeasurableSet E) :
    ∫⁻ ω, ν {u | ((o₁ ω, u), r₁ ω) ∈ C} ∂π₁ + gaussianPDF 0 v₀ (ℓ / 2) * ENNReal.ofReal ℓ
      ≤ π₀ Eᶜ + gaussianReal 0 v₀ (Icc (-(ℓ / 2)) (ℓ / 2))
        + gaussianPDF 0 v₀ (ℓ / 2) * ∫⁻ ω in E, ∫⁻ u, volume {r : ℝ | ((o₀ ω, u), r) ∈ C} ∂ν ∂π₀ := by
  set m := gaussianPDF 0 v₀ (ℓ / 2) with hm
  set I : Set ℝ := Icc (-(ℓ / 2)) (ℓ / 2) with hI
  set H : 𝒯 × 𝒰 → ℝ≥0∞ := fun p => gaussianReal 0 v {w : ℝ | (p, g p.1 + w) ∈ C} with hH
  have mshift : Measurable (fun p : (𝒯 × 𝒰) × ℝ => (p.1, g p.1.1 + p.2)) := by fun_prop
  have mH : Measurable H := measurable_measure_prodMk_left (mshift hC)
  have mV : Measurable fun p : 𝒯 × 𝒰 => volume {r : ℝ | (p, r) ∈ C} := measurable_measure_prodMk_left hC
  have mS : MeasurableSet {q : (𝒯 × ℝ) × 𝒰 | ((q.1.1, q.2), q.1.2) ∈ C} := by
    have : Measurable (fun q : (𝒯 × ℝ) × 𝒰 => ((q.1.1, q.2), q.1.2)) := by fun_prop
    exact this hC
  have m1 : Measurable fun p : 𝒯 × ℝ => ν {u | ((p.1, u), p.2) ∈ C} := measurable_measure_prodMk_left mS
  have s1 : ∫⁻ ω, ν {u | ((o₁ ω, u), r₁ ω) ∈ C} ∂π₁ = ∫⁻ ω, ∫⁻ u, H (o₀ ω, u) ∂ν ∂π₀ := by
    have a1 : ∫⁻ ω, ν {u | ((o₁ ω, u), r₁ ω) ∈ C} ∂π₁
        = ∫⁻ p, ν {u | ((p.1, u), p.2) ∈ C} ∂(gaussTarget (π₁.map o₁) g v) := by
      rw [← hJ, lintegral_map m1 (h₁.prodMk hr)]
    have : IsProbabilityMeasure (π₁.map o₁) :=
      (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).2 inferInstance
    have a2 : ∫⁻ p, ν {u | ((p.1, u), p.2) ∈ C} ∂(gaussTarget (π₁.map o₁) g v)
        = ∫⁻ t, ∫⁻ u, H (t, u) ∂ν ∂(π₁.map o₁) := by
      rw [gaussTarget, lintegral_map m1 (measurable_gaussShift hg)]
      have e0 := lintegral_prod (μ := π₁.map o₁) (ν := gaussianReal 0 v)
        (fun p : 𝒯 × ℝ => ν {u | ((p.1, u), g p.1 + p.2) ∈ C})
        (m1.comp (measurable_gaussShift hg)).aemeasurable
      refine e0.trans (lintegral_congr fun t => ?_)
      have mt : MeasurableSet {x : ℝ × 𝒰 | ((t, x.2), g t + x.1) ∈ C} := by
        have : Measurable (fun x : ℝ × 𝒰 => ((t, x.2), g t + x.1)) := by fun_prop
        exact this hC
      have e1 := Measure.prod_apply (μ := gaussianReal 0 v) (ν := ν) mt
      have e2 := Measure.prod_apply_symm (μ := gaussianReal 0 v) (ν := ν) mt
      exact e1.symm.trans e2
    rw [a1, a2, ← hO, lintegral_map mH.lintegral_prod_right' h₀]
  have pt : ∀ p : 𝒯 × 𝒰, H p + m * ENNReal.ofReal ℓ
      ≤ gaussianReal 0 v₀ I + m * volume {r : ℝ | (p, r) ∈ C} := fun p => by
    have mw : MeasurableSet {w : ℝ | (p, g p.1 + w) ∈ C} := by
      have : Measurable (fun w : ℝ => (p, g p.1 + w)) := by fun_prop
      exact this hC
    have hvol : volume {w : ℝ | (p, g p.1 + w) ∈ C} = volume {r : ℝ | (p, r) ∈ C} :=
      measure_preimage_add volume (g p.1) {r : ℝ | (p, r) ∈ C}
    rw [← hvol]
    exact bathtub_ge hv₀ hv hℓ mw
  have base : m * ENNReal.ofReal ℓ ≤ gaussianReal 0 v₀ I := by
    have := bathtub_ge hv₀ (le_refl v₀) hℓ (MeasurableSet.empty)
    simpa using this
  have mHu : Measurable fun ω => ∫⁻ u, H (o₀ ω, u) ∂ν := mH.lintegral_prod_right'.comp h₀
  have mVu : Measurable fun ω => ∫⁻ u, volume {r : ℝ | ((o₀ ω, u), r) ∈ C} ∂ν :=
    mV.lintegral_prod_right'.comp h₀
  have onE : ∀ ω, ∫⁻ u, H (o₀ ω, u) ∂ν + m * ENNReal.ofReal ℓ
      ≤ gaussianReal 0 v₀ I + m * ∫⁻ u, volume {r : ℝ | ((o₀ ω, u), r) ∈ C} ∂ν := fun ω => by
    have mH' : Measurable fun u => H (o₀ ω, u) := mH.comp measurable_prodMk_left
    have mV' : Measurable fun u => volume {r : ℝ | ((o₀ ω, u), r) ∈ C} := mV.comp measurable_prodMk_left
    calc ∫⁻ u, H (o₀ ω, u) ∂ν + m * ENNReal.ofReal ℓ
        = ∫⁻ u, (H (o₀ ω, u) + m * ENNReal.ofReal ℓ) ∂ν := by
          rw [lintegral_add_left mH']; simp
      _ ≤ ∫⁻ u, (gaussianReal 0 v₀ I + m * volume {r : ℝ | ((o₀ ω, u), r) ∈ C}) ∂ν :=
          lintegral_mono fun u => pt (o₀ ω, u)
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ mV']; simp
  have offE : ∫⁻ ω in Eᶜ, ∫⁻ u, H (o₀ ω, u) ∂ν ∂π₀ ≤ π₀ Eᶜ := by
    calc ∫⁻ ω in Eᶜ, ∫⁻ u, H (o₀ ω, u) ∂ν ∂π₀ ≤ ∫⁻ _ in Eᶜ, 1 ∂π₀ := by
          refine lintegral_mono fun ω => ?_
          calc ∫⁻ u, H (o₀ ω, u) ∂ν ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun _ => prob_le_one
            _ = 1 := by simp
      _ = π₀ Eᶜ := by simp
  have split1 : m * ENNReal.ofReal ℓ = m * ENNReal.ofReal ℓ * π₀ E + m * ENNReal.ofReal ℓ * π₀ Eᶜ := by
    rw [← mul_add, measure_add_measure_compl hE, measure_univ, mul_one]
  have split2 : gaussianReal 0 v₀ I = gaussianReal 0 v₀ I * π₀ E + gaussianReal 0 v₀ I * π₀ Eᶜ := by
    rw [← mul_add, measure_add_measure_compl hE, measure_univ, mul_one]
  have inE : ∫⁻ ω in E, ∫⁻ u, H (o₀ ω, u) ∂ν ∂π₀ + m * ENNReal.ofReal ℓ * π₀ E
      ≤ gaussianReal 0 v₀ I * π₀ E
        + m * ∫⁻ ω in E, ∫⁻ u, volume {r : ℝ | ((o₀ ω, u), r) ∈ C} ∂ν ∂π₀ := by
    calc _ = ∫⁻ ω in E, (∫⁻ u, H (o₀ ω, u) ∂ν + m * ENNReal.ofReal ℓ) ∂π₀ := by
          rw [lintegral_add_left mHu, setLIntegral_const]
      _ ≤ ∫⁻ ω in E, (gaussianReal 0 v₀ I
            + m * ∫⁻ u, volume {r : ℝ | ((o₀ ω, u), r) ∈ C} ∂ν) ∂π₀ := lintegral_mono fun ω => onE ω
      _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ mVu]
  rw [s1, ← lintegral_add_compl _ hE]
  calc _ = ∫⁻ ω in Eᶜ, ∫⁻ u, H (o₀ ω, u) ∂ν ∂π₀
        + (∫⁻ ω in E, ∫⁻ u, H (o₀ ω, u) ∂ν ∂π₀ + m * ENNReal.ofReal ℓ * π₀ E)
        + m * ENNReal.ofReal ℓ * π₀ Eᶜ := by
          nth_rewrite 1 [split1]; ring
    _ ≤ π₀ Eᶜ + (gaussianReal 0 v₀ I * π₀ E
        + m * ∫⁻ ω in E, ∫⁻ u, volume {r : ℝ | ((o₀ ω, u), r) ∈ C} ∂ν ∂π₀)
        + gaussianReal 0 v₀ I * π₀ Eᶜ := by gcongr
    _ = _ := by nth_rewrite 3 [split2]; ring

end PriceOfTable.BB
