import PubRecord.Lin
import PubRecord.BiPair
/-! # Lower bound for two independent samples side by side -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

lemma mp_comm4 (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    MeasurePreserving (fun q : (α × β) × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have h1 := measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
  have h2 := (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm
  have h3 := (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (MeasurePreserving.id μ₄)
  have h4 := measurePreserving_prodAssoc μ₃ μ₂ μ₄
  have h5 := (measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
  exact h5.comp (((MeasurePreserving.id μ₁).prod (h4.comp (h3.comp h2))).comp h1)

lemma mp_seedA (μ₁ : Measure α) (μ₂ : Measure β) (ν : Measure γ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : (α × β) × γ => (q.1.1, (q.2, q.1.2))) ((μ₁.prod μ₂).prod ν) (μ₁.prod (ν.prod μ₂)) :=
  ((MeasurePreserving.id μ₁).prod (Measure.measurePreserving_swap (μ := μ₂) (ν := ν))).comp (measurePreserving_prodAssoc μ₁ μ₂ ν)

lemma mp_seedB (μ₁ : Measure α) (μ₂ : Measure β) (ν : Measure γ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : (α × β) × γ => (q.1.2, (q.2, q.1.1))) ((μ₁.prod μ₂).prod ν) (μ₂.prod (ν.prod μ₁)) :=
  (mp_seedA μ₂ μ₁ ν).comp ((Measure.measurePreserving_swap (μ := μ₁) (ν := μ₂)).prod (MeasurePreserving.id ν))

end

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma gauss_mix (va vb : ℝ≥0) (x w : ℝ) :
    ((gaussianReal 0 va).prod (gaussianReal 0 vb)).map (fun q => x * q.1 + w * q.2)
      = gaussianReal 0 (Real.toNNReal (x ^ 2 * va + w ^ 2 * vb)) := by
  have m1 : Measurable fun y : ℝ => x * y := by fun_prop
  have m2 : Measurable fun y : ℝ => w * y := by fun_prop
  have h1 := Measure.map_prod_map (gaussianReal 0 va) (gaussianReal 0 vb) m1 m2
  have h2 := gaussianReal_conv_gaussianReal (m₁ := x * 0) (m₂ := w * 0) (v₁ := .mk (x ^ 2) (sq_nonneg _) * va)
    (v₂ := .mk (w ^ 2) (sq_nonneg _) * vb)
  rw [← gaussianReal_map_const_mul, ← gaussianReal_map_const_mul, Measure.conv, h1,
    Measure.map_map (by fun_prop) (m1.prodMap m2)] at h2
  have e : (fun q : ℝ × ℝ => x * q.1 + w * q.2) = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (fun y => x * y) fun y => w * y := rfl
  rw [e, h2]
  congr 1
  · ring
  · ext
    rw [Real.coe_toNNReal _ (by positivity)]
    simp

lemma gaussTarget_mix (Qa : Measure X) (Qb : Measure Y) [IsProbabilityMeasure Qa] [IsProbabilityMeasure Qb] {Ga : X → ℝ} {Gb : Y → ℝ}
    (hGa : Measurable Ga) (hGb : Measurable Gb) (va vb : ℝ≥0) (x w : ℝ) :
    ((gaussTarget Qa Ga va).prod (gaussTarget Qb Gb vb)).map (fun q => ((q.1.1, q.2.1), x * q.1.2 + w * q.2.2))
      = gaussTarget (Qa.prod Qb) (fun t => x * Ga t.1 + w * Gb t.2) (Real.toNNReal (x ^ 2 * va + w ^ 2 * vb)) := by
  have ma := measurable_gaussShift hGa
  have mb := measurable_gaussShift hGb
  have mG : Measurable fun t : X × Y => x * Ga t.1 + w * Gb t.2 := by fun_prop
  have mL : Measurable fun q : (X × ℝ) × (Y × ℝ) => ((q.1.1, q.2.1), x * q.1.2 + w * q.2.2) := by fun_prop
  have mg : Measurable fun q : ℝ × ℝ => x * q.1 + w * q.2 := by fun_prop
  have h4 := mp_comm4 Qa (gaussianReal 0 va) Qb (gaussianReal 0 vb)
  unfold gaussTarget
  rw [Measure.map_prod_map _ _ ma mb, Measure.map_map mL (ma.prodMap mb), ← gauss_mix]
  have h5 := Measure.map_prod_map (Qa.prod Qb) ((gaussianReal 0 va).prod (gaussianReal 0 vb)) measurable_id mg
  rw [Measure.map_id] at h5
  rw [h5, Measure.map_map (measurable_gaussShift mG) (measurable_id.prodMap mg), ← h4.map_eq, Measure.map_map
    ((measurable_gaussShift mG).comp (measurable_id.prodMap mg)) h4.measurable]
  refine congrArg (fun g => Measure.map g _) (funext fun q => Prod.ext rfl ?_)
  show x * (Ga q.1.1 + q.1.2) + w * (Gb q.2.1 + q.2.2) = x * Ga q.1.1 + w * Gb q.2.1 + (x * q.1.2 + w * q.2.2)
  ring

end

section
variable {Ωa Ωb X Y 𝒰 : Type*} [MeasurableSpace Ωa] [MeasurableSpace Ωb] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace 𝒰]

theorem two_move {μa : Measure Ωa} {μb : Measure Ωb} [IsProbabilityMeasure μa] [IsProbabilityMeasure μb] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {ta : Ωa → X} {tb : Ωb → Y} {Ra ga : Ωa → ℝ} {Rb gb : Ωb → ℝ} (mta : Measurable ta) (mtb : Measurable tb) (mRa : Measurable Ra)
    (mga : Measurable ga) (mRb : Measurable Rb) (mgb : Measurable gb) {δa δb x w : ℝ} (hδa : 0 ≤ δa) (hδb : 0 ≤ δb)
    (ha : ∀ C : Set ((X × (𝒰 × Ωb)) × ℝ), MeasurableSet C → (μa.prod (ν.prod μb)) {q | ((ta q.1, q.2), Ra q.1) ∈ C}
      ≤ (μa.prod (ν.prod μb)) {q | ((ta q.1, q.2), ga q.1) ∈ C} + ENNReal.ofReal δa)
    (hb : ∀ C : Set ((Y × (𝒰 × Ωa)) × ℝ), MeasurableSet C → (μb.prod (ν.prod μa)) {q | ((tb q.1, q.2), Rb q.1) ∈ C}
      ≤ (μb.prod (ν.prod μa)) {q | ((tb q.1, q.2), gb q.1) ∈ C} + ENNReal.ofReal δb)
    {C : Set (((X × Y) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((μa.prod μb).prod ν) {q | (((ta q.1.1, tb q.1.2), q.2), x * Ra q.1.1 + w * Rb q.1.2) ∈ C}
      ≤ ((μa.prod μb).prod ν) {q | (((ta q.1.1, tb q.1.2), q.2), x * ga q.1.1 + w * gb q.1.2) ∈ C} + ENNReal.ofReal (δa + δb) := by
  have mA : Measurable fun q : (X × (𝒰 × Ωb)) × ℝ => (((q.1.1, tb q.1.2.2), q.1.2.1), x * q.2 + w * Rb q.1.2.2) := by fun_prop
  have mB : Measurable fun q : (Y × (𝒰 × Ωa)) × ℝ => (((ta q.1.2.2, q.1.1), q.1.2.1), x * ga q.1.2.2 + w * q.2) := by fun_prop
  have pA := mp_seedA μa μb ν
  have pB := mp_seedB μa μb ν
  have h1 := ha _ (mA hC)
  have h2 := hb _ (mB hC)
  have n1 : MeasurableSet {q : Ωa × (𝒰 × Ωb) | ((ta q.1, q.2), Ra q.1) ∈ (fun q : (X × (𝒰 × Ωb)) × ℝ =>
      (((q.1.1, tb q.1.2.2), q.1.2.1), x * q.2 + w * Rb q.1.2.2)) ⁻¹' C} :=
    (by fun_prop : Measurable fun q : Ωa × (𝒰 × Ωb) => ((ta q.1, q.2), Ra q.1)) (mA hC)
  have n2 : MeasurableSet {q : Ωa × (𝒰 × Ωb) | ((ta q.1, q.2), ga q.1) ∈ (fun q : (X × (𝒰 × Ωb)) × ℝ =>
      (((q.1.1, tb q.1.2.2), q.1.2.1), x * q.2 + w * Rb q.1.2.2)) ⁻¹' C} :=
    (by fun_prop : Measurable fun q : Ωa × (𝒰 × Ωb) => ((ta q.1, q.2), ga q.1)) (mA hC)
  have n3 : MeasurableSet {q : Ωb × (𝒰 × Ωa) | ((tb q.1, q.2), Rb q.1) ∈ (fun q : (Y × (𝒰 × Ωa)) × ℝ =>
      (((ta q.1.2.2, q.1.1), q.1.2.1), x * ga q.1.2.2 + w * q.2)) ⁻¹' C} :=
    (by fun_prop : Measurable fun q : Ωb × (𝒰 × Ωa) => ((tb q.1, q.2), Rb q.1)) (mB hC)
  have n4 : MeasurableSet {q : Ωb × (𝒰 × Ωa) | ((tb q.1, q.2), gb q.1) ∈ (fun q : (Y × (𝒰 × Ωa)) × ℝ =>
      (((ta q.1.2.2, q.1.1), q.1.2.1), x * ga q.1.2.2 + w * q.2)) ⁻¹' C} :=
    (by fun_prop : Measurable fun q : Ωb × (𝒰 × Ωa) => ((tb q.1, q.2), gb q.1)) (mB hC)
  rw [← pA.measure_preimage n1.nullMeasurableSet, ← pA.measure_preimage n2.nullMeasurableSet] at h1
  rw [← pB.measure_preimage n3.nullMeasurableSet, ← pB.measure_preimage n4.nullMeasurableSet] at h2
  have h1' : ((μa.prod μb).prod ν) {q | (((ta q.1.1, tb q.1.2), q.2), x * Ra q.1.1 + w * Rb q.1.2) ∈ C}
      ≤ ((μa.prod μb).prod ν) {q | (((ta q.1.1, tb q.1.2), q.2), x * ga q.1.1 + w * Rb q.1.2) ∈ C} + ENNReal.ofReal δa := h1
  have h2' : ((μa.prod μb).prod ν) {q | (((ta q.1.1, tb q.1.2), q.2), x * ga q.1.1 + w * Rb q.1.2) ∈ C}
      ≤ ((μa.prod μb).prod ν) {q | (((ta q.1.1, tb q.1.2), q.2), x * ga q.1.1 + w * gb q.1.2) ∈ C} + ENNReal.ofReal δb := h2
  refine h1'.trans ((add_le_add h2' le_rfl).trans (le_of_eq ?_))
  rw [add_assoc, ← ENNReal.ofReal_add hδb hδa, add_comm δb δa]

end

end PubRecord
