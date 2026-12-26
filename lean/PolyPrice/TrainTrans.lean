import PolyPrice.Defs
import PriceLean.Interval
import PriceLean.Mix
/-! # Transfer of the lower bound -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable

section
variable {Ω XH XE X 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace XH] [MeasurableSpace XE] [MeasurableSpace X]
  [MeasurableSpace 𝒰]

lemma seed_lintegral {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P] {φ : Ω → X}
    (hφ : MeasurePreserving φ μ P) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {g : X × 𝒰 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g (φ q.1, q.2) ∂μ.prod ν = ∫⁻ r, g r ∂P.prod ν :=
  (hφ.prod (MeasurePreserving.id ν)).lintegral_comp hg

lemma seed_real {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P] {φ : Ω → X}
    (hφ : MeasurePreserving φ μ P) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {S : Set (X × 𝒰)} (hS : MeasurableSet S) :
    (μ.prod ν).real {q | (φ q.1, q.2) ∈ S} = (P.prod ν).real S :=
  (hφ.prod (MeasurePreserving.id ν)).measureReal_preimage hS.nullMeasurableSet

theorem lower_move {μ : Measure Ω} [IsProbabilityMeasure μ] {PH : Measure XH} [IsProbabilityMeasure PH] {PE : Measure XE}
    [IsProbabilityMeasure PE] {sH : Ω → XH} {sE : Ω → XE} (mH : MeasurePreserving sH μ PH) (mE : MeasurePreserving sE μ PE)
    {LH : XH → X} {LE : XE → X} {RH : XH → ℝ} (mLH : Measurable LH) (mLE : Measurable LE) (mRH : Measurable RH)
    {tH tE : Ω → X} {g : Ω → ℝ} (mtH : Measurable tH) (mtE : Measurable tE) (mg : Measurable g)
    {S : X → X} (mS : Measurable S) (eH : ∀ f, LH (sH f) = S (tH f)) (eE : ∀ f, LE (sE f) = S (tE f))
    {Q : Measure X} [IsProbabilityMeasure Q] {G : X → ℝ} (mG : Measurable G) {v : ℝ≥0} (hv : v ≠ 0) {ε₁ : ℝ}
    (tvE : TVLe (μ.map tE) Q ε₁) (tvH : TVLe (μ.map fun f => (tH f, g f)) (gaussTarget Q G v) ε₁)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {α δ : ℝ} (hδ : 0 ≤ δ) {C : Set ((X × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hmove : (μ.prod ν) {w | ((S (tH w.1), w.2), RH (sH w.1)) ∈ C}
      ≤ (μ.prod ν) {w | ((S (tH w.1), w.2), g w.1) ∈ C} + ENNReal.ofReal δ)
    (hcov : 1 - α ≤ (PH.prod ν).real {q | ((LH q.1, q.2), RH q.1) ∈ C}) :
    ENNReal.ofReal (2 * √v * zq ((α + δ + ε₁ + ε₁) / 2)) ≤ ∫⁻ q, volume {r : ℝ | ((LE q.1, q.2), r) ∈ C} ∂PE.prod ν := by
  have : IsProbabilityMeasure (μ.map tE) := (Measure.isProbabilityMeasure_map_iff mtE.aemeasurable).2 inferInstance
  have mφ : Measurable fun f => (tH f, g f) := mtH.prodMk mg
  have : IsProbabilityMeasure (μ.map fun f => (tH f, g f)) :=
    (Measure.isProbabilityMeasure_map_iff mφ.aemeasurable).2 inferInstance
  have mS1 : MeasurableSet {q : XH × 𝒰 | ((LH q.1, q.2), RH q.1) ∈ C} :=
    ((((mLH.comp measurable_fst).prodMk measurable_snd).prodMk (mRH.comp measurable_fst)) : Measurable _) hC
  have h1 : 1 - α ≤ (μ.prod ν).real {w | ((S (tH w.1), w.2), RH (sH w.1)) ∈ C} := by
    refine hcov.trans_eq ((seed_real mH ν mS1).symm.trans ?_)
    congr 1
    ext w
    show ((LH (sH w.1), w.2), RH (sH w.1)) ∈ C ↔ ((S (tH w.1), w.2), RH (sH w.1)) ∈ C
    rw [eH]
  have h2 : 1 - (α + δ) ≤ (μ.prod ν).real {w | ((S (tH w.1), w.2), g w.1) ∈ C} := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hmove
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at h
    have h' : (μ.prod ν).real {w | ((S (tH w.1), w.2), RH (sH w.1)) ∈ C}
        ≤ (μ.prod ν).real {w | ((S (tH w.1), w.2), g w.1) ∈ C} + δ := h
    linarith
  have mC' : MeasurableSet {w : (X × 𝒰) × ℝ | ((S w.1.1, w.1.2), w.2) ∈ C} :=
    ((((mS.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd) :
      Measurable _) hC
  have mS2 : MeasurableSet {q : (X × ℝ) × 𝒰 | ((S q.1.1, q.2), q.1.2) ∈ C} :=
    ((((mS.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)) :
      Measurable _) hC
  have h3 := h2.trans_eq (seed_real (⟨mφ, rfl⟩ : MeasurePreserving (fun f => (tH f, g f)) μ (μ.map fun f => (tH f, g f))) ν mS2)
  have h4 := width_lower_bound (μ.map tE) Q (μ.map fun f => (tH f, g f)) ν mG hv tvE.symm tvH mC' h3
  have mW : Measurable fun q : XE × 𝒰 => volume {r : ℝ | ((LE q.1, q.2), r) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp ((mLE.comp measurable_fst).prodMk measurable_snd)
  have mW' : Measurable fun p : X × 𝒰 => volume {r : ℝ | (p, r) ∈ {w : (X × 𝒰) × ℝ | ((S w.1.1, w.1.2), w.2) ∈ C}} :=
    measurable_measure_prodMk_left mC'
  have h5 := seed_lintegral mE ν mW
  have h6 := seed_lintegral (⟨mtE, rfl⟩ : MeasurePreserving tE μ (μ.map tE)) ν mW'
  rw [← h6] at h4
  rw [← h5]
  refine h4.trans (le_of_eq (lintegral_congr fun q => ?_))
  show volume {r : ℝ | ((S (tE q.1), q.2), r) ∈ C} = volume {r : ℝ | ((LE (sE q.1), q.2), r) ∈ C}
  rw [eE]

lemma gaussTarget_fst (Q : Measure X) [IsProbabilityMeasure Q] {G : X → ℝ} (mG : Measurable G) (v : ℝ≥0) :
    (gaussTarget Q G v).map Prod.fst = Q := by
  unfold gaussTarget
  rw [Measure.map_map measurable_fst (measurable_gaussShift mG)]
  exact (measurePreserving_fst (μ := Q) (ν := gaussianReal 0 v)).map_eq

theorem alike_move {μ : Measure Ω} [IsProbabilityMeasure μ] {PH : Measure XH} [IsProbabilityMeasure PH] {PE : Measure XE}
    [IsProbabilityMeasure PE] {sH : Ω → XH} {sE : Ω → XE} (mH : MeasurePreserving sH μ PH) (mE : MeasurePreserving sE μ PE)
    {LH : XH → X} {LE : XE → X} (mLH : Measurable LH) (mLE : Measurable LE)
    {tH tE : Ω → X} {g : Ω → ℝ} (mtH : Measurable tH) (mtE : Measurable tE) (mg : Measurable g)
    {S : X → X} (mS : Measurable S) (eH : ∀ f, LH (sH f) = S (tH f)) (eE : ∀ f, LE (sE f) = S (tE f))
    {Q : Measure X} [IsProbabilityMeasure Q] {G : X → ℝ} (mG : Measurable G) {v : ℝ≥0} {ε₁ : ℝ}
    (tvE : TVLe (μ.map tE) Q ε₁) (tvH : TVLe (μ.map fun f => (tH f, g f)) (gaussTarget Q G v) ε₁)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {W : Set (X × 𝒰)} (hW : MeasurableSet W) :
    |(PH.prod ν).real {q | (LH q.1, q.2) ∈ W} - (PE.prod ν).real {q | (LE q.1, q.2) ∈ W}| ≤ ε₁ + ε₁ := by
  have : IsProbabilityMeasure (μ.map tE) := (Measure.isProbabilityMeasure_map_iff mtE.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map tH) := (Measure.isProbabilityMeasure_map_iff mtH.aemeasurable).2 inferInstance
  have t1 : TVLe (μ.map tH) Q ε₁ := by
    have h := tvH.map (f := Prod.fst) measurable_fst
    rw [gaussTarget_fst Q mG v, Measure.map_map measurable_fst (mtH.prodMk mg)] at h
    exact h
  have t2 := (t1.trans tvE.symm).prod_right ν
  have mW : MeasurableSet {p : X × 𝒰 | (S p.1, p.2) ∈ W} :=
    ((mS.comp measurable_fst).prodMk measurable_snd : Measurable fun p : X × 𝒰 => (S p.1, p.2)) hW
  have mWH : MeasurableSet {q : XH × 𝒰 | (LH q.1, q.2) ∈ W} :=
    ((mLH.comp measurable_fst).prodMk measurable_snd : Measurable fun q : XH × 𝒰 => (LH q.1, q.2)) hW
  have mWE : MeasurableSet {q : XE × 𝒰 | (LE q.1, q.2) ∈ W} :=
    ((mLE.comp measurable_fst).prodMk measurable_snd : Measurable fun q : XE × 𝒰 => (LE q.1, q.2)) hW
  have h1 : (PH.prod ν).real {q | (LH q.1, q.2) ∈ W} = ((μ.map tH).prod ν).real {p | (S p.1, p.2) ∈ W} := by
    rw [← seed_real mH ν mWH, ← seed_real (⟨mtH, rfl⟩ : MeasurePreserving tH μ (μ.map tH)) ν mW]
    congr 1; ext w
    show (LH (sH w.1), w.2) ∈ W ↔ (S (tH w.1), w.2) ∈ W
    rw [eH]
  have h2 : (PE.prod ν).real {q | (LE q.1, q.2) ∈ W} = ((μ.map tE).prod ν).real {p | (S p.1, p.2) ∈ W} := by
    rw [← seed_real mE ν mWE, ← seed_real (⟨mtE, rfl⟩ : MeasurePreserving tE μ (μ.map tE)) ν mW]
    congr 1; ext w
    show (LE (sE w.1), w.2) ∈ W ↔ (S (tE w.1), w.2) ∈ W
    rw [eE]
  rw [h1, h2]
  exact t2 _ mW

end
end PolyPrice.Train
