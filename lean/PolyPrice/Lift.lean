import CVNet.StatBase
/-! # Additional information in the sample that nothing uses -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet

section
variable {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z'] {K b : ℕ} (A : CVArray Z K b) (A' : CVArray Z' K b)
  {P : Measure Z} {P' : Measure Z'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {g : Z' → Z}

omit [IsProbabilityMeasure P'] in
lemma mp_lift (hg : MeasurePreserving g P' P) :
    MeasurePreserving (fun (x : Pt K b → Z') p => g (x p)) (sampleLaw K b P') (sampleLaw K b P) := by
  unfold sampleLaw
  exact measurePreserving_pi (fun _ : Pt K b => P') (fun _ : Pt K b => P) fun _ => hg

lemma mp_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {F : Y → ℝ} (hF : Measurable F) : ∫ x, F (f x) ∂μ = ∫ y, F y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable]

variable (hg : MeasurePreserving g P' P) (h : ∀ x k z, A'.φ x k ∅ z = A.φ (fun p => g (x p)) k ∅ (g z))
include h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma lift_loss (x : Pt K b → Z') (p : Pt K b) : A'.loss x p ∅ = A.loss (fun p => g (x p)) p ∅ := h x p.1 (x p)

lemma lift_Rhat (x : Pt K b → Z') : A'.Rhat x = A.Rhat fun p => g (x p) := by
  unfold CVArray.Rhat
  simp only [lift_loss A A' h]

include hg

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma lift_risk (x : Pt K b → Z') (k : Fin K) : A'.risk P' x k ∅ = A.risk P (fun p => g (x p)) k ∅ := by
  unfold CVArray.risk
  simp only [h]
  exact mp_integral hg ((A.meas k ∅).comp (measurable_const.prodMk measurable_id))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma lift_Rbar (x : Pt K b → Z') : A'.Rbar P' x = A.Rbar P fun p => g (x p) := by
  unfold CVArray.Rbar
  simp only [lift_risk A A' hg h]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma lift_condVar (x : Pt K b → Z') (k : Fin K) : A'.condVar P' x k ∅ = A.condVar P (fun p => g (x p)) k ∅ := by
  unfold CVArray.condVar
  simp only [h, lift_risk A A' hg h]
  exact mp_integral hg ((((A.meas k ∅).comp (measurable_const.prodMk measurable_id)).sub_const _).pow_const 2)

omit [IsProbabilityMeasure P'] in
theorem lift_s2 : A'.s2 P' = A.s2 P := by
  unfold CVArray.s2
  simp only [lift_Rhat A A' h, lift_Rbar A A' hg h]
  have m1 : Measurable A.Rhat := by
    unfold CVArray.Rhat
    exact (Finset.measurable_fun_sum _ fun p _ => A.measurable_loss p ∅).div_const _
  have m2 : Measurable (A.Rbar P) := by
    unfold CVArray.Rbar
    exact (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _
  congr 1
  exact mp_integral (mp_lift hg) (F := fun x => (A.Rhat x - A.Rbar P x) ^ 2) ((m1.sub m2).pow_const 2)

omit [IsProbabilityMeasure P'] in
theorem lift_Dn : A'.Dn P' = A.Dn P := by
  unfold CVArray.Dn
  simp only [lift_condVar A A' hg h]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mp_integral (mp_lift hg) (F := fun x => A.condVar P x k ∅) (A.measurable_condVar P k ∅)

end
end PolyPrice
