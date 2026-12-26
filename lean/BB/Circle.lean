import Mathlib
/-! # Encoding real losses on the circle group -/
open MeasureTheory Set

namespace PriceOfTable.BB

/-- The encoding: the logistic function maps a real number into `(0,1)`, which is then viewed as
an element of the circle group `ℝ/ℤ`. -/
noncomputable def encC (r : ℝ) : UnitAddCircle := ((Real.sigmoid r : ℝ) : UnitAddCircle)

/-- The decoding: takes the representative `t` in `[0,1)` and then `log (t/(1-t)) = -log (1/t -
1)`. -/
noncomputable def decC (v : UnitAddCircle) : ℝ :=
  -Real.log (((AddCircle.measurableEquivIco (1 : ℝ) 0 v : Ico (0 : ℝ) (0 + 1)) : ℝ)⁻¹ - 1)

lemma measurable_encC : Measurable encC := by
  have h : Measurable Real.sigmoid := by
    unfold Real.sigmoid; fun_prop
  exact AddCircle.measurable_mk'.comp h

lemma measurable_decC : Measurable decC := by
  have h : Measurable fun v : UnitAddCircle =>
      ((AddCircle.measurableEquivIco (1 : ℝ) 0 v : Ico (0 : ℝ) (0 + 1)) : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  exact (Real.measurable_log.comp (h.inv.sub_const 1)).neg

lemma decC_encC (r : ℝ) : decC (encC r) = r := by
  have hx : Real.sigmoid r ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨(Real.sigmoid_pos r).le, by simpa using Real.sigmoid_lt_one r⟩
  have h : ((AddCircle.measurableEquivIco (1 : ℝ) 0 (encC r) : Ico (0 : ℝ) (0 + 1)) : ℝ)
      = Real.sigmoid r := congrArg Subtype.val (AddCircle.equivIco_coe_eq hx)
  unfold decC
  rw [h, Real.sigmoid_def, inv_inv, add_sub_cancel_left, Real.log_exp, neg_neg]

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

end PriceOfTable.BB
