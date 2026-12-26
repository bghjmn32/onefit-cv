import CVNet.Reading.Main
/-! # Integrals, probabilities and averages in the main theorem are genuine -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem measurable_err (I : Inst.{u} κ) : Measurable fun x : I.Ω => √(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) := by
  have h1 : Measurable I.cv.Rhat :=
    (Finset.measurable_fun_sum _ fun p _ => I.cv.measurable_loss p ∅).div_const _
  have h2 : Measurable (I.cv.Rbar I.P) :=
    (Finset.measurable_fun_sum _ fun k _ => I.cv.measurable_risk I.P k ∅).div_const _
  exact (h1.sub h2).const_mul _

theorem measurableSet_cover (I : Inst.{u} κ) {V : I.Ω → ℝ} (hV : Measurable V) (z : ℝ) :
    MeasurableSet {x : I.Ω | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V x)} :=
  measurableSet_le (measurable_err I).abs (hV.sqrt.const_mul z)

theorem am_VtrFoldSign {I : Inst.{u} κ} (q : FIx I) (e : PairSigns κ.K I.b) : AM I.law (I.VtrFoldSign q.h q.a e) := by
  have h := (am_Dhat I).add (am_ChatFoldW q (fun k l => if k = l then 0 else 1) e)
  simp only [← GDSpec.ChatFoldSign_eq] at h
  exact h

theorem am_VtrFoldOnce {I : Inst.{u} κ} (q : FIx I) (e : PairSigns κ.K I.b) : AM I.law (I.VtrFoldOnce q.h q.a e) := by
  have h := (am_Dhat I).add (am_ChatFoldW q (fun k l => if k < l then 2 else 0) e)
  simp only [← GDSpec.ChatFoldOnce_eq] at h
  exact h

end Reading

theorem trace_reading_fold_wellposed (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (e : PairSigns κ.K I.b) :
    (Measurable (fun x : I.Ω => I.S.ChatFold κ.T h x a) ∧
      ∀ q : ℕ, Integrable (fun x => |I.S.ChatFold κ.T h x a| ^ q) I.law) ∧
    (Measurable (I.VtrFold h a) ∧ ∀ q : ℕ, Integrable (fun x => |I.VtrFold h a x| ^ q) I.law) ∧
    (Measurable (I.VtrFoldSign h a e) ∧ ∀ q : ℕ, Integrable (fun x => |I.VtrFoldSign h a e x| ^ q) I.law) ∧
    (Measurable (I.VtrFoldOnce h a e) ∧ ∀ q : ℕ, Integrable (fun x => |I.VtrFoldOnce h a e x| ^ q) I.law) ∧
    (∀ z : ℝ,
      MeasurableSet {x : I.Ω | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFold h a x)} ∧
      MeasurableSet {x : I.Ω | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldSign h a e x)} ∧
      MeasurableSet {x : I.Ω | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldOnce h a e x)}) ∧
    a ∈ srcs κ.K I.b h ∧
    srcMean h (fun _ : Fin κ.K → Finset (Fin I.b) => (1 : ℝ)) = 1 ∧
    pairSignMean (fun _ : PairSigns κ.K I.b => (1 : ℝ)) = 1 := by
  let q : Reading.FIx I := ⟨h, a, hh, hb, ha⟩
  have h1 := Reading.am_ChatFold q
  have h2 := Reading.am_VtrFold q
  have h3 := Reading.am_VtrFoldSign q e
  have h4 := Reading.am_VtrFoldOnce q e
  exact ⟨h1, h2, h3, h4, fun z => ⟨Reading.measurableSet_cover I h2.1 z, Reading.measurableSet_cover I h3.1 z,
    Reading.measurableSet_cover I h4.1 z⟩, Pooled.mem_srcs.2 ha, dsg_srcMean_const hb 1, Reading.pairSignMean_const 1⟩

end CVNet
