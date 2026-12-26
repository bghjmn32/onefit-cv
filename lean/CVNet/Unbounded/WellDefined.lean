import CVNet.Unbounded.Response
/-! # Readings and coverage events are measurable and integrable -/

open MeasureTheory Finset

namespace CVNet
universe u

theorem trace_reading_history_rad_response_wellposed {κ : ConstP} (I : LInstR.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (ξ : Pt κ.K I.b → Bool) (z : ℝ) :
    Integrable (fun x => chatOf h a (I.S.dfold κ.T x a)) I.law ∧
    Integrable (fun x => chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a)) I.law ∧
    Integrable (fun x => I.cv.Dhat x + chatOf h a (I.S.dfold κ.T x a)) I.law ∧
    Integrable (fun x => I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a)) I.law ∧
    Integrable (fun x => I.cv.Vhat x) I.law ∧
    MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + chatOf h a (I.S.dfold κ.T x a))} ∧
    MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a))} ∧
    MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Vhat x)} := by
  obtain ⟨C, -, hC⟩ := (trace_reading_history_rad_response.{u} κ).1 1 one_pos
  have c := (hC I).2 h hh hb
  have ha' := dsg_mem_srcs.2 ha
  have m1 := I.toMInstP.measurable_Vtr h a
  have m2 := I.toMInstP.measurable_VtrSign h a ξ
  rw [I.toMInstP_cv, I.toMInstP_dfold] at m1 m2
  exact ⟨c.intChat a ha', c.intChatSign a ha' ξ, c.int a ha', c.intSign a ha' ξ, (hC I).1.1, measurableSet_cover I.cv I.P m1 z,
    measurableSet_cover I.cv I.P m2 z, measurableSet_cover I.cv I.P (Env.measurable_Vhat I.cv) z⟩

end CVNet
