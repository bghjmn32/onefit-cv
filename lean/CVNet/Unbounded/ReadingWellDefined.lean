import CVNet.Unbounded.WellDefined
import CVNet.Reading.HistoryGD
/-! # The reading theorem is well posed for unbounded scores -/

open MeasureTheory Finset

namespace CVNet
universe u
open ScoreAux

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K b : ℕ} {D : Ω → Pt K b → Pt K b → ℝ}
  {a : Fin K → Finset (Fin b)}

theorem am_center (hD : ∀ i j : Pt K b, i.1 ≠ j.1 → j.2 ∈ a j.1 → AM μ fun x => D x i j) {k l : Fin K} (hkl : k ≠ l) (i : Fin b) {j : Fin b}
    (hj : j ∈ a l) : AM μ fun x => center (D x) (k, i) (l, j) := by
  have e : (fun x => center (D x) (k, i) (l, j)) = fun x => D x (k, i) (l, j)
      + (-(1 / ((b : ℝ) - 1))) * ∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), D x (k, u) (l, j) := by
    funext x; unfold center; ring
  rw [e]
  exact (hD (k, i) (l, j) hkl hj).add ((AM.sum _ fun u _ => hD (k, u) (l, j) hkl hj).const_mul _)

theorem am_chatOf (h : ℕ) (hD : ∀ i j : Pt K b, i.1 ≠ j.1 → j.2 ∈ a j.1 → AM μ fun x => D x i j) : AM μ fun x => chatOf h a (D x) := by
  unfold chatOf
  refine AM.const_mul (AM.sum _ fun k _ => AM.sum _ fun l _ => ?_) _
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; exact AM.const 0
  · simp only [hkl, ite_false]
    exact AM.sum _ fun i hi => AM.sum _ fun j hj => (am_center hD hkl i hj).mul (am_center hD (Ne.symm hkl) j hi)

theorem am_chatSignOf (h : ℕ) (e : PairSigns K b) (hD : ∀ i j : Pt K b, i.1 ≠ j.1 → j.2 ∈ a j.1 → AM μ fun x => D x i j) :
    AM μ fun x => chatSignOf h a e (D x) := by
  unfold chatSignOf
  refine AM.const_mul (AM.sum _ fun k _ => AM.sum _ fun l _ => ?_) _
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; exact AM.const 0
  · simp only [hkl, ite_false]
    exact AM.sum _ fun i hi => (AM.sum _ fun j hj => (am_center hD hkl i hj).const_mul _).mul
      (AM.sum _ fun j _ => (am_center hD (Ne.symm hkl) j hi).const_mul _)

theorem am_chatOnceOf (h : ℕ) (e : PairSigns K b) (hD : ∀ i j : Pt K b, i.1 ≠ j.1 → j.2 ∈ a j.1 → AM μ fun x => D x i j) :
    AM μ fun x => chatOnceOf h a e (D x) := by
  unfold chatOnceOf
  refine AM.const_mul (AM.sum _ fun k _ => AM.sum _ fun l _ => ?_) _
  by_cases hkl : k < l
  · simp only [hkl, ite_true]
    exact (AM.sum _ fun i hi => (AM.sum _ fun j hj => (am_center hD hkl.ne i hj).const_mul _).mul
      (AM.sum _ fun j _ => (am_center hD hkl.ne' j hi).const_mul _)).const_mul _
  · simp only [hkl, ite_false]; exact AM.const 0

end

namespace MInstP
variable {κ : ConstP} (I : MInstP.{u} κ)

theorem am_dfold {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (i j : Pt κ.K I.b)
    (hij : i.1 ≠ j.1) (hj : j.2 ∈ a j.1) : AM I.law fun x => I.S.dfold κ.T x a i j := by
  refine ⟨I.measurable_dfold a i j, fun q => ?_⟩
  obtain ⟨V, dV, -, hV⟩ := tab_majorant.{u} (κ := κ.cut.multi) κ.C (2 ^ κ.T) κ.c
  obtain ⟨R, -, hR⟩ := dV.int_pow q one_pos
  exact (hR I.J1 ⟨h, a, hh, hb, ha⟩ (fun x => |I.S.dfold κ.T x a i j|) (I.measurable_dfold a i j).abs (fun x => abs_nonneg _) fun x =>
    (((I.abs_dfold_le x a hij).trans (le_abs_self _)).trans (hV I.J1 ⟨h, a, hh, hb, ha⟩ i j x hij hj)).trans (le_abs_self _)).1

theorem am_of_sq {f : I.Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ (J : ℕ) (R : ℝ) (Y : I.Ω → ℝ), Env I.cv I.P 1 J R Y →
    ∀ x, |f x| ≤ c * Y x ^ 2) : AM I.law f := by
  refine ⟨hf, fun q => ?_⟩
  obtain ⟨R, -, hE⟩ := env.{u} κ 1 (2 * q) le_rfl one_pos
  refine ((hE I).int_le (hf.abs.pow_const q) (pow_nonneg hc q) le_rfl fun x => ?_).1
  rw [abs_of_nonneg (by positivity), pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hle _ _ _ (hE I) x) q

theorem am_Dhat : AM I.law I.cv.Dhat :=
  I.am_of_sq (Env.measurable_Dhat I.cv) (by norm_num) fun _ _ _ E x => E.abs_Dhat_le κ.two_le_K I.two_le_b x

theorem am_Vhat : AM I.law I.cv.Vhat :=
  I.am_of_sq (Env.measurable_Vhat I.cv) (by positivity) fun _ _ _ E x => E.abs_Vhat_le κ.two_le_K I.two_le_b x

theorem readWell {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (e : PairSigns κ.K I.b) :
    ReadWell I.cv I.P (I.S.dfold κ.T) h a e := by
  have hD := fun i j hij hj => I.am_dfold hh hb ha i j hij hj
  have h1 := am_chatOf h hD
  have h2 := I.am_Dhat.add h1
  have h3 := I.am_Dhat.add (am_chatSignOf h e hD)
  have h4 := I.am_Dhat.add (am_chatOnceOf h e hD)
  exact ⟨h1, h2, h3, h4, fun z => ⟨measurableSet_cover I.cv I.P h2.1 z, measurableSet_cover I.cv I.P h3.1 z, measurableSet_cover I.cv I.P h4.1 z⟩⟩

end MInstP

theorem trace_reading_history_rad_unbounded_readWell {κ : ConstP} (I : LInstP.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (ξ : Pt κ.K I.b → Bool) :
    (ReadWell I.cv I.P (I.S.dfold κ.T) h a fun _ => ξ) ∧ Integrable (fun x => I.ChatRad h a ξ x) I.law := by
  have h1 := I.toMInstP.readWell hh hb ha fun _ => ξ
  rw [I.toMInstP_cv, I.toMInstP_dfold] at h1
  exact ⟨h1, (trace_reading_history_rad_unbounded_wellposed I hh hb ha ξ 0).2.1⟩

theorem trace_reading_history_rad_response_readWell {κ : ConstP} (I : LInstR.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (ξ : Pt κ.K I.b → Bool) :
    (ReadWell I.cv I.P (I.S.dfold κ.T) h a fun _ => ξ) ∧ Integrable (fun x => chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a)) I.law ∧
      Measurable I.cv.Vhat ∧ ∀ q : ℕ, Integrable (fun x => |I.cv.Vhat x| ^ q) I.law := by
  have h1 := I.toMInstP.readWell hh hb ha fun _ => ξ
  have h2 := I.toMInstP.am_Vhat
  rw [I.toMInstP_cv, I.toMInstP_dfold] at h1
  rw [I.toMInstP_cv] at h2
  exact ⟨h1, (trace_reading_history_rad_response_wellposed I hh hb ha ξ 0).2.1, h2⟩

end CVNet
