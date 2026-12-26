import CVNet.TanDom
/-! # The difference table is measurable -/

open MeasureTheory Finset Filter Topology

namespace CVNet
universe u

section Fderiv
variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem tbl_measurable_fderiv {f : Z → E → ℝ} (hf : Measurable (Function.uncurry f))
    (hd : ∀ z, Differentiable ℝ (f z)) :
    Measurable fun q : Z × E × E => fderiv ℝ (f q.1) q.2.1 q.2.2 := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (q : Z × E × E) =>
      (n : ℝ) • (f q.1 (q.2.1 + (n : ℝ)⁻¹ • q.2.2) - f q.1 q.2.1)) (fun n => ?_) ?_
  · have a1 : Measurable fun q : Z × E × E => q.1 := measurable_fst
    have a2 : Measurable fun q : Z × E × E => q.2.1 := measurable_snd.fst
    have a3 : Measurable fun q : Z × E × E => q.2.2 := measurable_snd.snd
    have a4 : Measurable fun q : Z × E × E => (n : ℝ)⁻¹ • q.2.2 := a3.const_smul ((n : ℝ)⁻¹)
    have a5 : Measurable fun q : Z × E × E => q.2.1 + (n : ℝ)⁻¹ • q.2.2 := a2.add a4
    have h1 : Measurable fun q : Z × E × E => f q.1 (q.2.1 + (n : ℝ)⁻¹ • q.2.2) := by
      have h := hf.comp (a1.prodMk a5)
      exact h
    have h2 : Measurable fun q : Z × E × E => f q.1 q.2.1 := by
      have h := hf.comp (a1.prodMk a2)
      exact h
    have h3 : Measurable fun q : Z × E × E =>
        f q.1 (q.2.1 + (n : ℝ)⁻¹ • q.2.2) - f q.1 q.2.1 := h1.sub h2
    have h4 := h3.const_smul (n : ℝ)
    exact h4
  · rw [tendsto_pi_nhds]
    intro q
    refine ((hd q.1 q.2.1).hasFDerivAt).lim q.2.2 ?_
    have h : Tendsto (fun n : ℕ => ((n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa using h

end Fderiv

variable {κ : Const}

theorem tbl_measurable_dtil (I : Inst.{u} κ) (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin I.b))
    (i j : Pt κ.K I.b) : Measurable fun x : I.Ω => I.S.dtil κ.T w all x a i j := by
  unfold GDSpec.dtil
  by_cases h : i.1 = j.1
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]
    have hd : ∀ z, Differentiable ℝ (I.S.score z) := fun z =>
      (I.hyp.score_smooth z).differentiable (by norm_num)
    have hF := tbl_measurable_fderiv I.S.meas_score hd
    have hi : Measurable fun x : I.Ω => x i := measurable_pi_apply i
    have hp : Measurable fun x : I.Ω => I.S.read (x i) (I.S.par x i.1 ∅ κ.T) := by
      have h1 := I.measurable_read.comp (hi.prodMk (I.measurable_run i.1 κ.T ∅).fst)
      exact h1
    have ht : Measurable fun x : I.Ω =>
        I.S.read (x i) (I.S.tan w x i.1 (remSet all a j.1) j κ.T).1 := by
      have h1 := I.measurable_read.comp
        (hi.prodMk (measurable_tan I w i.1 (remSet all a j.1) j κ.T).fst)
      exact h1
    have h2 := hF.comp (hi.prodMk (hp.prodMk ht))
    exact h2

theorem tbl_dtil_update (I : Inst.{u} κ) (w : ℝ) (all : Bool) (x : I.Ω) (a : Fin κ.K → Finset (Fin I.b))
    (i j s : Pt κ.K I.b) (hs : s.1 = i.1) (hsi : s ≠ i) (z : I.Z) :
    I.S.dtil κ.T w all (Function.update x s z) a i j = I.S.dtil κ.T w all x a i j := by
  unfold GDSpec.dtil
  by_cases h : i.1 = j.1
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    have e1 : (Function.update x s z) i = x i := Function.update_of_ne hsi.symm _ _
    have e2 : I.S.par (Function.update x s z) i.1 ∅ κ.T = I.S.par x i.1 ∅ κ.T :=
      congrArg Prod.fst (I.run_update x i.1 κ.T ∅ s (Or.inl hs) z)
    have e3 : I.S.tan w (Function.update x s z) i.1 (remSet all a j.1) j κ.T
        = I.S.tan w x i.1 (remSet all a j.1) j κ.T :=
      tan_update I w x i.1 (remSet all a j.1) j κ.T (Ne.symm h) s hs z
    rw [e1, e2, e3]

end CVNet
