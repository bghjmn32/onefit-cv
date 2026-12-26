import CVNet.Traj.Pointwise
/-! # Induction step for double deletions -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

attribute [local irreducible] Inst.run Inst.θ Inst.step Inst.X Inst.L del

theorem run2_rec (t : ℕ) (ht : t < κ.T) (h : TrajB.{u} κ t) :
    Dom
      (ι := fun I : Inst.{u} κ =>
        Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
      (fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 (t + 1))) q.2.1‖) (-1) := by
  obtain ⟨ρ, Q, hQ, hL⟩ := loc_of_p t ht h.p
  obtain ⟨μ, hμ, hμ0, hμle⟩ := Dom.exists_max
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (F := fun I : Inst.{u} κ => {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) 2 1
    (fun I => card_offdiag (K := κ.K) (b := I.b))
    (X := fun I q f x => ‖I.S.read (x f.1.2) (del f.1.1 (I.θ x q.1 t) q.2)‖)
    (h.p1.reindex (ι' := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) ×
        {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) fun I q => (q.1.1, q.1.2, q.2))
  have hQ' := hQ.reindex
    (ι' := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    fun I q => (q.1, q.2.1)
  have hμ' := hμ.reindex
    (ι' := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    fun I q => (q.1, q.2.1)
  have hH : Dom
      (ι := fun I : Inst.{u} κ =>
        Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
      (fun I q x => 2 * μ I (q.1, q.2.1) x + I.n ^ (1 / 2 : ℝ) * μ I (q.1, q.2.1) x ^ 2
        + I.X x * ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 t)) q.2.1‖) (-1 + 1 / 2) := by
    have e1 := ((Dom.const 2).mul hμ').cast (show (0 : ℝ) + -1 / 2 = -1 + 1 / 2 by norm_num)
    have e2 := ((Dom.npow (1 / 2)).mul (hμ'.pow 2)).cast
      (show (1 / 2 : ℝ) + ((2 : ℕ) : ℝ) * (-1 / 2) = -1 + 1 / 2 by norm_num)
    have e3 := (X_dom'.mul h.run2).cast (show (1 / 2 : ℝ) + -1 = -1 + 1 / 2 by norm_num)
    exact (e1.add e2).add e3
  refine step_dom
    (ι := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (a := -1) (Y := fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 (t + 1))) q.2.1‖)
    (V := fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 t)) q.2.1‖)
    (G := fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.step x q.1 t).g) q.2.1‖)
    (Q := fun I q x => Q I (q.1, q.2.1) x)
    (H := fun I q x => 2 * μ I (q.1, q.2.1) x + I.n ^ (1 / 2 : ℝ) * μ I (q.1, q.2.1) x ^ 2
        + I.X x * ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 t)) q.2.1‖) h.run2 hQ' hH
    (fun _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) (fun I q x => ?_) (fun I q x => ?_)
  · exact I.g_two x q.1 t (hL I q.1 q.2.1 x).2
      (fun r s hrs => (le_abs_self _).trans (hμle I (q.1, q.2.1) ⟨(r, s), hrs⟩ x)) q.2.2.2
  · exact I.run_two_le x q.1 t q.2.1 ht q.2.2.1.1 q.2.2.1.2

end CVNet
