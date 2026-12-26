import CVNet.Traj.Pointwise
/-! # Induction step for single deletions -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

attribute [local irreducible] Inst.run Inst.θ Inst.step Inst.X Inst.n Inst.L del

theorem run_rec (t : ℕ) (ht : t < κ.T) (h : TrajB.{u} κ t) :
    Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
      (fun I q x => ‖I.run x q.1 (t + 1) q.2‖) 0 := by
  obtain ⟨ρ, Q, hQ, hL⟩ := loc_of_p t ht h.p
  refine step_dom (V := fun I q x => ‖I.run x q.1 t q.2‖)
    (G := fun I q x => ‖(I.step x q.1 t).g q.2‖) (Q := Q)
    (H := fun I _ _ => I.n ^ (1 / 2 : ℝ)) h.run hQ ((Dom.npow (1 / 2)).cast (by norm_num))
    (fun _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) (fun I q x => ?_) (fun I q x => ?_)
  · exact I.g_zero x q.1 t (hL I q.1 q.2 x).2
  · exact I.run_zero_le x q.1 t q.2 ht

theorem run1_rec (t : ℕ) (ht : t < κ.T) (h : TrajB.{u} κ t) :
    Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => ‖del q.2.2 (I.run x q.1 (t + 1)) q.2.1‖) (-1 / 2) := by
  obtain ⟨ρ, Q, hQ, hL⟩ := loc_of_p t ht h.p
  have hQ' := hQ.reindex
    (ι' := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    fun I q => (q.1, q.2.1)
  have hH : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => 1 + I.X x * ‖del q.2.2 (I.run x q.1 t) q.2.1‖) (-1 / 2 + 1 / 2) :=
    ((Dom.const 1).cast (by norm_num)).add ((X_dom'.mul h.run1).cast (by norm_num))
  refine step_dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (a := -1 / 2) (Y := fun I q x => ‖del q.2.2 (I.run x q.1 (t + 1)) q.2.1‖)
    (V := fun I q x => ‖del q.2.2 (I.run x q.1 t) q.2.1‖)
    (G := fun I q x => ‖del q.2.2 (I.step x q.1 t).g q.2.1‖)
    (Q := fun I q x => Q I (q.1, q.2.1) x)
    (H := fun I q x => 1 + I.X x * ‖del q.2.2 (I.run x q.1 t) q.2.1‖) h.run1 hQ' hH
    (fun _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) (fun I q x => ?_) (fun I q x => ?_)
  · exact I.g_one x q.1 t (hL I q.1 q.2.1 x).2 q.2.2
  · exact I.run_one_le x q.1 t q.2.1 ht q.2.2

end CVNet
