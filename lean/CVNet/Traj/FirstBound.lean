import CVNet.Traj.DeletionLinear
/-! # Pointwise bound for single deletions from the inductive bounds -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

theorem p_of_run (t : ℕ)
    (h0 : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
      (fun I q x => ‖I.run x q.1 t q.2‖) 0)
    (h1 : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => ‖del q.2.2 (I.run x q.1 t) q.2.1‖) (-1 / 2)) :
    Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => ‖I.S.read (x q.2.2) (I.θ x q.1 t q.2.1)‖) 0 := by
  have hA : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => ‖I.θ x q.1 t (insert q.2.2 q.2.1)‖) 0 :=
    (h0.reindex (ι' := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      fun I q => (q.1, insert q.2.2 q.2.1)).of_le (fun _ _ _ => norm_nonneg _)
      fun I q x => norm_fst_le (I.run x q.1 t (insert q.2.2 q.2.1))
  have hB := Dom.indep_one (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (fun I q => q.2.2) (fun I q x => I.θ x q.1 t (insert q.2.2 q.2.1))
    (fun I q => I.measurable_theta q.1 t _)
    (fun I q x z => I.theta_update x q.1 t _ q.2.2 (Or.inr (mem_insert_self _ _)) z) hA
  have hC := (X_dom'.mul h1).cast (show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num)
  refine (hB.add hC).of_le (fun _ _ _ => norm_nonneg _) fun I q x => ?_
  refine (I.read_split x q.2.2 (I.θ x q.1 t) q.2.1).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (norm_fst_le (del q.2.2 (I.run x q.1 t) q.2.1)) (I.X_nonneg x)

end CVNet
