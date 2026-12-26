import CVNet.Traj.DeletionLinear
/-! # Pointwise bound for double deletions from the inductive bounds -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

theorem p1_of_run (t : ℕ)
    (h1 : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => ‖del q.2.2 (I.run x q.1 t) q.2.1‖) (-1 / 2))
    (h2 : Dom
      (ι := fun I : Inst.{u} κ =>
        Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
      (fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 t)) q.2.1‖) (-1)) :
    Dom
      (ι := fun I : Inst.{u} κ =>
        Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
      (fun I q x => ‖I.S.read (x q.2.2.1.2) (del q.2.2.1.1 (I.θ x q.1 t) q.2.1)‖) (-1 / 2) := by
  have hA : Dom
      (ι := fun I : Inst.{u} κ =>
        Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
      (fun I q x => ‖del q.2.2.1.1 (I.θ x q.1 t) (insert q.2.2.1.2 q.2.1)‖) (-1 / 2) :=
    (h1.reindex
      (ι' := fun I : Inst.{u} κ =>
        Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
      fun I q => (q.1, insert q.2.2.1.2 q.2.1, q.2.2.1.1)).of_le (fun _ _ _ => norm_nonneg _)
      fun I q x => norm_fst_le (del q.2.2.1.1 (I.run x q.1 t) (insert q.2.2.1.2 q.2.1))
  have hB := Dom.indep_one
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (fun I q => q.2.2.1.2)
    (fun I q x => del q.2.2.1.1 (I.θ x q.1 t) (insert q.2.2.1.2 q.2.1))
    (fun I q => by
      have h := (I.measurable_theta q.1 t (insert q.2.2.1.2 q.2.1)).sub
        (I.measurable_theta q.1 t (insert q.2.2.1.1 (insert q.2.2.1.2 q.2.1)))
      exact h)
    (fun I q x z => by
      simp only [del]
      rw [I.theta_update x q.1 t _ q.2.2.1.2 (Or.inr (mem_insert_self _ _)) z,
        I.theta_update x q.1 t _ q.2.2.1.2
          (Or.inr (mem_insert_of_mem (mem_insert_self _ _))) z]) hA
  have h2' := h2.reindex
    (ι' := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    fun I q => (q.1, q.2.1, ⟨(q.2.2.1.2, q.2.2.1.1), q.2.2.2.symm⟩)
  have hC := (X_dom'.mul h2').cast (show (1 / 2 : ℝ) + -1 = -1 / 2 by norm_num)
  refine (hB.add hC).of_le (fun _ _ _ => norm_nonneg _) fun I q x => ?_
  refine (I.read_split x q.2.2.1.2 (del q.2.2.1.1 (I.θ x q.1 t)) q.2.1).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    (norm_fst_le (del q.2.2.1.2 (del q.2.2.1.1 (I.run x q.1 t)) q.2.1)) (I.X_nonneg x)

end CVNet
