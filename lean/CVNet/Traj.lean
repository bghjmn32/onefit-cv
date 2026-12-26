import CVNet.Step
import CVNet.Traj.Induction
/-! # Pointwise bounds along the training trajectory -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

section Traj
variable (t : ℕ) (ht : t ≤ κ.T)
include ht

theorem run_dom : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (fun I q x => ‖I.run x q.1 t q.2‖) 0 := by
  exact (traj_all t ht).run
theorem p_dom : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (fun I q x => ‖I.S.read (x q.2.2) (I.θ x q.1 t q.2.1)‖) 0 := by
  exact (traj_all t ht).p
theorem run1_dom : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (fun I q x => ‖del q.2.2 (I.run x q.1 t) q.2.1‖) (-1 / 2) := by
  exact (traj_all t ht).run1
theorem run2_dom : Dom
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 t)) q.2.1‖) (-1) := by
  exact (traj_all t ht).run2
theorem p1_dom : Dom
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (fun I q x => ‖I.S.read (x q.2.2.1.2) (del q.2.2.1.1 (I.θ x q.1 t) q.2.1)‖) (-1 / 2) := by
  exact (traj_all t ht).p1
theorem p1_diag_dom : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (fun I q x => ‖I.S.read (x q.2.2) (del q.2.2 (I.θ x q.1 t) q.2.1)‖) 0 := by
  have h := (X_dom'.mul (traj_all t ht).run1).cast (show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num)
  refine h.of_le (fun _ _ _ => norm_nonneg _) fun I q x => (I.read_le x _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_fst_le (del q.2.2 (I.run x q.1 t) q.2.1)) (I.X_nonneg x)
theorem p2_dom : Dom
    (ι := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Pt κ.K I.b)
    (fun I q x => ‖I.S.read (x q.2.2.2) (del q.2.2.1.1.1 (del q.2.2.1.1.2 (I.θ x q.1 t)) q.2.1)‖)
    (-1 / 2) := by
  have h2 := (traj_all t ht).run2.reindex
    (ι' := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Pt κ.K I.b)
    fun I q => (q.1, q.2.1, q.2.2.1)
  have h := (X_dom'.mul h2).cast (show (1 / 2 : ℝ) + -1 = -1 / 2 by norm_num)
  refine h.of_le (fun _ _ _ => norm_nonneg _) fun I q x => (I.read_le x _ _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (norm_fst_le (del q.2.2.1.1.1 (del q.2.2.1.1.2 (I.run x q.1 t)) q.2.1)) (I.X_nonneg x)
theorem p2_test_dom : Dom
    (ι := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Fin I.b)
    (fun I q x =>
      ‖I.S.read (x (q.1, q.2.2.2)) (del q.2.2.1.1.1 (del q.2.2.1.1.2 (I.θ x q.1 t)) q.2.1)‖)
    (-1) := by
  have h2 := (traj_all t ht).run2.reindex
    (ι' := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Fin I.b)
    fun I q => (q.1, q.2.1, q.2.2.1)
  refine Dom.indep_one
    (ι := fun I : Inst.{u} κ =>
      Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Fin I.b)
    (fun I q => (q.1, q.2.2.2))
    (fun I q x => del q.2.2.1.1.1 (del q.2.2.1.1.2 (I.θ x q.1 t)) q.2.1) (fun I q => ?_)
    (fun I q x z => ?_) ?_
  · have hm := fun B : Finset (Pt κ.K I.b) => I.measurable_theta q.1 t B
    have h := ((hm q.2.1).sub (hm (insert q.2.2.1.1.2 q.2.1))).sub
      ((hm (insert q.2.2.1.1.1 q.2.1)).sub (hm (insert q.2.2.1.1.2 (insert q.2.2.1.1.1 q.2.1))))
    exact h
  · have hu := fun B : Finset (Pt κ.K I.b) => I.theta_update x q.1 t B (q.1, q.2.2.2) (Or.inl rfl) z
    simp only [del, hu]
  · exact h2.of_le (fun _ _ _ => norm_nonneg _) fun I q x =>
      norm_fst_le (del q.2.2.1.1.1 (del q.2.2.1.1.2 (I.run x q.1 t)) q.2.1)
end Traj

theorem loc_dom (t : ℕ) (ht : t < κ.T) :
    ∃ ρ Q : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Q 0 ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        1 ≤ Q I (k, B) x ∧ (I.step x k t).Loc B (I.X x) (ρ I (k, B) x) (Q I (k, B) x) := by
  exact loc_of_p t ht (traj_all t ht.le).p

end CVNet
