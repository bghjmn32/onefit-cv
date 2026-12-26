import CVNet.Traj.InductionFirst
import CVNet.Traj.InductionSecond
import CVNet.Traj.FirstBound
import CVNet.Traj.SecondBound
/-! # Simultaneous induction for the pointwise bounds along the trajectory -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

theorem traj_zero : TrajB.{u} κ 0 := by
  have h0 : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
      (fun I q x => ‖I.run x q.1 0 q.2‖) 0 := by
    refine (Dom.const κ.C₀).of_le (fun _ _ _ => norm_nonneg _) fun I q x => ?_
    change ‖((I.S.init q.1, 0) : I.Θ × I.Θ)‖ ≤ κ.C₀
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact I.hyp.init_le q.1
  have h1 : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => ‖del q.2.2 (I.run x q.1 0) q.2.1‖) (-1 / 2) := by
    refine (Dom.npow (-1 / 2)).of_le (fun _ _ _ => norm_nonneg _) fun I q x => ?_
    have : del q.2.2 (I.run x q.1 0) q.2.1 = 0 := sub_self ((I.S.init q.1, 0) : I.Θ × I.Θ)
    rw [this, norm_zero]
    exact Real.rpow_nonneg I.n_pos.le _
  have h2 : Dom
      (ι := fun I : Inst.{u} κ =>
        Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
      (fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 0)) q.2.1‖) (-1) := by
    refine (Dom.npow (-1)).of_le (fun _ _ _ => norm_nonneg _) fun I q x => ?_
    have : del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 0)) q.2.1 = 0 :=
      sub_self (((I.S.init q.1, 0) : I.Θ × I.Θ) - (I.S.init q.1, 0))
    rw [this, norm_zero]
    exact Real.rpow_nonneg I.n_pos.le _
  exact ⟨h0, p_of_run 0 h0 h1, h1, h2, p1_of_run 0 h1 h2⟩

theorem traj_all : ∀ t : ℕ, t ≤ κ.T → TrajB.{u} κ t
  | 0, _ => traj_zero
  | t + 1, ht => by
    have h := traj_all t (Nat.le_of_succ_le ht)
    have h0 := run_rec t ht h
    have h1 := run1_rec t ht h
    have h2 := run2_rec t ht h
    exact ⟨h0, p_of_run (t + 1) h0 h1, h1, h2, p1_of_run (t + 1) h1 h2⟩

end CVNet
