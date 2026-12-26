import CVNet.Traj.OneStep
/-! # Pointwise inequalities for one step -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Inst
variable (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (t : ℕ) {B : Finset (Pt κ.K I.b)} {ρ Q : ℝ}

theorem g_zero (hL : (I.step x k t).Loc B (I.X x) ρ Q) :
    ‖(I.step x k t).g B‖ ≤ I.X x * Q * I.n ^ (1 / 2 : ℝ) := by
  have h1 := (I.step x k t).step_zero hL
  rw [I.card_eq, Real.sqrt_eq_rpow] at h1
  exact h1

theorem g_one (hL : (I.step x k t).Loc B (I.X x) ρ Q) (r : Pt κ.K I.b) :
    ‖del r (I.step x k t).g B‖ ≤ I.X x * Q * (1 + I.X x * ‖del r (I.run x k t) B‖) := by
  have h1 : ‖del r (I.step x k t).g B‖ ≤ I.X x * Q * (1 + I.X x * ‖del r (I.θ x k t) B‖) :=
    (I.step x k t).step_one hL r
  have h2 : ‖del r (I.θ x k t) B‖ ≤ ‖del r (I.run x k t) B‖ := norm_fst_le (del r (I.run x k t) B)
  have hX := I.X_nonneg x
  have hQ := hL.Q_nonneg
  refine h1.trans ?_
  gcongr

theorem g_two (hL : (I.step x k t).Loc B (I.X x) ρ Q) {μ : ℝ}
    (hμ : ∀ r s, r ≠ s → ‖I.S.read (x s) (del r (I.θ x k t) B)‖ ≤ μ) {r j : Pt κ.K I.b} (hrj : r ≠ j) :
    ‖del r (del j (I.step x k t).g) B‖ ≤ I.X x * Q *
      (2 * μ + I.n ^ (1 / 2 : ℝ) * μ ^ 2 + I.X x * ‖del r (del j (I.run x k t)) B‖) := by
  have h1 : ‖del r (del j (I.step x k t).g) B‖ ≤ I.X x * Q *
      (2 * μ + √(Fintype.card (Pt κ.K I.b)) * μ ^ 2 + I.X x * ‖del r (del j (I.θ x k t)) B‖) :=
    (I.step x k t).step_two hL hμ hrj
  rw [I.card_eq, Real.sqrt_eq_rpow] at h1
  have h2 : ‖del r (del j (I.θ x k t)) B‖ ≤ ‖del r (del j (I.run x k t)) B‖ :=
    norm_fst_le (del r (del j (I.run x k t)) B)
  have hX := I.X_nonneg x
  have hQ := hL.Q_nonneg
  refine h1.trans ?_
  gcongr

variable (B)

theorem run_zero_le (ht : t < κ.T) :
    ‖I.run x k (t + 1) B‖ ≤ 2 * κ.A ^ 2 * ‖I.run x k t B‖ + (I.L)⁻¹ * (2 * κ.A * ‖(I.step x k t).g B‖) := by
  obtain ⟨𝓐, 𝓑, hA, hB, hrec⟩ := I.run_succ k t ht
  rw [hrec x B]
  exact norm_lin_le 𝓐 𝓑 hA hB (inv_pos.2 I.L_pos).le _ _

theorem run_one_le (ht : t < κ.T) (r : Pt κ.K I.b) :
    ‖del r (I.run x k (t + 1)) B‖ ≤
      2 * κ.A ^ 2 * ‖del r (I.run x k t) B‖ + (I.L)⁻¹ * (2 * κ.A * ‖del r (I.step x k t).g B‖) := by
  obtain ⟨𝓐, 𝓑, hA, hB, hrec⟩ := I.run_succ k t ht
  rw [del_lin 𝓐 𝓑 (I.L)⁻¹ (hrec x) r B]
  exact norm_lin_le 𝓐 𝓑 hA hB (inv_pos.2 I.L_pos).le _ _

theorem run_two_le (ht : t < κ.T) (r j : Pt κ.K I.b) :
    ‖del r (del j (I.run x k (t + 1))) B‖ ≤
      2 * κ.A ^ 2 * ‖del r (del j (I.run x k t)) B‖
        + (I.L)⁻¹ * (2 * κ.A * ‖del r (del j (I.step x k t).g) B‖) := by
  obtain ⟨𝓐, 𝓑, hA, hB, hrec⟩ := I.run_succ k t ht
  rw [del_lin 𝓐 𝓑 (I.L)⁻¹ (fun B => del_lin 𝓐 𝓑 (I.L)⁻¹ (hrec x) j B) r B]
  exact norm_lin_le 𝓐 𝓑 hA hB (inv_pos.2 I.L_pos).le _ _

end Inst

/-- The induction statement at time `t`. -/
structure TrajB (κ : Const) (t : ℕ) : Prop where
  run : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (fun I q x => ‖I.run x q.1 t q.2‖) 0
  p : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (fun I q x => ‖I.S.read (x q.2.2) (I.θ x q.1 t q.2.1)‖) 0
  run1 : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (fun I q x => ‖del q.2.2 (I.run x q.1 t) q.2.1‖) (-1 / 2)
  run2 : Dom
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (fun I q x => ‖del q.2.2.1.1 (del q.2.2.1.2 (I.run x q.1 t)) q.2.1‖) (-1)
  p1 : Dom
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (fun I q x => ‖I.S.read (x q.2.2.1.2) (del q.2.2.1.1 (I.θ x q.1 t) q.2.1)‖) (-1 / 2)

end CVNet
