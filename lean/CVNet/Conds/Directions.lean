import CVNet.Conds.HeldOutPoint
/-! # Directions given by the centred losses at a fixed test point -/

open MeasureTheory Finset

namespace CVNet
namespace CondsAux
universe u v w
variable {κ : Const}

/-- The direction `c_i = J_i^{\{j\}}`, zero when `i` and `j` are in the same fold. -/
noncomputable def dirJ (I : Inst.{u} κ) (j : Pt κ.K I.b) (x : I.Ω) (i : Pt κ.K I.b) : ℝ :=
  if i.1 ≠ j.1 then I.cv.J I.P x i {j} else 0

theorem meas_dirJ (I : Inst.{u} κ) (j i : Pt κ.K I.b) : Measurable fun x : I.Ω => dirJ I j x i := by
  by_cases h : i.1 ≠ j.1
  · simp only [dirJ, ite_eq_left h]; exact meas_J I i {j}
  · simp only [dirJ, ite_eq_right h]; exact measurable_const

theorem dirJ_update (I : Inst.{u} κ) (j : Pt κ.K I.b) (x : I.Ω) (z : I.Z) (i : Pt κ.K I.b) :
    dirJ I j (Function.update x j z) i = dirJ I j x i := by
  by_cases h : i.1 ≠ j.1
  · simp only [dirJ, ite_eq_left h]
    exact J_update I x i {j} j (fun e => h (congrArg Prod.fst e.symm))
      (Or.inr (Finset.mem_singleton_self j)) z
  · simp only [dirJ, ite_eq_right h]

theorem M_nonneg (κ : Const) : 0 ≤ 2 * κ.M := by have := κ.one_le_M; linarith

theorem abs_dirJ_le (I : Inst.{u} κ) (j : Pt κ.K I.b) (x : I.Ω) (i : Pt κ.K I.b) :
    |dirJ I j x i| ≤ 2 * κ.M := by
  by_cases h : i.1 ≠ j.1
  · simp only [dirJ, ite_eq_left h]; exact abs_J_le I x i {j}
  · simp only [dirJ, ite_eq_right h, abs_zero]; exact M_nonneg κ

theorem rpow_split (I : Inst.{u} κ) (ε a : ℝ) (q m : ℕ) (h : (q : ℝ) * a = -(m : ℝ)) :
    I.n ^ (ε + (q : ℝ) * a) = I.n ^ ε / I.n ^ m := by
  rw [h, ← sub_eq_add_neg, Real.rpow_sub (n_pos I), Real.rpow_natCast]

end CondsAux
end CVNet
