import CVNet.Score.GroupedQ
/-! # Grouped expansion of the evaluation score -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Inst
variable (I : Inst.{u} κ)

theorem ls_one (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r : Pt κ.K I.b) :
    |del r (I.ls x k ζ) B| ≤ I.Qs x k B ζ * ‖I.q1 x k B ζ r‖ :=
  I.ls_one' x k B ζ r

theorem ls_two (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r j : Pt κ.K I.b) :
    |del r (del j (I.ls x k ζ)) B| ≤
      I.Qs x k B ζ * (‖I.q1 x k B ζ r‖ * ‖I.q1 x k B ζ j‖ + ‖I.q2 x k B ζ r j‖) :=
  I.ls_two' x k B ζ r j

theorem ls_grp1 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (c : Pt κ.K I.b → ℝ) :
    |∑ r, c r * del r (I.ls x k ζ) B| ≤
      I.Qs x k B ζ * (‖I.S.read ζ (∑ r, c r • del r (I.θ x k κ.T) B)‖
        + ∑ r, |c r| * ‖I.q1 x k B ζ r‖ ^ 2) :=
  I.ls_grp1' x k B ζ c

theorem ls_grp2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (c : Pt κ.K I.b → ℝ)
    (j : Pt κ.K I.b) :
    |∑ r ∈ univ.erase j, c r * del r (del j (I.ls x k ζ)) B| ≤
      I.Qs x k B ζ * (‖I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B)‖
        + ‖I.q1 x k B ζ j‖ * ‖I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B)‖
        + ∑ r ∈ univ.erase j, |c r| *
            ((‖I.q1 x k B ζ r‖ + ‖I.q1 x k B ζ j‖ + ‖I.q2 x k B ζ r j‖)
              * (‖I.q2 x k B ζ r j‖ + ‖I.q1 x k B ζ r‖ * ‖I.q1 x k B ζ j‖))) :=
  I.ls_grp2' x k B ζ c j

end Inst

theorem Qs_dom : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Fin I.b)
    (fun I q x => I.Qs x q.1 q.2.1 (x (q.1, q.2.2))) 0 :=
  Qs_dom'

theorem risk_grp1_dom :
    ∃ Kr : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Kr (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Kr I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          |∑ r, c r * del r (I.cv.risk I.P x k) B| ≤ Kr I (k, B) x * √(∑ r, c r ^ 2) :=
  risk_grp1_dom'

theorem risk_grp2_dom :
    ∃ Kr : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Kr (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Kr I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          √(∑ j, (∑ r ∈ univ.erase j, c r * del r (del j (I.cv.risk I.P x k)) B) ^ 2)
            ≤ Kr I (k, B) x * √(∑ r, c r ^ 2) :=
  risk_grp2_dom'

section Conds
variable (κ)

theorem cond_var {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (k : Fin κ.K),
    ∑ r ∈ univ.filter (fun r : Pt κ.K I.b => r.1 ≠ k),
      ∫ x, (I.cv.condVar I.P x k ∅ - I.cv.condVar I.P x k {r}) ^ 2 ∂I.law ≤ C * I.n ^ ε / I.n :=
  cond_var' κ hε

theorem cond_grpQ {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (k : Fin κ.K),
    ∑ r ∈ univ.filter (fun r : Pt κ.K I.b => r.1 ≠ k),
      ∫ x, (∑ i : Fin I.b, ∑ j ∈ univ.filter (fun j : Pt κ.K I.b => j.1 ≠ k ∧ j ≠ r),
        I.cv.ddJ I.P x (k, i) r j ∅ * I.cv.dJ I.P x j (k, i) ∅) ^ 2 ∂I.law ≤ C * I.n ^ ε * I.n :=
  cond_grpQ' κ hε

end Conds

end CVNet
