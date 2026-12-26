import CVNet.Group
/-! # Definitions for the evaluation score -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

/-- Base sets used by the local radius: `B` itself and `B ∪ {r, j}`. -/
def insO {α : Type*} [DecidableEq α] (o : Option (α × α)) (B : Finset α) : Finset α :=
  match o with
  | none => B
  | some q => insert q.1 (insert q.2 B)

namespace Inst
variable (I : Inst.{u} κ)

/-- Local radius at the point `ζ`: maximum of the final readout norms over the base sets. -/
noncomputable def rad (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) : ℝ :=
  (univ : Finset (Option (Pt κ.K I.b × Pt κ.K I.b))).sup' ⟨none, mem_univ _⟩
    fun o => ‖I.S.read ζ (I.θ x k κ.T (insO o B))‖

/-- Derivative bound at the point `ζ`. -/
noncomputable def Qs (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) : ℝ :=
  κ.C * (1 + 3 * I.rad x k B ζ) ^ κ.c

/-- Final loss `φ x k B ζ` as a function of the base set. -/
noncomputable def ls (x : I.Ω) (k : Fin κ.K) (ζ : I.Z) (B : Finset (Pt κ.K I.b)) : ℝ := I.cv.φ x k B ζ

/-- First difference of the final readout, `read ζ (δ_r θ_T^B)`. -/
noncomputable def q1 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r : Pt κ.K I.b) : I.E :=
  I.S.read ζ (del r (I.θ x k κ.T) B)
/-- Second difference of the final readout, `read ζ (δ_r δ_j θ_T^B)`. -/
noncomputable def q2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r j : Pt κ.K I.b) : I.E :=
  I.S.read ζ (del r (del j (I.θ x k κ.T)) B)

end Inst

end CVNet
