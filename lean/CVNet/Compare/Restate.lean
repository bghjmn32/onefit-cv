import CVNet.Compare.Example
/-! # Four statements restated and derived from the theorems -/
open MeasureTheory
namespace CVNet
example (κ : Const) (b : ℕ) (hb : 2 ≤ b) : ∃ I : Inst.{0} κ, I.b = b ∧ 1 / 16 ≤ I.cv.s2 I.P ∧
    (0 < κ.T → ∀ x p q, p.1 ≠ q.1 → I.cv.delTable x p q ≠ 0) := exists_nondegenerate_inst κ b hb
example (κ : Const) (N : ℕ) : ∃ I : Inst.{0} κ, N ≤ I.b ∧ (1 / 4 : ℝ) ^ 2 ≤ I.cv.s2 I.P := by
  obtain ⟨I, h1, h2, -⟩ := exists_nondegenerate_inst.{0} κ (max N 2) (le_max_right _ _)
  exact ⟨I, by rw [h1]; exact le_max_left _ _, by norm_num at h2 ⊢; exact h2⟩
example (κ : Const) (I : Inst.{0} κ) (z : ℝ) (_ : 0 ≤ z) : I.cv.cover I.P z =
    (sampleLaw κ.K I.b I.P).real {x | I.cv.Rbar I.P x ∈ Set.Icc
      (I.cv.Rhat x - z * √(max (I.cv.Vhat x) 0 / ((κ.K : ℝ) * I.b)))
      (I.cv.Rhat x + z * √(max (I.cv.Vhat x) 0 / ((κ.K : ℝ) * I.b)))} := cover_eq_clipped_Icc I z
example (κ : Const) (σ : ℝ) (hσ : 0 < σ) (z α : ℝ) (hz : IsTwoSided z α) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{0} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      |(sampleLaw κ.K I.b I.P).real {x | I.cv.Rbar I.P x ∈ Set.Icc
        (I.cv.Rhat x - z * √(max (I.cv.Vhat x) 0 / I.n)) (I.cv.Rhat x + z * √(max (I.cv.Vhat x) 0 / I.n))}
        - (1 - α)| ≤ η := multistep_network_Icc κ σ hσ z α hz η hη
example (κ₁ κ₂ : Const) (J : Duel.{0} κ₁ κ₂) :
    GDHyp J.toInstDiff.S J.P (κ₁.duel κ₂).T (κ₁.duel κ₂).A (κ₁.duel κ₂).C₀ (κ₁.duel κ₂).C (κ₁.duel κ₂).M (κ₁.duel κ₂).c
      (κ₁.duel κ₂).Cp := J.toInstDiff.hyp
example (κ₁ κ₂ : Const) (J : Duel.{0} κ₁ κ₂) : J.toInstDiff.b = J.b ∧ J.toInstDiff.Z = J.Z := ⟨rfl, rfl⟩
example (κ₁ κ₂ : Const) (J : Duel.{0} κ₁ κ₂) (x k B) (ζ : J.Z) :
    J.toInstDiff.cv.φ x k B ζ
      = J.S.score ζ (J.S.read ζ (J.S.par x k B κ₁.T)) - J.S'.score ζ (J.S'.read ζ (J.S'.par x k B κ₂.T)) := by
  rw [J.toInstDiff_cv]; rfl
example (κ₁ κ₂ : Const) (b : ℕ) (hb : 2 ≤ b) (Z Θ E Θ' E' : Type) [MeasurableSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ'] [MeasurableSpace Θ'] [BorelSpace Θ']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E κ₁.K b) (S' : GDSpec Z Θ' E' κ₁.K b)
    (h : GDHyp S P κ₁.T κ₁.A κ₁.C₀ κ₁.C κ₁.M κ₁.c κ₁.Cp) (h' : GDHyp S' P κ₂.T κ₂.A κ₂.C₀ κ₂.C κ₂.M κ₂.c κ₂.Cp) :
    ∃ J : Duel.{0} κ₁ κ₂, J.b = b ∧ J.Z = Z :=
  ⟨{ b := b, two_le_b := hb, Z := Z, Θ := Θ, E := E, P := P, S := S, hyp := h, Θ' := Θ', E' := E', S' := S', hyp' := h' }, rfl, rfl⟩
example (κ : Const) (σ : ℝ) (hσ : 0 < σ) (z α : ℝ) (hz : IsTwoSided z α) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{0} κ) (t : ℕ), t ≤ κ.T → N ≤ I.b → σ ^ 2 ≤ (I.S.toCV t).s2 I.P →
      |(I.S.toCV t).cover I.P z - (1 - α)| ≤ η := by
  obtain ⟨N, h⟩ := (multistep_network_checkpoints.{0} κ).2.2 σ hσ z α hz η hη
  exact ⟨N, fun I t ht hb hs => (h I t ht hb hs).1⟩
#check @compare_two_procedures
#check @compare_checkpoints
#print axioms exists_nondegenerate_inst
#print axioms cover_eq_clipped_Icc
#print axioms multistep_network_Icc
#print axioms compare_two_procedures
#print axioms Duel.toInstDiff_cv
end CVNet
