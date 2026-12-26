import CVNet.ReadTable.Gram
/-! # The table read from tangents against the table of deletions -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

theorem measurable_dtil (I : Inst.{u} κ) (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin I.b)) (i j : Pt κ.K I.b) :
    Measurable fun x : I.Ω => I.S.dtil κ.T w all x a i j :=
  tbl_measurable_dtil I w all a i j

theorem dtil_sub_dom : Dom
    (ι := fun I : Inst.{u} κ => Σ q : SrcIx I, {p : Pt κ.K I.b × Pt κ.K I.b //
      p.1.1 ≠ p.2.1 ∧ p.1 ∈ srcPts q.a ∧ p.2 ∈ srcPts q.a})
    (fun I q x => (I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2.1.1 q.2.1.2 - I.cv.delTable x q.2.1.1 q.2.1.2)
      / √((q.1.h : ℝ) / I.b)) (-1 / 2) :=
  (tbl_dtil_sub_dom (κ := κ)).reindex (ι' := fun I : Inst.{u} κ => Σ q : SrcIx I,
      {p : Pt κ.K I.b × Pt κ.K I.b // p.1.1 ≠ p.2.1 ∧ p.1 ∈ srcPts q.a ∧ p.2 ∈ srcPts q.a})
    fun _ q => ⟨q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.2⟩⟩

theorem dtil_dom : Dom
    (ι := fun I : Inst.{u} κ => Σ q : SrcIx I, {p : Pt κ.K I.b × Pt κ.K I.b //
      p.1.1 ≠ p.2.1 ∧ p.1 ∈ srcPts q.a ∧ p.2 ∈ srcPts q.a})
    (fun I q x => I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2.1.1 q.2.1.2) (-1 / 2) :=
  (tbl_dtil_dom (κ := κ)).reindex (ι' := fun I : Inst.{u} κ => Σ q : SrcIx I,
      {p : Pt κ.K I.b × Pt κ.K I.b // p.1.1 ≠ p.2.1 ∧ p.1 ∈ srcPts q.a ∧ p.2 ∈ srcPts q.a})
    fun _ q => ⟨q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.2⟩⟩

theorem delTable_dom : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b)
    (fun I q x => I.cv.delTable x q.1 q.2) (-1 / 2) :=
  tbl_delTable_dom

theorem gram_dom : Dom
    (ι := fun I : Inst.{u} κ => SrcIx I × {p : (Fin κ.K × Fin κ.K) × (Fin I.b × Fin I.b) //
      p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2})
    (fun I q x => (∑ j ∈ q.1.a q.2.1.1.2,
        I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.1) (q.2.1.1.2, j)
          * I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.2) (q.2.1.1.2, j)) / √(q.1.h : ℝ)) (-1) :=
  tbl_gram_dom

end CVNet
