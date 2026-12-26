import CVNet.ReadTable.Index
/-! # Entrywise linearisation error -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

theorem tbl_delTable_eq (I : Inst.{u} κ) (x : I.Ω) (i j : Pt κ.K I.b) (h : i.1 ≠ j.1) :
    I.cv.delTable x i j = del j (I.ls x i.1 (x i)) ∅ := by
  unfold CVArray.delTable
  rw [ite_eq_right h]
  rfl

theorem tbl_delTable_dom : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b)
    (fun I q x => I.cv.delTable x q.1 q.2) (-1 / 2) := by
  have h := (CondsAux.del_ls_dom (κ := κ)).reindex
    (fun I (q : Pt κ.K I.b × Pt κ.K I.b) => ((q.1, (∅ : Finset (Pt κ.K I.b))), q.2))
  refine h.mono fun I q x => ?_
  by_cases hq : q.1.1 = q.2.1
  · have h0 : I.cv.delTable x q.1 q.2 = 0 := by
      unfold CVArray.delTable; rw [ite_eq_left hq]
    rw [h0, abs_zero]; exact abs_nonneg _
  · rw [tbl_delTable_eq I x _ _ hq]

theorem tbl_read_err (I : Inst.{u} κ) (x : I.Ω) (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin I.b))
    (i j : Pt κ.K I.b) (h : i.1 ≠ j.1) :
    |I.S.dtil κ.T w all x a i j - I.cv.delTable x i j| ≤
      I.Qs x i.1 ∅ (x i) * ‖I.S.read (x i)
          (I.S.tan w x i.1 (remSet all a j.1) j κ.T - del j (I.run x i.1 κ.T) ∅).1‖
        + I.Qs x i.1 ∅ (x i) * ‖I.q1 x i.1 ∅ (x i) j‖ ^ 2 := by
  rw [tbl_delTable_eq I x i j h]
  set L := fderiv ℝ (I.S.score (x i)) (I.S.read (x i) (I.θ x i.1 κ.T ∅)) with hL
  have e1 : I.S.dtil κ.T w all x a i j
      = L (I.S.read (x i) (I.S.tan w x i.1 (remSet all a j.1) j κ.T).1) := by
    unfold GDSpec.dtil
    rw [ite_eq_right h]
    rfl
  have e2 : (I.S.tan w x i.1 (remSet all a j.1) j κ.T).1
      = (I.S.tan w x i.1 (remSet all a j.1) j κ.T - del j (I.run x i.1 κ.T) ∅).1
        + del j (I.θ x i.1 κ.T) ∅ := by
    have e3 : (del j (I.run x i.1 κ.T) ∅).1 = del j (I.θ x i.1 κ.T) ∅ := rfl
    rw [Prod.fst_sub, e3, sub_add_cancel]
  rw [e1, e2, map_add, map_add]
  have e4 : L (I.S.read (x i) (del j (I.θ x i.1 κ.T) ∅)) = L (I.q1 x i.1 ∅ (x i) j) := rfl
  rw [e4, add_sub_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (I.score_norms x i.1 ∅ (x i)).1 (norm_nonneg _))
  · rw [abs_sub_comm]
    exact I.ls_one_rem x i.1 ∅ (x i) j

/-- Index: a source design and a cross-fold pair (test point, source); the test point is
arbitrary. -/
abbrev TblIx (I : Inst.{u} κ) : Type :=
  Σ q : SrcIx I, {p : Pt κ.K I.b × Pt κ.K I.b // p.1.1 ≠ p.2.1 ∧ p.2 ∈ srcPts q.a}

/-- Error of the tangent trajectory divided by `√(h/b)`. -/
noncomputable def tbl_errDir (I : Inst.{u} κ) (q : TblIx I) (x : I.Ω) : I.Θ :=
  (√((q.1.h : ℝ) / I.b))⁻¹ • (I.S.tan q.1.w x q.2.1.1.1 (remSet q.1.all q.1.a q.2.1.2.1) q.2.1.2 κ.T
    - del q.2.1.2 (I.run x q.2.1.1.1 κ.T) ∅).1

theorem tbl_measurable_errDir (I : Inst.{u} κ) (q : TblIx I) : Measurable (tbl_errDir I q) := by
  have h1 := measurable_tan I q.1.w q.2.1.1.1 (remSet q.1.all q.1.a q.2.1.2.1) q.2.1.2 κ.T
  have h2 : Measurable fun x : I.Ω => del q.2.1.2 (I.run x q.2.1.1.1 κ.T) ∅ :=
    (I.measurable_run q.2.1.1.1 κ.T ∅).sub (I.measurable_run q.2.1.1.1 κ.T (insert q.2.1.2 ∅))
  have h3 := ((h1.sub h2).fst).const_smul ((√((q.1.h : ℝ) / I.b))⁻¹)
  exact h3

theorem tbl_errDir_update (I : Inst.{u} κ) (q : TblIx I) (x : I.Ω) (z : I.Z) :
    tbl_errDir I q (Function.update x q.2.1.1 z) = tbl_errDir I q x := by
  unfold tbl_errDir del
  rw [tan_update I q.1.w x q.2.1.1.1 _ q.2.1.2 κ.T (Ne.symm q.2.2.1) q.2.1.1 rfl z,
    I.run_update x q.2.1.1.1 κ.T ∅ q.2.1.1 (Or.inl rfl) z,
    I.run_update x q.2.1.1.1 κ.T (insert q.2.1.2 ∅) q.2.1.1 (Or.inl rfl) z]

theorem tbl_errDir_dom : Dom (ι := fun I : Inst.{u} κ => TblIx I)
    (fun I q x => ‖tbl_errDir I q x‖) (-1 / 2) := by
  have h := (tan_err_dom (κ := κ) κ.T le_rfl).reindex
    (fun I (q : TblIx I) => tbl_tanIx q.1 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)
  refine h.of_le (fun _ _ _ => norm_nonneg _) fun I q x => ?_
  have hs := q.1.tbl_sqrt_ratio_pos
  unfold tbl_errDir
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hs.le), mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_fst_le _) hs.le

theorem tbl_read_errDir_dom : Dom (ι := fun I : Inst.{u} κ => TblIx I)
    (fun I q x => ‖I.S.read (x q.2.1.1) (tbl_errDir I q x)‖) (-1 / 2) :=
  Dom.indep_one (ι := fun I : Inst.{u} κ => TblIx I) (fun _ q => q.2.1.1) (fun I q x => tbl_errDir I q x)
    (fun I q => tbl_measurable_errDir I q) (fun I q x z => tbl_errDir_update I q x z) tbl_errDir_dom

theorem tbl_dtil_sub_dom : Dom (ι := fun I : Inst.{u} κ => TblIx I)
    (fun I q x => (I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2.1.1 q.2.1.2 - I.cv.delTable x q.2.1.1 q.2.1.2)
      / √((q.1.h : ℝ) / I.b)) (-1 / 2) := by
  have hQ := (CondsAux.Qs_pt_dom (κ := κ)).reindex
    (fun I (q : TblIx I) => (q.2.1.1, (∅ : Finset (Pt κ.K I.b))))
  have hq := (CondsAux.q1_pt_dom (κ := κ)).reindex
    (fun I (q : TblIx I) => ((q.2.1.1, (∅ : Finset (Pt κ.K I.b))), q.2.1.2))
  have hn := Dom.grp_sqrtn_dom (κ := κ) (ι := fun I : Inst.{u} κ => TblIx I)
  have t1 := (hQ.mul tbl_read_errDir_dom).cexp (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)
  have t2 := (hQ.mul ((hq.pow 2).mul hn)).cexp
    (show (0 : ℝ) + (((2 : ℕ) : ℝ) * (-1 / 2) + 1 / 2) = -1 / 2 by norm_num)
  refine (t1.add t2).mono fun I q x => ?_
  have hs := q.1.tbl_sqrt_ratio_pos
  have hQ0 := I.Qs_nonneg x q.2.1.1.1 ∅ (x q.2.1.1)
  refine le_trans ?_ (le_abs_self _)
  rw [abs_div, abs_of_pos hs, div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (tbl_read_err I x q.1.w q.1.all q.1.a q.2.1.1 q.2.1.2 q.2.2.1)
    (inv_nonneg.2 hs.le)).trans ?_
  rw [add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold tbl_errDir
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hs.le)]
    ring
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hQ0
    exact mul_le_mul_of_nonneg_left q.1.tbl_inv_sqrt_ratio_le (sq_nonneg _)

theorem tbl_dtil_dom : Dom (ι := fun I : Inst.{u} κ => TblIx I)
    (fun I q x => I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2.1.1 q.2.1.2) (-1 / 2) := by
  have hd := (tbl_delTable_dom (κ := κ)).reindex (fun I (q : TblIx I) => (q.2.1.1, q.2.1.2))
  have h1 : Dom (ι := fun I : Inst.{u} κ => TblIx I)
      (fun I q x => I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2.1.1 q.2.1.2
        - I.cv.delTable x q.2.1.1 q.2.1.2) (-1 / 2) := by
    refine (tbl_dtil_sub_dom (κ := κ)).mono fun I q x => ?_
    have hs := q.1.tbl_sqrt_ratio_pos
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
    exact mul_le_of_le_one_right (abs_nonneg _) q.1.tbl_sqrt_ratio_le_one
  refine (h1.add hd).mono fun I q x => le_of_eq ?_
  rw [sub_add_cancel]

end CVNet
