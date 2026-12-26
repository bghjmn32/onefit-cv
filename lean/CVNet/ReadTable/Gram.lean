import CVNet.ReadTable.PairError
/-! # Gram bounds on the side of the readouts -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

theorem tbl_dtil_max : ∃ m : (I : Inst.{u} κ) → SrcIx I × Pt κ.K I.b → I.Ω → ℝ, Dom m (-1 / 2) ∧
    (∀ I q x, 0 ≤ m I q x) ∧
      ∀ (I : Inst.{u} κ) (q : SrcIx I) (i j : Pt κ.K I.b) (x : I.Ω), i.1 ≠ j.1 → j ∈ srcPts q.a →
        |I.S.dtil κ.T q.w q.all x q.a i j| ≤ m I (q, i) x := by
  classical
  have h : Dom (ι := fun I : Inst.{u} κ => (SrcIx I × Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => if q.1.2.1 ≠ q.2.1 ∧ q.2 ∈ srcPts q.1.1.a then
        I.S.dtil κ.T q.1.1.w q.1.1.all x q.1.1.a q.1.2 q.2 else 0) (-1 / 2) := by
    refine CondsAux.dom_of_cases (tbl_dtil_dom (κ := κ)) ?_
    rintro I ⟨⟨q, i⟩, j⟩
    by_cases hc : i.1 ≠ j.1 ∧ j ∈ srcPts q.a
    · right
      refine ⟨⟨q, ⟨(i, j), hc⟩⟩, fun x => ?_⟩
      simp only [ite_eq_left hc]
      exact le_rfl
    · left
      intro x
      simp only [ite_eq_right hc]
  obtain ⟨m, hm, h0, hle⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => CondsAux.card_le_one I)
    (X := fun I (q : SrcIx I × Pt κ.K I.b) (j : Pt κ.K I.b) x =>
      if q.2.1 ≠ j.1 ∧ j ∈ srcPts q.1.a then I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2 j else 0) h
  refine ⟨m, hm, h0, fun I q i j x hij hj => ?_⟩
  have h1 := hle I (q, i) j x
  simp only [ite_eq_left (show i.1 ≠ j.1 ∧ j ∈ srcPts q.a from ⟨hij, hj⟩)] at h1
  exact h1

/-- Index: a design, a fold pair `k ≠ l`, and two distinct test points `i ≠ i'` of fold `k`. -/
abbrev TblGr (I : Inst.{u} κ) : Type :=
  SrcIx I × {p : (Fin κ.K × Fin κ.K) × (Fin I.b × Fin I.b) // p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2}

/-- `ϑ = h^{-1/2} ∑_{j ∈ a l} d̃((k,i'),(l,j)) • tan_{(l,j)}`; the sources of one fold `l` share
the same removed set. -/
noncomputable def tbl_grDir (I : Inst.{u} κ) (q : TblGr I) (x : I.Ω) : I.Θ :=
  (√(q.1.h : ℝ))⁻¹ • ∑ j ∈ q.1.a q.2.1.1.2,
    I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.2) (q.2.1.1.2, j)
      • (I.S.tan q.1.w x q.2.1.1.1 (remSet q.1.all q.1.a q.2.1.1.2) (q.2.1.1.2, j) κ.T).1

theorem tbl_measurable_grDir (I : Inst.{u} κ) (q : TblGr I) : Measurable (tbl_grDir I q) := by
  have h1 : Measurable fun x : I.Ω => ∑ j ∈ q.1.a q.2.1.1.2,
      I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.2) (q.2.1.1.2, j)
        • (I.S.tan q.1.w x q.2.1.1.1 (remSet q.1.all q.1.a q.2.1.1.2) (q.2.1.1.2, j) κ.T).1 := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact (tbl_measurable_dtil I q.1.w q.1.all q.1.a _ _).smul (measurable_tan I q.1.w _ _ _ κ.T).fst
  have h2 := h1.const_smul ((√(q.1.h : ℝ))⁻¹)
  exact h2

theorem tbl_grDir_update (I : Inst.{u} κ) (q : TblGr I) (x : I.Ω) (z : I.Z) :
    tbl_grDir I q (Function.update x (q.2.1.1.1, q.2.1.2.1) z) = tbl_grDir I q x := by
  unfold tbl_grDir
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tbl_dtil_update I q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.2) (q.2.1.1.2, j)
      (q.2.1.1.1, q.2.1.2.1) rfl (fun e => q.2.2.2 (congrArg Prod.snd e)) z,
    tan_update I q.1.w x q.2.1.1.1 _ (q.2.1.1.2, j) κ.T (Ne.symm q.2.2.1) (q.2.1.1.1, q.2.1.2.1) rfl z]

theorem tbl_grDir_dom : Dom (ι := fun I : Inst.{u} κ => TblGr I)
    (fun I q x => ‖tbl_grDir I q x‖) (-1) := by
  classical
  obtain ⟨m, hm, hm0, hmle⟩ := tbl_dtil_max (κ := κ)
  obtain ⟨Tg, hT, hTg⟩ := tan_grp_dom (κ := κ) κ.T le_rfl
  have hm' := hm.reindex (fun I (q : TblGr I) => (q.1, (q.2.1.1.1, q.2.1.2.2)))
  have hT' := hT.reindex (fun I (q : TblGr I) =>
    (q.2.1.1.1, remSet q.1.all q.1.a q.2.1.1.2, (⟨q.1.w, q.1.tbl_abs_w_le⟩ : {w : ℝ // |w| ≤ 3})))
  refine ((hT'.mul hm').cexp (show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num)).of_le
    (fun _ _ _ => norm_nonneg _) fun I q x => ?_
  obtain ⟨q, ⟨⟨⟨k, l⟩, i, i'⟩, hkl, hii⟩⟩ := q
  simp only at hkl hii
  have hh := q.tbl_h_pos
  have hs : 0 < √(q.h : ℝ) := Real.sqrt_pos.2 hh
  set c : Pt κ.K I.b → ℝ := fun p =>
    if p.1 = l ∧ p.2 ∈ q.a l then I.S.dtil κ.T q.w q.all x q.a (k, i') p else 0 with hc
  have hck : ∀ j : Pt κ.K I.b, j.1 = k → c j = 0 := fun j hj => by
    simp only [hc]
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    exact hkl (hj.symm.trans h1)
  obtain ⟨hT0, hTc⟩ := hTg I (k, remSet q.all q.a l, ⟨q.w, q.tbl_abs_w_le⟩) x
  have h1 := hTc c hck
  have e1 : ∑ j ∈ q.a l, I.S.dtil κ.T q.w q.all x q.a (k, i') (l, j)
        • (I.S.tan q.w x k (remSet q.all q.a l) (l, j) κ.T).1
      = (∑ j, c j • I.S.tan q.w x k (remSet q.all q.a l) j κ.T).1 := by
    have h2 := tbl_sum_src l (q.a l) (fun p : Pt κ.K I.b =>
      I.S.dtil κ.T q.w q.all x q.a (k, i') p • I.S.tan q.w x k (remSet q.all q.a l) p κ.T)
    have h3 : ∑ j, c j • I.S.tan q.w x k (remSet q.all q.a l) j κ.T
        = ∑ j ∈ q.a l, I.S.dtil κ.T q.w q.all x q.a (k, i') (l, j)
          • I.S.tan q.w x k (remSet q.all q.a l) (l, j) κ.T := by
      rw [← h2]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hc]
      split_ifs
      · rfl
      · rw [zero_smul]
    rw [h3, Prod.fst_sum]
    rfl
  have e2 : √(∑ j, c j ^ 2) ≤ √(q.h : ℝ) * m I (q, (k, i')) x := by
    have h2 := tbl_sum_src l (q.a l) (fun p : Pt κ.K I.b =>
      I.S.dtil κ.T q.w q.all x q.a (k, i') p ^ 2)
    have h3 : ∑ j, c j ^ 2 = ∑ j ∈ q.a l, I.S.dtil κ.T q.w q.all x q.a (k, i') (l, j) ^ 2 := by
      rw [← h2]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hc]
      split_ifs
      · rfl
      · exact zero_pow two_ne_zero
    rw [h3]
    refine ScoreAux.sqrt_sum_sq_le_card (q.a l) _ (hm0 I (q, (k, i')) x) (by rw [q.card_a l]) fun j hj => ?_
    exact hmle I q (k, i') (l, j) x hkl (tbl_mem_srcPts.2 hj)
  have e3 : ‖∑ j ∈ q.a l, I.S.dtil κ.T q.w q.all x q.a (k, i') (l, j)
        • (I.S.tan q.w x k (remSet q.all q.a l) (l, j) κ.T).1‖
      ≤ Tg I (k, remSet q.all q.a l, ⟨q.w, q.tbl_abs_w_le⟩) x * (√(q.h : ℝ) * m I (q, (k, i')) x) := by
    rw [e1]
    exact (norm_fst_le _).trans (h1.trans (mul_le_mul_of_nonneg_left e2 hT0))
  change ‖(√(q.h : ℝ))⁻¹ • ∑ j ∈ q.a l, I.S.dtil κ.T q.w q.all x q.a (k, i') (l, j)
        • (I.S.tan q.w x k (remSet q.all q.a l) (l, j) κ.T).1‖
      ≤ Tg I (k, remSet q.all q.a l, ⟨q.w, q.tbl_abs_w_le⟩) x * m I (q, (k, i')) x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hs.le)]
  calc _ ≤ (√(q.h : ℝ))⁻¹ * (Tg I (k, remSet q.all q.a l, ⟨q.w, q.tbl_abs_w_le⟩) x
        * (√(q.h : ℝ) * m I (q, (k, i')) x)) := mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 hs.le)
    _ = _ := by field_simp

theorem tbl_gram_eq (I : Inst.{u} κ) (q : TblGr I) (x : I.Ω) :
    (∑ j ∈ q.1.a q.2.1.1.2,
        I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.1) (q.2.1.1.2, j)
          * I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.2) (q.2.1.1.2, j)) / √(q.1.h : ℝ)
      = fderiv ℝ (I.S.score (x (q.2.1.1.1, q.2.1.2.1)))
          (I.S.read (x (q.2.1.1.1, q.2.1.2.1)) (I.θ x q.2.1.1.1 κ.T ∅))
          (I.S.read (x (q.2.1.1.1, q.2.1.2.1)) (tbl_grDir I q x)) := by
  unfold tbl_grDir
  rw [map_smul, map_smul, map_sum, map_sum, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  congr 1
  unfold GDSpec.dtil
  rw [ite_eq_right (show (q.2.1.1.1, q.2.1.2.1).1 ≠ (q.2.1.1.2, j).1 from q.2.2.1)]
  rfl

theorem tbl_gram_dom : Dom (ι := fun I : Inst.{u} κ => TblGr I)
    (fun I q x => (∑ j ∈ q.1.a q.2.1.1.2,
        I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.1) (q.2.1.1.2, j)
          * I.S.dtil κ.T q.1.w q.1.all x q.1.a (q.2.1.1.1, q.2.1.2.2) (q.2.1.1.2, j)) / √(q.1.h : ℝ)) (-1) := by
  have hR := Dom.indep_one (ι := fun I : Inst.{u} κ => TblGr I)
    (fun I q => (q.2.1.1.1, q.2.1.2.1)) (fun I q x => tbl_grDir I q x)
    (fun I q => tbl_measurable_grDir I q) (fun I q x z => tbl_grDir_update I q x z) tbl_grDir_dom
  have hQ := (CondsAux.Qs_pt_dom (κ := κ)).reindex
    (fun I (q : TblGr I) => ((q.2.1.1.1, q.2.1.2.1), (∅ : Finset (Pt κ.K I.b))))
  refine ((hQ.mul hR).cexp (show (0 : ℝ) + -1 = -1 by norm_num)).mono fun I q x => ?_
  rw [tbl_gram_eq I q x, ← Real.norm_eq_abs]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (le_abs_self _)
  exact mul_le_mul_of_nonneg_right
    (I.score_norms x q.2.1.1.1 ∅ (x (q.2.1.1.1, q.2.1.2.1))).1 (norm_nonneg _)

end CVNet
