import CVNet.Conds.Directions
import CVNet.Conds.GroupedFirst
/-! # Four further conditions of the stability interface -/

open MeasureTheory Finset

namespace CVNet
namespace CondsAux
universe u v w
variable {κ : Const}

theorem one_aux {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (p j : Pt κ.K I.b)
    (B : Finset (Pt κ.K I.b)),
      ∫ x, (I.cv.dJ I.P x p j B) ^ 4 ∂I.law ≤ C * I.n ^ ε / I.n ^ 2 := by
  obtain ⟨C, _, hC⟩ := (dJ_dom (κ := κ)).moment 4 hε
  refine ⟨C, fun I p j B => ?_⟩
  have h := hC I (p, j, B)
  simp only [Even.pow_abs (by decide : Even 4)] at h
  rw [rpow_split I ε (-1 / 2) 4 2 (by norm_num), ← mul_div_assoc] at h
  exact h

theorem two_aux {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (p r j : Pt κ.K I.b), r ≠ j →
      ∫ x, (I.cv.ddJ I.P x p r j ∅) ^ 4 ∂I.law ≤ C * I.n ^ ε / I.n ^ 4 := by
  obtain ⟨C, _, hC⟩ := (ddJ_dom (κ := κ)).moment 4 hε
  refine ⟨C, fun I p r j hrj => ?_⟩
  have h := hC I ((p, ∅), (r, j))
  simp only [ite_eq_right hrj, Even.pow_abs (by decide : Even 4)] at h
  rw [rpow_split I ε (-1) 4 4 (by norm_num), ← mul_div_assoc] at h
  exact h

theorem grp7_aux {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (j : Pt κ.K I.b),
      ∫ x, (∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1),
        I.cv.J I.P x i {j} * I.cv.dJ I.P x j i ∅) ^ 2 ∂I.law ≤ C * I.n ^ ε := by
  have h := grp1_J_dom (κ := κ) (ι := fun I : Inst.{u} κ => Pt κ.K I.b) (fun _ j => j)
    (fun _ _ => ∅) (fun I j x r => dirJ I j x r) (fun I j r => meas_dirJ I j r)
    (fun I j x z r => dirJ_update I j x z r) (Dom.const (2 * κ.M))
    (fun I j x r => abs_dirJ_le I j x r)
  obtain ⟨C, _, hC⟩ := h.moment 2 hε
  refine ⟨C, fun I j => ?_⟩
  have h2 := hC I j
  simp only [sq_abs, mul_zero, add_zero] at h2
  refine le_trans (le_of_eq ?_) h2
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine congrArg (· ^ 2) ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dirJ, ite_mul, zero_mul, dJ_eq_del]

/-- The direction in the `τ³` term: `c'_i = J_i^{\{j\}} - J_i^{\{j, j'\}}` for `i`, `j` in
different folds and `i ≠ j'`, zero otherwise. -/
noncomputable def dirD (I : Inst.{u} κ) (q : Pt κ.K I.b × Pt κ.K I.b) (x : I.Ω) (i : Pt κ.K I.b) : ℝ :=
  if i.1 ≠ q.1.1 ∧ i ≠ q.2 then I.cv.J I.P x i {q.1} - I.cv.J I.P x i {q.1, q.2} else 0

theorem grp6_aux {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (j j' : Pt κ.K I.b),
      ∫ x, (∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1 ∧ i ≠ j'),
        (I.cv.J I.P x i {j} - I.cv.J I.P x i {j, j'}) * I.cv.dJ I.P x j i {j'}) ^ 2 ∂I.law
        ≤ C * I.n ^ ε / I.n := by
  obtain ⟨m, hm, hm0, hm'⟩ := Dom.exists_max (κ := κ) (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => card_le_one I)
    (X := fun I (q : Pt κ.K I.b × Pt κ.K I.b) i x => I.cv.dJ I.P x i q.2 {q.1})
    ((dJ_dom (κ := κ)).reindex
      (fun I (q : (Pt κ.K I.b × Pt κ.K I.b) × Pt κ.K I.b) => (q.2, q.1.2, {q.1.1})))
  have h := grp1_J_dom (κ := κ) (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b)
    (fun _ q => q.1) (fun _ q => {q.2}) (fun I q x r => dirD I q x r) ?_ ?_ hm ?_
  · obtain ⟨C, _, hC⟩ := h.moment 2 hε
    refine ⟨C, fun I j j' => ?_⟩
    have h2 := hC I (j, j')
    simp only [sq_abs] at h2
    rw [rpow_split I ε (-1 / 2) 2 1 (by norm_num), pow_one, ← mul_div_assoc] at h2
    refine le_trans (le_of_eq ?_) h2
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine congrArg (· ^ 2) ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dirD, ite_mul, zero_mul, dJ_eq_del]
  · rintro I ⟨j, j'⟩ i
    by_cases hi : i.1 ≠ j.1 ∧ i ≠ j'
    · simp only [dirD, ite_eq_left hi]; exact (meas_J I i {j}).sub (meas_J I i {j, j'})
    · simp only [dirD, ite_eq_right hi]; exact measurable_const
  · rintro I ⟨j, j'⟩ x z i
    by_cases hi : i.1 ≠ j.1 ∧ i ≠ j'
    · have hne : j ≠ i := fun e => hi.1 (congrArg Prod.fst e.symm)
      simp only [dirD, ite_eq_left hi]
      rw [J_update I x i {j} j hne (Or.inr (Finset.mem_singleton_self j)) z,
        J_update I x i {j, j'} j hne (Or.inr (Finset.mem_insert_self j {j'})) z]
    · simp only [dirD, ite_eq_right hi]
  · rintro I ⟨j, j'⟩ x i
    by_cases hi : i.1 ≠ j.1 ∧ i ≠ j'
    · simp only [dirD, ite_eq_left hi]
      rw [Finset.pair_comm j j']
      exact hm' I (j, j') i x
    · simp only [dirD, ite_eq_right hi, abs_zero]
      exact hm0 I (j, j') x

end CondsAux
end CVNet
