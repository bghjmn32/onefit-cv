import CVNet.Conds.Directions
import CVNet.Conds.GroupedSecond
/-! # The remaining condition of the stability interface -/

open MeasureTheory Finset

namespace CVNet
namespace CondsAux
universe u v w
variable {κ : Const}

theorem grp5_aux {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (j : Pt κ.K I.b),
    ∑ j' ∈ univ.filter (fun j' : Pt κ.K I.b => j'.1 ≠ j.1),
      ∫ x, (∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1 ∧ i ≠ j'),
        I.cv.J I.P x i {j} * I.cv.ddJ I.P x j i j' ∅) ^ 2 ∂I.law ≤ C * I.n ^ ε := by
  have h := grp2_J_dom (κ := κ) (ι := fun I : Inst.{u} κ => Pt κ.K I.b) (fun _ j => j)
    (fun _ _ => ∅) (fun I j x r => dirJ I j x r) (fun I j r => meas_dirJ I j r)
    (fun I j x z r => dirJ_update I j x z r) (Dom.const (2 * κ.M))
    (fun I j x r => abs_dirJ_le I j x r)
  obtain ⟨C, _, hC⟩ := h.moment 2 hε
  refine ⟨C, fun I j => ?_⟩
  have h2 := hC I j
  simp only [mul_zero, add_zero, sq_abs] at h2
  set G : Pt κ.K I.b → I.Ω → ℝ := fun j' x =>
    ∑ r ∈ univ.erase j', dirJ I j x r * del r (del j' (I.cv.J I.P x j)) ∅ with hG
  have e1 : ∀ j' x, ∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1 ∧ i ≠ j'),
      I.cv.J I.P x i {j} * I.cv.ddJ I.P x j i j' ∅ = G j' x := by
    intro j' x
    simp only [hG]
    rw [← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i.1 = j.1 <;> by_cases h3 : i = j' <;> simp [dirJ, h1, h3, ddJ_eq_del]
  have hmeas : ∀ j', Measurable (G j') := fun j' =>
    Finset.measurable_fun_sum _ fun r _ => (meas_dirJ I j r).mul
      (((meas_J I j _).sub (meas_J I j _)).sub ((meas_J I j _).sub (meas_J I j _)))
  have hbd : ∀ j' x, |G j' x| ≤ ∑ _r ∈ univ.erase j', 2 * κ.M * (8 * κ.M) := by
    intro j' x
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (abs_dirJ_le I j x r) ?_ (abs_nonneg _) (M_nonneg κ)
    have b1 := abs_le.mp (abs_J_le I x j ∅)
    have b2 := abs_le.mp (abs_J_le I x j (insert j' ∅))
    have b3 := abs_le.mp (abs_J_le I x j (insert r ∅))
    have b4 := abs_le.mp (abs_J_le I x j (insert j' (insert r ∅)))
    have e : del r (del j' (I.cv.J I.P x j)) ∅ = I.cv.J I.P x j ∅ - I.cv.J I.P x j (insert j' ∅)
        - (I.cv.J I.P x j (insert r ∅) - I.cv.J I.P x j (insert j' (insert r ∅))) := rfl
    rw [e, abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  have hint : ∀ j', Integrable (fun x => G j' x ^ 2) I.law := fun j' =>
    Integrable.of_bound ((hmeas j').pow_const 2).aestronglyMeasurable
      ((∑ _r ∈ univ.erase j', 2 * κ.M * (8 * κ.M)) ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd j' x) 2)
  calc ∑ j' ∈ univ.filter (fun j' : Pt κ.K I.b => j'.1 ≠ j.1),
        ∫ x, (∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1 ∧ i ≠ j'),
          I.cv.J I.P x i {j} * I.cv.ddJ I.P x j i j' ∅) ^ 2 ∂I.law
      = ∑ j' ∈ univ.filter (fun j' : Pt κ.K I.b => j'.1 ≠ j.1), ∫ x, G j' x ^ 2 ∂I.law := by
        simp only [e1]
    _ ≤ ∑ j', ∫ x, G j' x ^ 2 ∂I.law :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j' _ _ =>
          integral_nonneg fun x => sq_nonneg _
    _ = ∫ x, ∑ j', G j' x ^ 2 ∂I.law := (integral_finsetSum _ fun j' _ => hint j').symm
    _ = ∫ x, √(∑ j', G j' x ^ 2) ^ 2 ∂I.law := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact (Real.sq_sqrt (Finset.sum_nonneg fun j' _ => sq_nonneg _)).symm
    _ ≤ C * I.n ^ ε := h2

end CondsAux
end CVNet
