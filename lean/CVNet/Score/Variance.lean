import CVNet.Score.RiskOrders
import CVNet.Score.SampleLaw
/-! # The variance condition of the stability interface -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

theorem npow_split (I : Inst.{u} κ) (ε : ℝ) (m : ℤ) : I.n ^ (ε + (m : ℝ)) = I.n ^ ε * I.n ^ m := by
  have hn : 0 < I.n := zero_lt_one.trans_le (one_le_n I)
  rw [Real.rpow_add hn, Real.rpow_intCast]

theorem cond_var' (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (k : Fin κ.K),
    ∑ r ∈ univ.filter (fun r : Pt κ.K I.b => r.1 ≠ k),
      ∫ x, (I.cv.condVar I.P x k ∅ - I.cv.condVar I.P x k {r}) ^ 2 ∂I.law ≤ C * I.n ^ ε / I.n := by
  obtain ⟨Kv, hKv, h⟩ := condVar_grp1_dom (κ := κ)
  have hKv' := hKv.reindex (ι' := fun I : Inst.{u} κ => Fin κ.K) (fun I k => (k, ∅))
  have hd : Dom (ι := fun I : Inst.{u} κ => Fin κ.K)
      (fun I k x => √(∑ r : Pt κ.K I.b, del r (I.cv.condVar I.P x k) ∅ ^ 2)) (-1 / 2) := by
    refine Dom.mono (ι := fun I : Inst.{u} κ => Fin κ.K) hKv' fun I k x => ?_
    have h1 := (h I k ∅ x).1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h1]
    exact sqrt_sum_sq_le_of_dual univ _ h1 ((h I k ∅ x).2 _)
  obtain ⟨C, hC, hle⟩ := moment_sum (ι := fun I : Inst.{u} κ => Fin κ.K)
    (F := fun I : Inst.{u} κ => Pt κ.K I.b)
    (fun I k r x => del r (I.cv.condVar I.P x k) ∅)
    (fun I k r => by
      have h := (I.am_condVar k ∅).add ((I.am_condVar k (insert r ∅)).const_mul (-1))
      have e : (fun x => del r (I.cv.condVar I.P x k) ∅)
          = fun x => I.cv.condVar I.P x k ∅ + (-1) * I.cv.condVar I.P x k (insert r ∅) := by
        funext x; simp only [del]; ring
      rw [e]; exact h) hd hε
  refine ⟨C, fun I k => ?_⟩
  have h1 := hle I k
  have hn : 0 < I.n := zero_lt_one.trans_le (one_le_n I)
  have e2 : C * I.n ^ (ε + 2 * (-1 / 2)) = C * I.n ^ ε / I.n := by
    have : ε + 2 * (-1 / 2) = ε + ((-1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, npow_split, zpow_neg_one, mul_div_assoc, div_eq_mul_inv]
  rw [e2] at h1
  refine le_trans ?_ h1
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ univ)
    fun r _ _ => integral_nonneg fun x => sq_nonneg _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun r _ => ?_
  rfl

end CVNet
