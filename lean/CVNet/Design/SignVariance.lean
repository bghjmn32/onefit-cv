import CVNet.Design.SignMoments
/-! # Variance of the quadratic form in the signs -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem dsg_sign_quad (A : Finset (Pt K b)) (B : Pt K b → Pt K b → ℝ) :
    signMean (fun e => (∑ p ∈ A.offDiag, (sg (e p.1) * sg (e p.2)) * B p.1 p.2) ^ 2)
      = ∑ p ∈ A.offDiag, (B p.1 p.2 ^ 2 + B p.1 p.2 * B p.2 p.1) := by
  have hexp : ∀ e : Pt K b → Bool, (∑ p ∈ A.offDiag, (sg (e p.1) * sg (e p.2)) * B p.1 p.2) ^ 2
      = ∑ p ∈ A.offDiag, ∑ q ∈ A.offDiag, (B p.1 p.2 * B q.1 q.2) *
          ((sg (e p.1) * sg (e p.2)) * (sg (e q.1) * sg (e q.2))) := by
    intro e
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [dsg_signMean_congr hexp, dsg_signMean_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [dsg_signMean_sum]
  have hp' := mem_offDiag.1 hp
  have hsw : p.swap ∈ A.offDiag := mem_offDiag.2 ⟨hp'.2.1, hp'.1, hp'.2.2.symm⟩
  calc ∑ q ∈ A.offDiag, signMean (fun e => (B p.1 p.2 * B q.1 q.2) *
          ((sg (e p.1) * sg (e p.2)) * (sg (e q.1) * sg (e q.2))))
      = ∑ q ∈ A.offDiag, ((if q = p then B p.1 p.2 * B q.1 q.2 else 0)
          + (if q = p.swap then B p.1 p.2 * B q.1 q.2 else 0)) := by
        refine sum_congr rfl fun q hq => ?_
        rw [dsg_signMean_const_mul, dsg_signMean_sg4 p q hp'.2.2 (mem_offDiag.1 hq).2.2]
        rw [mul_add, mul_ite, mul_ite, mul_one, mul_zero]
    _ = B p.1 p.2 ^ 2 + B p.1 p.2 * B p.2 p.1 := by
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left hp, ite_eq_left hsw, sq]
        rfl

theorem dsg_sign_quad_le (A : Finset (Pt K b)) (B : Pt K b → Pt K b → ℝ) :
    signMean (fun e => (∑ p ∈ A.offDiag, (sg (e p.1) * sg (e p.2)) * B p.1 p.2) ^ 2)
      ≤ 2 * ∑ p ∈ A.offDiag, B p.1 p.2 ^ 2 := by
  rw [dsg_sign_quad]
  have hsw : ∑ p ∈ A.offDiag, B p.2 p.1 ^ 2 = ∑ p ∈ A.offDiag, B p.1 p.2 ^ 2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      have hp' := mem_offDiag.1 hp
      exact mem_offDiag.2 ⟨hp'.2.1, hp'.1, hp'.2.2.symm⟩
    · intro p hp
      have hp' := mem_offDiag.1 hp
      exact mem_offDiag.2 ⟨hp'.2.1, hp'.1, hp'.2.2.symm⟩
  calc ∑ p ∈ A.offDiag, (B p.1 p.2 ^ 2 + B p.1 p.2 * B p.2 p.1)
      ≤ ∑ p ∈ A.offDiag, (3 / 2 * B p.1 p.2 ^ 2 + 1 / 2 * B p.2 p.1 ^ 2) := by
        refine sum_le_sum fun p _ => ?_
        nlinarith [sq_nonneg (B p.1 p.2 - B p.2 p.1)]
    _ = 2 * ∑ p ∈ A.offDiag, B p.1 p.2 ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsw]
        ring

theorem dsg_sign_expand (A : Finset (Pt K b)) (M : Pt K b → Pt K b → ℝ) (e : Pt K b → Bool) :
    (∑ i ∈ A, (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i)) - ∑ i ∈ A, ∑ j ∈ A, M i j * M j i
      = ∑ p ∈ A.offDiag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ A, M i p.1 * M p.2 i := by
  have h1 : ∑ i ∈ A, (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i)
      = ∑ p ∈ A ×ˢ A, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ A, M i p.1 * M p.2 i := by
    calc ∑ i ∈ A, (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i)
        = ∑ i ∈ A, ∑ p ∈ A ×ˢ A, (sg (e p.1) * sg (e p.2)) * (M i p.1 * M p.2 i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul_sum, sum_product]
          exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ => by rw [mul_sum]
  have h2 : ∑ p ∈ A.diag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ A, M i p.1 * M p.2 i
      = ∑ i ∈ A, ∑ j ∈ A, M i j * M j i := by
    rw [sum_diag, sum_comm]
    exact sum_congr rfl fun j _ => by rw [dsg_sg_mul_self, one_mul]
  rw [h1, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag A), h2]
  ring

theorem dsg_sign_var (A : Finset (Pt K b)) (M : Pt K b → Pt K b → ℝ) :
    signMean (fun e => ((∑ i ∈ A, (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i))
        - ∑ i ∈ A, ∑ j ∈ A, M i j * M j i) ^ 2)
      ≤ 2 * ∑ j ∈ A, ∑ j' ∈ A, (∑ i ∈ A, M j i * M i j') ^ 2 := by
  rw [dsg_signMean_congr fun e => by rw [dsg_sign_expand A M e]]
  refine (dsg_sign_quad_le A fun j j' => ∑ i ∈ A, M i j * M j' i).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ p ∈ A.offDiag, (∑ i ∈ A, M i p.1 * M p.2 i) ^ 2
      ≤ ∑ p ∈ A ×ˢ A, (∑ i ∈ A, M i p.1 * M p.2 i) ^ 2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => sq_nonneg _
        intro p hp
        have hp' := mem_offDiag.1 hp
        exact mem_product.2 ⟨hp'.1, hp'.2.1⟩
    _ = ∑ j ∈ A, ∑ j' ∈ A, (∑ i ∈ A, M j i * M i j') ^ 2 := by
        rw [sum_product, sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by
          congr 1
          exact sum_congr rfl fun i _ => mul_comm _ _

end CVNet
