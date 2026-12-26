import CVNet.Base
/-! # Algebra of deletion differences -/

open Finset

namespace CVNet

theorem card_pair_opt {K b : ℕ} (h : 1 ≤ (K : ℝ) * b) :
    (Nat.card (Pt K b × Option (Pt K b × Pt K b)) : ℝ) ≤ 2 * ((K : ℝ) * b) ^ 3 := by
  have hc : Nat.card (Pt K b × Option (Pt K b × Pt K b)) = (K * b) * ((K * b) * (K * b) + 1) := by
    simp [Nat.card_eq_fintype_card]
  rw [hc]
  push_cast
  set n : ℝ := (K : ℝ) * b
  have h1 : n ≤ n ^ 3 := by nlinarith [sq_nonneg n, mul_nonneg (by linarith : (0:ℝ) ≤ n) (by nlinarith : (0:ℝ) ≤ n ^ 2 - 1)]
  nlinarith

theorem card_offdiag {K b : ℕ} :
    (Nat.card {q : Pt K b × Pt K b // q.1 ≠ q.2} : ℝ) ≤ 1 * ((K : ℝ) * b) ^ 2 := by
  have hc : Nat.card {q : Pt K b × Pt K b // q.1 ≠ q.2} ≤ Nat.card (Pt K b × Pt K b) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hc' : Nat.card (Pt K b × Pt K b) = (K * b) * (K * b) := by
    simp [Nat.card_eq_fintype_card]
  have h1 : (Nat.card {q : Pt K b × Pt K b // q.1 ≠ q.2} : ℝ) ≤ ((K * b) * (K * b) : ℕ) := by
    exact_mod_cast hc.trans_eq hc'
  refine h1.trans (le_of_eq ?_)
  push_cast; ring

end CVNet
