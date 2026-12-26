import EchoFit.Facts
/-! # Removing a set of points moves the losses by at most twice `ℓ` times the root of its size -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

namespace BlkB

/-- Induction on the number of points still to be removed, averaging over the point removed first. -/
theorem move_aux {b m : ℕ} {A₀ ℓ : ℝ} {Φ : Finset (Fin b) → Fin b → ℝ} (T : Tame Φ A₀ ℓ m) (G : Finset (Fin b))
    (hG : G.card ≤ m) : ∀ (k : ℕ) (B : Finset (Fin b)), B ⊆ G → (G \ B).card = k →
      ∑ i, (Φ B i - Φ G i) ^ 2 ≤ 4 * ℓ ^ 2 * k := by
  intro k
  induction k with
  | zero =>
    intro B hB hk
    have h1 : G = B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)) hB
    simp [h1]
  | succ n ih =>
    intro B hB hk
    have hBm : B.card ≤ m := (Finset.card_le_card hB).trans hG
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨P, hPd⟩ : ∃ P : Fin b → ℝ, ∀ i, P i = ∑ u ∈ G \ B, d1 Φ B u i := ⟨_, fun _ => rfl⟩
    obtain ⟨R, hRd⟩ : ∃ R : Fin b → ℝ, ∀ i, R i = ∑ u ∈ G \ B, (Φ (insert u B) i - Φ G i) := ⟨_, fun _ => rfl⟩
    have hF : ∀ i, ((n : ℝ) + 1) * (Φ B i - Φ G i) = P i + R i := by
      intro i
      rw [hPd, hRd, ← Finset.sum_add_distrib]
      have h1 : ∀ u ∈ G \ B, d1 Φ B u i + (Φ (insert u B) i - Φ G i) = Φ B i - Φ G i := fun u _ => by unfold d1; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hk, nsmul_eq_mul]; push_cast; ring
    have hP : ∑ i, P i ^ 2 ≤ ℓ ^ 2 * (n + 1) := by
      have h1 := T.first B hBm (fun u => if u ∈ G \ B then 1 else 0)
      have h2 : ∑ j, (if j ∈ G \ B then (1 : ℝ) else 0) ^ 2 = n + 1 := by
        have h3 : ∀ j, (if j ∈ G \ B then (1 : ℝ) else 0) ^ 2 = if j ∈ G \ B then 1 else 0 := fun j => by split <;> norm_num
        simp only [h3]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hk, nsmul_eq_mul]; push_cast; ring
      rw [h2] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, hPd]
    have hR : ∑ i, R i ^ 2 ≤ (n + 1) * ((n + 1) * (4 * ℓ ^ 2 * n)) := by
      have h1 : ∀ i, R i ^ 2 ≤ (n + 1) * ∑ u ∈ G \ B, (Φ (insert u B) i - Φ G i) ^ 2 := by
        intro i
        have h2 := sq_sum_le_card_mul_sum_sq (s := G \ B) (f := fun u => Φ (insert u B) i - Φ G i)
        rw [hk] at h2; push_cast at h2; rw [hRd]; exact h2
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : ∀ u ∈ G \ B, ∑ i, (Φ (insert u B) i - Φ G i) ^ 2 ≤ 4 * ℓ ^ 2 * n := by
        intro u hu
        refine ih (insert u B) (Finset.insert_subset (Finset.mem_sdiff.mp hu).1 hB) ?_
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hu, hk, Nat.add_sub_cancel]
      refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
      rw [Finset.sum_const, hk, nsmul_eq_mul]; push_cast; ring
    have hpt : ∀ i, 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) * (Φ B i - Φ G i)) ^ 2
        ≤ 2 * ((n : ℝ) + 1) * (1 + 2 * (n + 1)) * P i ^ 2 + (2 * (n + 1) + 1) * R i ^ 2 := by
      intro i; rw [hF i]
      linarith [sq_nonneg (2 * ((n : ℝ) + 1) * P i - R i),
        show (2 * ((n : ℝ) + 1) * P i - R i) ^ 2 = 2 * ((n : ℝ) + 1) * (1 + 2 * (n + 1)) * P i ^ 2
          + (2 * (n + 1) + 1) * R i ^ 2 - 2 * ((n : ℝ) + 1) * (P i + R i) ^ 2 by ring]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin b))) => hpt i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    simp only [mul_pow] at hsum
    rw [← Finset.mul_sum] at hsum
    have h3 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) * (1 + 2 * (n + 1)))
    have h4 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) + 1)
    have h5 : 0 < 2 * ((n : ℝ) + 1) ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    push_cast
    have h6 : 0 ≤ ((n : ℝ) + 1) ^ 2 * ℓ ^ 2 := by positivity
    calc 2 * ((n : ℝ) + 1) ^ 3 * ∑ i, (Φ B i - Φ G i) ^ 2
        = 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * ∑ i, (Φ B i - Φ G i) ^ 2) := by ring
      _ ≤ 2 * ((n : ℝ) + 1) * (1 + 2 * (n + 1)) * (ℓ ^ 2 * (n + 1))
          + (2 * ((n : ℝ) + 1) + 1) * ((n + 1) * ((n + 1) * (4 * ℓ ^ 2 * n))) := by linarith
      _ = 2 * ((n : ℝ) + 1) ^ 3 * (4 * ℓ ^ 2 * (n + 1)) - 2 * (((n : ℝ) + 1) ^ 2 * ℓ ^ 2) := by ring
      _ ≤ _ := by linarith

end BlkB

/-- Removing a set of `|G|` points moves the losses by at most `2 ℓ √|G|` in Euclidean norm. -/
theorem blockMove : BlockMove := by
  intro b m A₀ ℓ _ Φ T G hG
  exact BlkB.move_aux T G hG G.card ∅ (Finset.empty_subset G) (by rw [Finset.sdiff_empty])

end EchoFit
