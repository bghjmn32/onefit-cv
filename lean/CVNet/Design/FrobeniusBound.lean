import CVNet.Design.Frobenius
/-! # Bound for the Frobenius norm of the squared table -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem dsg_sum_comm3 {α β γ : Type*} (S : Finset α) (T : Finset β) (U : Finset γ) (F : α → β → γ → ℝ) :
    ∑ j ∈ S, ∑ j' ∈ T, ∑ k ∈ U, F j j' k = ∑ k ∈ U, ∑ j ∈ S, ∑ j' ∈ T, F j j' k := by
  calc ∑ j ∈ S, ∑ j' ∈ T, ∑ k ∈ U, F j j' k
      = ∑ j ∈ S, ∑ k ∈ U, ∑ j' ∈ T, F j j' k := sum_congr rfl fun j _ => sum_comm
    _ = _ := sum_comm

/-- Sum of squares of the Gram matrix between the readout rows of fold `k` and the source columns
of fold `l`. -/
noncomputable def dsg_G (a : Fin K → Finset (Fin b)) (M : Pt K b → Pt K b → ℝ) (k l : Fin K) : ℝ :=
  ∑ i ∈ a k, ∑ i' ∈ a k, (∑ j ∈ a l, M (k, i) (l, j) * M (k, i') (l, j)) ^ 2

theorem dsg_gram_out (a : Fin K → Finset (Fin b)) (M : Pt K b → Pt K b → ℝ) (k : Fin K) :
    ∑ i ∈ a k, ∑ i' ∈ a k, (∑ j ∈ srcPts a, M (k, i) j * M (k, i') j) ^ 2
      ≤ (K : ℝ) * ∑ l, dsg_G a M k l := by
  calc ∑ i ∈ a k, ∑ i' ∈ a k, (∑ j ∈ srcPts a, M (k, i) j * M (k, i') j) ^ 2
      ≤ ∑ i ∈ a k, ∑ i' ∈ a k, (K : ℝ) * ∑ l, (∑ j ∈ a l, M (k, i) (l, j) * M (k, i') (l, j)) ^ 2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
        rw [dsg_sum_srcPts a fun j => M (k, i) j * M (k, i') j]
        exact dsg_sq_sum_fin_le _
    _ = (K : ℝ) * ∑ l, dsg_G a M k l := by
        simp only [← mul_sum]
        rw [dsg_sum_comm3]
        rfl

theorem dsg_gram_in (a : Fin K → Finset (Fin b)) (M : Pt K b → Pt K b → ℝ) (k : Fin K) :
    ∑ i ∈ a k, ∑ i' ∈ a k, (∑ j ∈ srcPts a, M j (k, i) * M j (k, i')) ^ 2
      ≤ (K : ℝ) * ∑ l, dsg_G a M l k := by
  calc ∑ i ∈ a k, ∑ i' ∈ a k, (∑ j ∈ srcPts a, M j (k, i) * M j (k, i')) ^ 2
      ≤ ∑ i ∈ a k, ∑ i' ∈ a k, (K : ℝ) * ∑ l, (∑ j ∈ a l, M (l, j) (k, i) * M (l, j) (k, i')) ^ 2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
        rw [dsg_sum_srcPts a fun j => M j (k, i) * M j (k, i')]
        exact dsg_sq_sum_fin_le _
    _ = (K : ℝ) * ∑ l, dsg_G a M l k := by
        simp only [← mul_sum]
        rw [dsg_sum_comm3]
        congr 1
        exact sum_congr rfl fun l _ => dsg_gram_swap (a l) (a k) fun j i => M (l, j) (k, i)

theorem dsg_frob_fold (a : Fin K → Finset (Fin b)) (M : Pt K b → Pt K b → ℝ) (k : Fin K) :
    ∑ j ∈ srcPts a, ∑ j' ∈ srcPts a, (∑ i ∈ a k, M j (k, i) * M (k, i) j') ^ 2
      ≤ (K : ℝ) * (∑ l, dsg_G a M l k + ∑ l, dsg_G a M k l) / 2 := by
  rw [dsg_frob_prod (srcPts a) (srcPts a) (a k) (fun j i => M j (k, i)) fun i j' => M (k, i) j']
  calc ∑ i ∈ a k, ∑ i' ∈ a k, (∑ j ∈ srcPts a, M j (k, i) * M j (k, i')) *
          ∑ j' ∈ srcPts a, M (k, i) j' * M (k, i') j'
      ≤ ∑ i ∈ a k, ∑ i' ∈ a k, ((∑ j ∈ srcPts a, M j (k, i) * M j (k, i')) ^ 2 / 2 +
          (∑ j' ∈ srcPts a, M (k, i) j' * M (k, i') j') ^ 2 / 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
        nlinarith [sq_nonneg ((∑ j ∈ srcPts a, M j (k, i) * M j (k, i')) -
          ∑ j' ∈ srcPts a, M (k, i) j' * M (k, i') j')]
    _ = (∑ i ∈ a k, ∑ i' ∈ a k, (∑ j ∈ srcPts a, M j (k, i) * M j (k, i')) ^ 2) / 2 +
          (∑ i ∈ a k, ∑ i' ∈ a k, (∑ j' ∈ srcPts a, M (k, i) j' * M (k, i') j') ^ 2) / 2 := by
        simp only [sum_add_distrib, ← Finset.sum_div]
    _ ≤ (K : ℝ) * (∑ l, dsg_G a M l k + ∑ l, dsg_G a M k l) / 2 := by
        have h1 := dsg_gram_in a M k
        have h2 := dsg_gram_out a M k
        linarith

theorem dsg_frob_le (a : Fin K → Finset (Fin b)) (M : Pt K b → Pt K b → ℝ) :
    ∑ j ∈ srcPts a, ∑ j' ∈ srcPts a, (∑ i ∈ srcPts a, M j i * M i j') ^ 2
      ≤ (K : ℝ) ^ 2 * ∑ k : Fin K, ∑ l : Fin K, ∑ i ∈ a k, ∑ i' ∈ a k,
          (∑ j ∈ a l, M (k, i) (l, j) * M (k, i') (l, j)) ^ 2 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  change _ ≤ (K : ℝ) ^ 2 * ∑ k : Fin K, ∑ l : Fin K, dsg_G a M k l
  calc ∑ j ∈ srcPts a, ∑ j' ∈ srcPts a, (∑ i ∈ srcPts a, M j i * M i j') ^ 2
      ≤ ∑ j ∈ srcPts a, ∑ j' ∈ srcPts a, (K : ℝ) * ∑ k : Fin K, (∑ i ∈ a k, M j (k, i) * M (k, i) j') ^ 2 := by
        refine sum_le_sum fun j _ => sum_le_sum fun j' _ => ?_
        rw [dsg_sum_srcPts a fun i => M j i * M i j']
        exact dsg_sq_sum_fin_le _
    _ = (K : ℝ) * ∑ k : Fin K, ∑ j ∈ srcPts a, ∑ j' ∈ srcPts a, (∑ i ∈ a k, M j (k, i) * M (k, i) j') ^ 2 := by
        simp only [← mul_sum]
        rw [dsg_sum_comm3]
    _ ≤ (K : ℝ) * ∑ k : Fin K, (K : ℝ) * (∑ l, dsg_G a M l k + ∑ l, dsg_G a M k l) / 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => dsg_frob_fold a M k) hK
    _ = (K : ℝ) ^ 2 * ∑ k : Fin K, ∑ l : Fin K, dsg_G a M k l := by
        have hc : ∑ k : Fin K, ∑ l : Fin K, dsg_G a M l k = ∑ k : Fin K, ∑ l : Fin K, dsg_G a M k l := sum_comm
        rw [← Finset.sum_div, ← mul_sum, sum_add_distrib, hc]
        ring

end CVNet
