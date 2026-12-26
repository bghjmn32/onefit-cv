import CVNet.Design.Averages
/-! # Frobenius norms through Gram matrices on the side of the readouts -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem dsg_frob_prod {α β γ : Type*} (S : Finset α) (T : Finset γ) (s : Finset β)
    (P : α → β → ℝ) (Q : β → γ → ℝ) :
    ∑ j ∈ S, ∑ j' ∈ T, (∑ i ∈ s, P j i * Q i j') ^ 2
      = ∑ i ∈ s, ∑ i' ∈ s, (∑ j ∈ S, P j i * P j i') * ∑ j' ∈ T, Q i j' * Q i' j' := by
  have hL : ∀ j j', (∑ i ∈ s, P j i * Q i j') ^ 2
      = ∑ i ∈ s, ∑ i' ∈ s, (P j i * P j i') * (Q i j' * Q i' j') := by
    intro j j'
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
  calc ∑ j ∈ S, ∑ j' ∈ T, (∑ i ∈ s, P j i * Q i j') ^ 2
      = ∑ j ∈ S, ∑ j' ∈ T, ∑ i ∈ s, ∑ i' ∈ s, (P j i * P j i') * (Q i j' * Q i' j') := by
        simp only [hL]
    _ = ∑ j ∈ S, ∑ i ∈ s, ∑ i' ∈ s, ∑ j' ∈ T, (P j i * P j i') * (Q i j' * Q i' j') := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i ∈ s, ∑ i' ∈ s, ∑ j ∈ S, ∑ j' ∈ T, (P j i * P j i') * (Q i j' * Q i' j') := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
        rw [sum_mul_sum]

theorem dsg_gram_swap {α β : Type*} (t : Finset α) (s : Finset β) (N : α → β → ℝ) :
    ∑ i ∈ s, ∑ i' ∈ s, (∑ j ∈ t, N j i * N j i') ^ 2
      = ∑ j ∈ t, ∑ j' ∈ t, (∑ i ∈ s, N j i * N j' i) ^ 2 := by
  rw [dsg_frob_prod t t s N fun i j' => N j' i]
  exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by rw [sq]

theorem dsg_sq_sum_fin_le (f : Fin K → ℝ) : (∑ k, f k) ^ 2 ≤ (K : ℝ) * ∑ k, f k ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := f)

end CVNet
