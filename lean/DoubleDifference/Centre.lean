import Mathlib
/-! # Doubly centred tables

`pr x y` is the entry of the projection that removes the mean, so a doubly centred table is `pr` applied to rows and columns. Its mean squares follow
from the mean products of the cells, and `undo` gives in closed form the weights that undo the centring. -/

open Finset

namespace DoubleDifference

section Centre
variable {K : ℕ}

/-- The projection that removes the mean. -/
noncomputable def pr (x y : Fin K) : ℝ := (if x = y then 1 else 0) - 1 / K

/-- `0` on the diagonal and `1` elsewhere. -/
def off (x y : Fin K) : ℝ := if x = y then 0 else 1

lemma pr_apply (x : Fin K) (g : Fin K → ℝ) : ∑ y, pr x y * g y = g x - (∑ y, g y) / K := by
  have : ∀ y, pr x y * g y = (if x = y then g y else 0) - g y / K := fun y => by unfold pr; split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_div]

lemma pr_sum (hK : (K : ℝ) ≠ 0) (x : Fin K) : ∑ y, pr x y = 0 := by
  have := pr_apply x fun _ => (1 : ℝ)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this, div_self hK, sub_self]

/-- The interaction of a table. -/
lemma centred_eq (c : Fin K → Fin K → ℝ) (k l : Fin K) :
    c k l - (∑ l', c k l') / K - (∑ k', c k' l) / K + (∑ k', ∑ l', c k' l') / K ^ 2 = ∑ k', ∑ l', pr k k' * pr l l' * c k' l' := by
  have e : ∀ k', ∑ l', pr k k' * pr l l' * c k' l' = pr k k' * (c k' l - (∑ l', c k' l') / K) := fun k' => by
    rw [← pr_apply l, Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ => by ring
  rw [Finset.sum_congr rfl fun k' _ => e k', pr_apply k, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- Row effects and column effects do not matter. -/
lemma centred_shift (hK : (K : ℝ) ≠ 0) {c c' : Fin K → Fin K → ℝ} (A B : Fin K → ℝ) (h : ∀ k l, c k l = c' k l + (A k - B l)) (k l : Fin K) :
    ∑ k', ∑ l', pr k k' * pr l l' * c k' l' = ∑ k', ∑ l', pr k k' * pr l l' * c' k' l' := by
  have e : ∀ k' l', pr k k' * pr l l' * c k' l'
      = pr k k' * pr l l' * c' k' l' + (pr k k' * A k' * pr l l' - pr k k' * (pr l l' * B l')) := fun k' l' => by rw [h]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, pr_sum hK, pr_sum hK]
  ring

lemma off_sum (p h : Fin K → ℝ) (k : Fin K) : ∑ y, p y * off k y * h y = (∑ y, p y * h y) - p k * h k := by
  have : ∀ y, p y * off k y * h y = p y * h y - if k = y then p y * h y else 0 := fun y => by unfold off; split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma off_sum_one {p : Fin K → ℝ} (hp : ∑ y, p y = 0) (k : Fin K) : ∑ y, p y * off k y = -p k := by
  have := off_sum p (fun _ => 1) k
  simp only [mul_one, hp, zero_sub] at this
  exact this

lemma inner_sum {p q : Fin K → ℝ} (hp : ∑ y, p y = 0) (hq : ∑ y, q y = 0) (v g : Fin K → Fin K → ℝ) (c₀ : ℝ) (k l : Fin K) :
    ∑ k', ∑ l', p k' * q l' * ((if k = k' ∧ l = l' then v k l else 0) + c₀ * (off k k' + off l l') - off k k' * off l l' * (g k l' + g k' l))
      = p k * q l * (v k l - 2 * g k l) + p k * ∑ l', q l' * g k l' + q l * ∑ k', p k' * g k' l := by
  have e : ∀ k' l', p k' * q l' * ((if k = k' ∧ l = l' then v k l else 0) + c₀ * (off k k' + off l l') - off k k' * off l l' * (g k l' + g k' l))
      = (if k = k' then p k' else 0) * (if l = l' then q l' * v k l else 0) + c₀ * (p k' * off k k' * q l' + p k' * (q l' * off l l'))
        - (p k' * off k k' * (q l' * off l l' * g k l') + p k' * off k k' * g k' l * (q l' * off l l')) := fun k' l' => by
    by_cases h1 : k = k' <;> by_cases h2 : l = l' <;>
      simp only [h1, h2, ite_true, ite_false, and_true, and_false, and_self] <;> ring
  have s : ∑ k', ∑ l', ((if k = k' then p k' else 0) * (if l = l' then q l' * v k l else 0) + c₀ * (p k' * off k k' * q l' + p k' * (q l' * off l l'))
        - (p k' * off k k' * (q l' * off l l' * g k l') + p k' * off k k' * g k' l * (q l' * off l l')))
      = (∑ k', if k = k' then p k' else 0) * (∑ l', if l = l' then q l' * v k l else 0)
        + c₀ * ((∑ k', p k' * off k k') * (∑ l', q l') + (∑ k', p k') * ∑ l', q l' * off l l')
        - ((∑ k', p k' * off k k') * (∑ l', q l' * off l l' * g k l') + (∑ k', p k' * off k k' * g k' l) * ∑ l', q l' * off l l') := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [e]
  rw [s, hp, hq, off_sum_one hp, off_sum_one hq, off_sum q (fun l' => g k l'), off_sum p (fun k' => g k' l)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The mean square of a doubly centred entry from the mean products of the cells. -/
lemma outer_sum {p q : Fin K → ℝ} (hp : ∑ y, p y = 0) (hq : ∑ y, q y = 0) (v g : Fin K → Fin K → ℝ) (c₀ : ℝ) :
    ∑ k, ∑ l, p k * q l * ∑ k', ∑ l', p k' * q l' * ((if k = k' ∧ l = l' then v k l else 0) + c₀ * (off k k' + off l l')
        - off k k' * off l l' * (g k l' + g k' l))
      = ∑ k, ∑ l, p k ^ 2 * q l ^ 2 * (v k l - 2 * g k l) := by
  have e : ∀ k l, p k * q l * (p k * q l * (v k l - 2 * g k l) + p k * ∑ l', q l' * g k l' + q l * ∑ k', p k' * g k' l)
      = p k ^ 2 * q l ^ 2 * (v k l - 2 * g k l) + q l * (p k ^ 2 * ∑ l', q l' * g k l') + p k * (q l ^ 2 * ∑ k', p k' * g k' l) :=
    fun k l => by ring
  simp only [inner_sum hp hq, e, Finset.sum_add_distrib]
  have z1 : ∀ k, ∑ l, q l * (p k ^ 2 * ∑ l', q l' * g k l') = 0 := fun k => by rw [← Finset.sum_mul, hq, zero_mul]
  have z2 : ∑ k, ∑ l, p k * (q l ^ 2 * ∑ k', p k' * g k' l) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul, hp, zero_mul]
  simp only [z1, z2, Finset.sum_const_zero, add_zero]

/-- The weights that undo the centring. -/
noncomputable def undo (w : Fin K → Fin K → ℝ) (k l : Fin K) : ℝ := (K / (K - 2)) ^ 2 * (w k l - (∑ l', w k l') / (K * (K - 1))
  - (∑ k', w k' l) / (K * (K - 1)) + (∑ k', ∑ l', w k' l') / (K * (K - 1)) ^ 2)

lemma sq_pr_sum (hK : (K : ℝ) ≠ 0) (u : Fin K → ℝ) (y : Fin K) : ∑ x, u x * pr x y ^ 2 = (1 - 2 / K) * u y + (∑ x, u x) / K ^ 2 := by
  have : ∀ x, u x * pr x y ^ 2 = (if x = y then (1 - 2 / K) * u x else 0) + u x / K ^ 2 := fun x => by
    unfold pr; split_ifs <;> field_simp <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_div]

/-- **The weights undo the centring** as soon as there are three folds. -/
lemma undo_sum (hK : 3 ≤ K) (w : Fin K → Fin K → ℝ) (k l : Fin K) : ∑ x, ∑ y, undo w x y * (pr x k ^ 2 * pr y l ^ 2) = w k l := by
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have h0 : (K : ℝ) ≠ 0 := by linarith
  have h1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (K : ℝ) - 2 ≠ 0 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k', ∑ l', w k' l' := ⟨_, rfl⟩
  have hS' : ∑ l', ∑ k', w k' l' = S := by rw [Finset.sum_comm, hS]
  have row : ∀ x, ∑ y, undo w x y = (K / (K - 2)) ^ 2 * ((1 - 1 / (K - 1)) * (∑ l', w x l' - S / (K * (K - 1)))) := fun x => by
    unfold undo
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hS', ← hS]
    field_simp
    ring
  have col : ∀ y, ∑ x, undo w x y = (K / (K - 2)) ^ 2 * ((1 - 1 / (K - 1)) * (∑ k', w k' y - S / (K * (K - 1)))) := fun y => by
    unfold undo
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hS]
    field_simp
    ring
  have tot : ∑ x, ∑ y, undo w x y = (K / (K - 2)) ^ 2 * ((1 - 1 / (K - 1)) ^ 2 * S) := by
    simp only [row, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hS]
    field_simp
  have inner : ∀ x, ∑ y, undo w x y * (pr x k ^ 2 * pr y l ^ 2) = ((1 - 2 / K) * undo w x l + (∑ y, undo w x y) / K ^ 2) * pr x k ^ 2 :=
    fun x => by
      rw [← sq_pr_sum h0 (undo w x) l, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
  simp only [inner]
  rw [sq_pr_sum h0 (fun x => (1 - 2 / K) * undo w x l + (∑ y, undo w x y) / K ^ 2) k]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [tot, col, row]
  unfold undo
  rw [← hS]
  field_simp
  ring

end Centre

end DoubleDifference
