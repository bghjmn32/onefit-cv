import Mathlib
/-! # The quadratic form

For two rows `i ≠ j` let `δ r` be one if the rows lie in different folds of round `r` and zero otherwise, and let `q` be the sum of `δ`. The
form `quad δ x₁ x₂` is applied to the losses `a r`, `b r` of the two rows in the `R` rounds. It does not change when a constant is added to all
losses of one row. -/

open Finset

namespace DoubleDifference

section Quad
variable {R : ℕ}

/-- The matrix of the form. -/
noncomputable def quad (δ : Fin R → ℝ) (x₁ x₂ : ℝ) (r s : Fin R) : ℝ :=
  (δ r - (∑ t, δ t) / R) * (δ s - (∑ t, δ t) / R) - x₁ * ((if r = s then 1 else 0) - 1 / R)
    - x₂ * ((if r = s then δ r else 0) - (δ r + δ s) / R + (∑ t, δ t) / R ^ 2)

variable (δ : Fin R → ℝ) (x₁ x₂ : ℝ) (hR : (R : ℝ) ≠ 0)

include hR

/-- The form in terms of the centred losses. -/
lemma quad_form (a b : Fin R → ℝ) :
    (∑ r, δ r * (a r - (∑ t, a t) / R)) * (∑ s, δ s * (b s - (∑ t, b t) / R)) - x₁ * ∑ r, (a r - (∑ t, a t) / R) * (b r - (∑ t, b t) / R)
        - x₂ * ∑ r, δ r * ((a r - (∑ t, a t) / R) * (b r - (∑ t, b t) / R))
      = ∑ r, ∑ s, quad δ x₁ x₂ r s * (a r * b s) := by
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ t, δ t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ t, a t := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ t, b t := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = ∑ t, δ t * a t := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = ∑ t, δ t * b t := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ t, a t * b t := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∑ t, δ t * (a t * b t) := ⟨_, rfl⟩
  have l1 : ∑ r, δ r * (a r - A / R) = A' - q * A / R := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA', ← hq]; ring
  have l2 : ∑ r, δ r * (b r - B / R) = B' - q * B / R := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hB', ← hq]; ring
  have l3 : ∑ r, (a r - A / R) * (b r - B / R) = S - A * B / R := by
    have : ∀ r, (a r - A / R) * (b r - B / R) = a r * b r - a r * (B / R) - b r * (A / R) + A / R * (B / R) := fun r => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA, ← hB, ← hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have l4 : ∑ r, δ r * ((a r - A / R) * (b r - B / R)) = S' - A' * B / R - B' * A / R + q * A * B / R ^ 2 := by
    have : ∀ r, δ r * ((a r - A / R) * (b r - B / R)) = δ r * (a r * b r) - δ r * a r * (B / R) - δ r * b r * (A / R) + δ r * (A / R * (B / R)) :=
      fun r => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA', ← hB', ← hS', ← hq]
    field_simp
  have r0 : ∀ r s, quad δ x₁ x₂ r s * (a r * b s)
      = (δ r * a r) * (δ s * b s) - q / R * (a r * (δ s * b s)) - q / R * ((δ r * a r) * b s)
        + (q / R * (q / R) + x₁ / R - x₂ * q / R ^ 2) * (a r * b s)
        - x₁ * (if r = s then a r * b s else 0) - x₂ * (if r = s then δ r * (a r * b s) else 0)
        + x₂ / R * ((δ r * a r) * b s) + x₂ / R * (a r * (δ s * b s)) := fun r s => by
    unfold quad
    rw [← hq]
    split_ifs <;> ring
  rw [← hA, ← hB, l1, l2, l3, l4]
  simp only [r0, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← hA, ← hB, ← hA', ← hB', ← hS, ← hS']
  field_simp
  ring

/-- The rows of the matrix sum to zero. -/
lemma quad_row (r : Fin R) : ∑ s, quad δ x₁ x₂ r s = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ t, δ t := ⟨_, rfl⟩
  have r0 : ∀ s, quad δ x₁ x₂ r s = (δ r - q / R + x₂ / R) * δ s - x₁ * (if r = s then 1 else 0) - x₂ * (if r = s then δ r else 0)
      + (-(δ r - q / R) * (q / R) + x₁ / R + x₂ * δ r / R - x₂ * q / R ^ 2) := fun s => by
    unfold quad; rw [← hq]; ring
  simp only [r0, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← hq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

omit hR in
lemma quad_symm (r s : Fin R) : quad δ x₁ x₂ r s = quad δ x₁ x₂ s r := by
  unfold quad
  by_cases h : r = s
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h)]; ring

variable {δ} (hδ : ∀ r, δ r * δ r = δ r)

include hδ

/-- The form at `δ`, its trace, and its trace against `δ`. -/
lemma quad_traces :
    ∑ r, ∑ s, quad δ x₁ x₂ r s * (δ r * δ s) = (∑ t, δ t) ^ 2 * (1 - (∑ t, δ t) / R) ^ 2 - x₁ * ((∑ t, δ t) * (1 - (∑ t, δ t) / R))
        - x₂ * ((∑ t, δ t) * (1 - (∑ t, δ t) / R) ^ 2) ∧
    ∑ r, quad δ x₁ x₂ r r = (∑ t, δ t) * (1 - (∑ t, δ t) / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * ∑ t, δ t) ∧
    ∑ r, quad δ x₁ x₂ r r * δ r = (∑ t, δ t) * (1 - (∑ t, δ t) / R) ^ 2 - x₁ * ((1 - 1 / R) * ∑ t, δ t)
        - x₂ * ((∑ t, δ t) * (1 - 2 / R + (∑ t, δ t) / R ^ 2)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ t, δ t := ⟨_, rfl⟩
  rw [← hq]
  refine ⟨?_, ?_, ?_⟩
  · have r0 : ∀ r s, quad δ x₁ x₂ r s * (δ r * δ s)
        = (1 - 2 * q / R + q ^ 2 / R ^ 2 + x₁ / R + 2 * x₂ / R - x₂ * q / R ^ 2) * (δ r * δ s)
          - (x₁ + x₂) * (if r = s then δ r else 0) := fun r s => by
      unfold quad
      rw [← hq]
      have h1 := hδ r
      have h2 := hδ s
      split_ifs with h
      · subst h
        linear_combination (δ r * (δ r + 1) - 2 * q / R * δ r + 2 * x₂ / R * δ r - x₁ - x₂ * (δ r + 1)) * h1
      · linear_combination (δ s * δ s - q / R * δ s + x₂ / R * δ s) * h1 + (δ r - q / R * δ r + x₂ / R * δ r) * h2
    simp only [r0, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← hq]
    field_simp
    ring
  · have r0 : ∀ r, quad δ x₁ x₂ r r = (1 - 2 * q / R - x₂ + 2 * x₂ / R) * δ r + (q ^ 2 / R ^ 2 - x₁ * (1 - 1 / R) - x₂ * q / R ^ 2) := fun r => by
      unfold quad
      rw [← hq, ite_eq_left rfl, ite_eq_left rfl]
      linear_combination hδ r
    simp only [r0, Finset.sum_add_distrib, ← Finset.mul_sum, ← hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · have r0 : ∀ r, quad δ x₁ x₂ r r * δ r
        = ((1 - 2 * q / R - x₂ + 2 * x₂ / R) + (q ^ 2 / R ^ 2 - x₁ * (1 - 1 / R) - x₂ * q / R ^ 2)) * δ r := fun r => by
      unfold quad
      rw [← hq, ite_eq_left rfl, ite_eq_left rfl]
      linear_combination (δ r + 1 - 2 * q / R - x₂ + 2 * x₂ / R) * hδ r
    simp only [r0, ← Finset.mul_sum, ← hq]
    field_simp
    ring

/-- **The mean of the form.** If the mean products of the losses are `w + χ (δ r + δ s) + γ δ r δ s` for two rounds and
`α + β δ r` more for one round, then the form has mean `γ N + α E₁ + β E₂`. -/
theorem quad_mean {w χ γ α β : ℝ} {M : Fin R → Fin R → ℝ}
    (hM : ∀ r s, M r s = w + χ * (δ r + δ s) + γ * (δ r * δ s) + if r = s then α + β * δ r else 0) :
    ∑ r, ∑ s, quad δ x₁ x₂ r s * M r s
      = γ * ((∑ t, δ t) ^ 2 * (1 - (∑ t, δ t) / R) ^ 2 - x₁ * ((∑ t, δ t) * (1 - (∑ t, δ t) / R)) - x₂ * ((∑ t, δ t) * (1 - (∑ t, δ t) / R) ^ 2))
        + α * ((∑ t, δ t) * (1 - (∑ t, δ t) / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * ∑ t, δ t))
        + β * ((∑ t, δ t) * (1 - (∑ t, δ t) / R) ^ 2 - x₁ * ((1 - 1 / R) * ∑ t, δ t) - x₂ * ((∑ t, δ t) * (1 - 2 / R + (∑ t, δ t) / R ^ 2))) := by
  obtain ⟨t1, t2, t3⟩ := quad_traces x₁ x₂ hR hδ
  have r0 : ∀ r s, quad δ x₁ x₂ r s * M r s = (w + χ * δ r) * quad δ x₁ x₂ r s + χ * (δ s * quad δ x₁ x₂ s r)
      + γ * (quad δ x₁ x₂ r s * (δ r * δ s)) + (if r = s then α * quad δ x₁ x₂ r s + β * (quad δ x₁ x₂ r s * δ r) else 0) := fun r s => by
    rw [hM, ← quad_symm δ x₁ x₂ r s]
    split_ifs <;> ring
  have z1 : ∑ r, ∑ s, (w + χ * δ r) * quad δ x₁ x₂ r s = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, quad_row δ x₁ x₂ hR, mul_zero]
  have z2 : ∑ r, ∑ s, χ * (δ s * quad δ x₁ x₂ s r) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, quad_row δ x₁ x₂ hR, mul_zero, mul_zero]
  simp only [r0, Finset.sum_add_distrib]
  rw [z1, z2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [t1, t2, t3]
  ring

end Quad

end DoubleDifference
