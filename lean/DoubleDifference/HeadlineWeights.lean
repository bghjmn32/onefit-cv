import DoubleDifference.Assemble
/-! # Headline: the two weights of the quadratic form exist and are unique

The statement uses nothing but Mathlib. -/

open Finset

namespace DoubleDifference

/-- Two linear equations with a positive definite matrix have exactly one solution. -/
lemma two_by_two {s₀ s₁ s₂ y₁ y₂ : ℝ} (h : ∀ x₁ x₂ : ℝ, ¬ (x₁ = 0 ∧ x₂ = 0) → 0 < x₁ ^ 2 * s₀ + 2 * x₁ * x₂ * s₁ + x₂ ^ 2 * s₂) :
    ∃! x : ℝ × ℝ, y₁ = x.1 * s₀ + x.2 * s₁ ∧ y₂ = x.1 * s₁ + x.2 * s₂ := by
  have p0 : 0 < s₀ := by simpa using h 1 0 (by simp)
  have hd : 0 < s₀ * s₂ - s₁ ^ 2 := by
    have := h s₁ (-s₀) (fun e => p0.ne' (neg_eq_zero.1 e.2))
    have e : s₁ ^ 2 * s₀ + 2 * s₁ * -s₀ * s₁ + (-s₀) ^ 2 * s₂ = s₀ * (s₀ * s₂ - s₁ ^ 2) := by ring
    rw [e] at this
    exact (mul_pos_iff_of_pos_left p0).1 this
  have hd0 := hd.ne'
  refine ⟨((y₁ * s₂ - y₂ * s₁) / (s₀ * s₂ - s₁ ^ 2), (s₀ * y₂ - s₁ * y₁) / (s₀ * s₂ - s₁ ^ 2)), ⟨?_, ?_⟩, ?_⟩
  · show y₁ = (y₁ * s₂ - y₂ * s₁) / (s₀ * s₂ - s₁ ^ 2) * s₀ + (s₀ * y₂ - s₁ * y₁) / (s₀ * s₂ - s₁ ^ 2) * s₁
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd0]; ring
  · show y₂ = (y₁ * s₂ - y₂ * s₁) / (s₀ * s₂ - s₁ ^ 2) * s₁ + (s₀ * y₂ - s₁ * y₁) / (s₀ * s₂ - s₁ ^ 2) * s₂
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd0]; ring
  · rintro ⟨u, v⟩ ⟨e1, e2⟩
    simp only at e1 e2
    refine Prod.ext ?_ ?_
    · show u = _
      rw [eq_div_iff hd0, e1, e2]; ring
    · show v = _
      rw [eq_div_iff hd0, e1, e2]; ring

/-- **The weights exist and are unique.** For a balanced plan of `R ≥ 2` rounds of `K ≥ 2` folds, in which each two folds of two different rounds
have exactly `a ≥ 2` rows in common, let `q i j` be the number of rounds that put the rows `i` and `j` into different folds. Then exactly one pair
of weights solves the two linear equations that `repeated_folds_read_their_variance` asks for, and for this pair the normalising constant is
positive. So the quadratic form of that theorem is defined for every balanced plan. In the library: `Balanced.gram_pos`, `Balanced.norm_pos`,
`two_by_two`. -/
theorem weights_exist_unique (K R a n : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (f : Fin R → Fin n → Fin K)
    (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, if f r i = f r j then 0 else 1) :
    (∃! x : ℝ × ℝ,
      ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x.1 * (R - 1) + x.2 * ((1 - 1 / R) * q i j)) ∧
      ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
        = ∑ i, ∑ j with j ≠ i, (x.1 * ((1 - 1 / R) * q i j) + x.2 * (q i j * (1 - 2 / R + q i j / R ^ 2)))) ∧
    ∀ x₁ x₂ : ℝ, ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x₁ * (R - 1) + x₂ * ((1 - 1 / R) * q i j)) →
      ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
        = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / R) * q i j) + x₂ * (q i j * (1 - 2 / R + q i j / R ^ 2))) →
      0 < ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / R) ^ 2 - x₁ * (q i j * (1 - q i j / R)) - x₂ * (q i j * (1 - q i j / R) ^ 2)) := by
  have hB : Balanced f a := hf
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have eq' : ∀ i j, q i j = sep f i j := fun i j => by rw [hq, ← apart_sum]; rfl
  simp only [eq']
  constructor
  · have g : ∀ x₁ x₂ : ℝ, ¬ (x₁ = 0 ∧ x₂ = 0) → 0 < x₁ ^ 2 * (∑ i : Fin n, ∑ j with j ≠ i, ((R : ℝ) - 1))
        + 2 * x₁ * x₂ * (∑ i, ∑ j with j ≠ i, (1 - 1 / (R : ℝ)) * sep f i j)
        + x₂ ^ 2 * ∑ i, ∑ j with j ≠ i, (sep f i j : ℝ) * (1 - 2 / R + sep f i j / R ^ 2) := fun x₁ x₂ hx => by
      have p := hB.gram_pos hK hR ha hx
      have e : ∑ i, ∑ j with j ≠ i, sizeAt R (sep f i j) 0 x₁ x₂ = x₁ ^ 2 * (∑ i : Fin n, ∑ j with j ≠ i, ((R : ℝ) - 1))
        + 2 * x₁ * x₂ * (∑ i, ∑ j with j ≠ i, (1 - 1 / (R : ℝ)) * sep f i j)
        + x₂ ^ 2 * ∑ i, ∑ j with j ≠ i, (sep f i j : ℝ) * (1 - 2 / R + sep f i j / R ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sizeAt_expand hR0]; ring
      rwa [e] at p
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using two_by_two (y₁ := ∑ i, ∑ j with j ≠ i, (sep f i j : ℝ) * (1 - sep f i j / R))
      (y₂ := ∑ i, ∑ j with j ≠ i, (sep f i j : ℝ) * (1 - sep f i j / R) ^ 2) g
  · intro x₁ x₂ h1 h2
    exact hB.norm_pos hK hR ha (by simp only [sub_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h1)
      (by simp only [sub_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h2)

end DoubleDifference
