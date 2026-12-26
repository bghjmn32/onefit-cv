import DoubleDifference.Table
/-! # Headline: the double difference is a two-way table

The statement uses nothing but Mathlib. -/

open Finset

namespace DoubleDifference

/-- **The double difference is read from a two-way table.** Two rounds of `K` folds, `f` and `f'`, are given such that each fold of the first round
and each fold of the second round have exactly `a ≥ 2` rows in common, and `d i` is any number, the difference of the two losses of the row `i`. Lay
the rows out in the `K × K` table of their two folds, with the cell means `c k l`. `G` is half the average sample variance within the cells, that is
half the mean square within, and `H` is half the mean square of the interaction: the squares of the cell means minus row mean minus column mean plus
overall mean, times `a`, over `(K - 1)²`. `A₁₁`, `A₁₀`, `A₀₁`, `A₀₀` are the averages of `d i * d j` over the ordered pairs `i ≠ j` that both rounds,
only the first, only the second, and no round separates. Then `(K - 1)² (G - H)` is `n (1 - 1 / K)²` times minus one half of the double difference
of the four averages. No pairs of rows have to be formed. In the library: `table_form`, `class_counts`. -/
theorem two_way_table_double_difference (K a n : ℕ) (hK : 2 ≤ K) (ha : 2 ≤ a) (f f' : Fin n → Fin K)
    (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) (d : Fin n → ℝ)
    (c : Fin K → Fin K → ℝ) (hc : ∀ k l, c k l = (∑ i with f i = k ∧ f' i = l, d i) / a) (G H A₁₁ A₁₀ A₀₁ A₀₀ : ℝ)
    (hG : G = (∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d i - c k l) ^ 2) / (a - 1) / 2) / K ^ 2)
    (hH : H = a * (∑ k, ∑ l, (c k l - (∑ l', c k l') / K - (∑ k', c k' l) / K + (∑ k', ∑ l', c k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2)
    (h₁₁ : A₁₁ = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₁₀ : A₁₀ = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2).card)
    (h₀₁ : A₀₁ = (∑ p : Fin n × Fin n with f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₀₀ : A₀₀ = (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2, d p.1 * d p.2)
      / (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2).card) :
    (K - 1) ^ 2 * (G - H) = n * (1 - 1 / K) ^ 2 * (-(A₁₁ - A₁₀ - A₀₁ + A₀₀) / 2) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hK1 : (K : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                                   linarith
  have ha1 : (a : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ a := by exact_mod_cast ha
                                   linarith
  obtain ⟨z1, z2, z3⟩ := pair_sizes hf
  obtain ⟨n1, n2, n3, n4⟩ := class_counts hf z1 z2 z3
  have hnr : (n : ℝ) = K * (K * a) := by rw [z3]; push_cast; ring
  rw [hG, hH, table_form hK ha hf d hc, h₁₁, h₁₀, h₀₁, h₀₀, n1, n2, n3, n4, hnr]
  field_simp
  ring

end DoubleDifference
