import DoubleDifference.Assemble
/-! # Headline: for two rounds the quadratic form is the double difference

The statement uses nothing but Mathlib. -/

open Finset

namespace DoubleDifference

section Classes
variable {K n : ℕ} {f f' : Fin n → Fin K}

/-- A sum over ordered pairs, split by which of the two rounds separate the pair. -/
lemma split_pairs {φ g : Fin n → Fin n → ℝ} {c₁₁ c₁₀ c₀₁ c₀₀ : ℝ} (h₁₁ : ∀ i j, f i ≠ f j → f' i ≠ f' j → φ i j = c₁₁ * g i j)
    (h₁₀ : ∀ i j, f i ≠ f j → f' i = f' j → φ i j = c₁₀ * g i j) (h₀₁ : ∀ i j, f i = f j → f' i ≠ f' j → φ i j = c₀₁ * g i j)
    (h₀₀ : ∀ i j, f i = f j → f' i = f' j → φ i j = c₀₀ * g i j) :
    ∑ i, ∑ j with j ≠ i, φ i j = c₁₁ * (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2, g p.1 p.2)
      + c₁₀ * (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2, g p.1 p.2)
      + c₀₁ * (∑ p : Fin n × Fin n with f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2, g p.1 p.2)
      + c₀₀ * (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2, g p.1 p.2) := by
  simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · subst hij; simp
  by_cases h : f i = f j <;> by_cases h' : f' i = f' j
  · simp [hij, Ne.symm hij, h, h', h₀₀ i j h h']
  · simp [hij, h, h', h₀₁ i j h h']
  · simp [hij, h, h', h₁₀ i j h h']
  · simp [hij, h, h', h₁₁ i j h h']

/-- As many pairs are separated by the first round alone as by the second round alone. -/
lemma classes_eq {b : ℕ} (h : ∀ k, (univ.filter fun i => f i = k).card = b) (h' : ∀ k, (univ.filter fun i => f' i = k).card = b) :
    (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2).card
      = (univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2).card := by
  have c : ∀ g : Fin n → Fin K, (∀ k, (univ.filter fun i => g i = k).card = b) →
      (univ.filter fun p : Fin n × Fin n => g p.1 = g p.2).card = n * b := by
    intro g hg
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => by
      rw [← Finset.card_filter, Finset.filter_congr fun j _ => eq_comm (a := g i) (b := g j), hg]]
    simp
  have e1 := Finset.card_filter_add_card_filter_not (s := univ.filter fun p : Fin n × Fin n => f p.1 = f p.2) fun p => f' p.1 = f' p.2
  have e2 := Finset.card_filter_add_card_filter_not (s := univ.filter fun p : Fin n × Fin n => f' p.1 = f' p.2) fun p => f p.1 = f p.2
  rw [c f h] at e1
  rw [c f' h'] at e2
  simp only [Finset.filter_filter] at e1 e2
  have s1 : (univ.filter fun p : Fin n × Fin n => f' p.1 = f' p.2 ∧ f p.1 = f p.2)
      = univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 = f' p.2 :=
    Finset.filter_congr fun p _ => and_comm
  have s2 : (univ.filter fun p : Fin n × Fin n => f' p.1 = f' p.2 ∧ ¬ f p.1 = f p.2)
      = univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2 :=
    Finset.filter_congr fun p _ => and_comm
  rw [s1, s2] at e2
  simp only [ne_eq] at e1 e2 ⊢
  omega

end Classes

/-- **For two rounds the quadratic form is the double difference.** Two rounds of `K` folds are given such that each fold of the first round and
each fold of the second round have exactly `a ≥ 2` rows in common. `e r i` is any number, the loss at the row `i` in round `r`, and
`d i = e 0 i - e 1 i`. `δ`, `q`, `x₁`, `x₂`, `N` and the left side of the first identity are those of `repeated_folds_read_their_variance` for
`R = 2`. The four numbers `m₁₁`, `m₁₀`, `m₀₁`, `m₀₀` count the ordered pairs `i ≠ j` that both rounds, only the first, only the second, and no round
separates, and `A₁₁`, `A₁₀`, `A₀₁`, `A₀₀` are the averages of `d i * d j` over these pairs. Then the quadratic form is minus one half of the double
difference of the four averages, and `1 / N` is the sum of the reciprocals of the four numbers of pairs; with `least_noise` this is the exact noise
of the double difference. In the library: `split_pairs`, `classes_eq`, `Balanced.norm_pos`. -/
theorem two_rounds_double_difference (K a n : ℕ) (hK : 2 ≤ K) (ha : 2 ≤ a) (f : Fin 2 → Fin n → Fin K)
    (hf : ∀ k l, (univ.filter fun i => f 0 i = k ∧ f 1 i = l).card = a)
    (e u : Fin 2 → Fin n → ℝ) (hu : ∀ r i, u r i = e r i - (∑ s, e s i) / 2) (d : Fin n → ℝ) (hd : ∀ i, d i = e 0 i - e 1 i)
    (δ : Fin 2 → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, δ r i j) (x₁ x₂ N : ℝ)
    (h1 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / 2) = ∑ i, ∑ j with j ≠ i, (x₁ * (2 - 1) + x₂ * ((1 - 1 / 2) * q i j)))
    (h2 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / 2) ^ 2
      = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / 2) * q i j) + x₂ * (q i j * (1 - 2 / 2 + q i j / 2 ^ 2))))
    (hN : N = ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / 2) ^ 2 - x₁ * (q i j * (1 - q i j / 2)) - x₂ * (q i j * (1 - q i j / 2) ^ 2)))
    (m₁₁ m₁₀ m₀₁ m₀₀ A₁₁ A₁₀ A₀₁ A₀₀ : ℝ)
    (hm₁₁ : m₁₁ = (univ.filter fun p : Fin n × Fin n => f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2).card)
    (hm₁₀ : m₁₀ = (univ.filter fun p : Fin n × Fin n => f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 = f 1 p.2).card)
    (hm₀₁ : m₀₁ = (univ.filter fun p : Fin n × Fin n => f 0 p.1 = f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2).card)
    (hm₀₀ : m₀₀ = (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f 0 p.1 = f 0 p.2 ∧ f 1 p.1 = f 1 p.2).card)
    (h₁₁ : A₁₁ = (∑ p : Fin n × Fin n with f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2, d p.1 * d p.2) / m₁₁)
    (h₁₀ : A₁₀ = (∑ p : Fin n × Fin n with f 0 p.1 ≠ f 0 p.2 ∧ f 1 p.1 = f 1 p.2, d p.1 * d p.2) / m₁₀)
    (h₀₁ : A₀₁ = (∑ p : Fin n × Fin n with f 0 p.1 = f 0 p.2 ∧ f 1 p.1 ≠ f 1 p.2, d p.1 * d p.2) / m₀₁)
    (h₀₀ : A₀₀ = (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f 0 p.1 = f 0 p.2 ∧ f 1 p.1 = f 1 p.2, d p.1 * d p.2) / m₀₀) :
    (∑ i, ∑ j with j ≠ i, ((∑ r, δ r i j * u r i) * (∑ s, δ s i j * u s j)
        - x₁ * ∑ r, u r i * u r j - x₂ * ∑ r, δ r i j * (u r i * u r j))) / N = -(A₁₁ - A₁₀ - A₀₁ + A₀₀) / 2 ∧
    1 / N = 1 / m₁₁ + 1 / m₁₀ + 1 / m₀₁ + 1 / m₀₀ := by
  have hB : Balanced f a := by
    intro r s hrs k l
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · exact hf k l
    · rw [← hf l k]; exact congrArg Finset.card (Finset.filter_congr fun i _ => and_comm)
    · exact absurd rfl hrs
  -- the values on the four classes
  have dj : ∀ {r i j}, f r i = f r j → δ r i j = 0 := fun h => by rw [hδ, ite_eq_left h]
  have ds : ∀ {r i j}, f r i ≠ f r j → δ r i j = 1 := fun h => by rw [hδ, ite_eq_right h]
  have s1 := split_pairs (f := f 0) (f' := f 1) (g := fun _ _ => 1) (c₁₁ := -(x₁ + x₂)) (c₁₀ := 1 / 2 - x₁ - x₂ / 2)
    (c₀₁ := 1 / 2 - x₁ - x₂ / 2) (c₀₀ := -x₁) (φ := fun i j => q i j * (1 - q i j / 2) - (x₁ * (2 - 1) + x₂ * ((1 - 1 / 2) * q i j)))
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, ds h, ds h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, ds h, dj h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, dj h, ds h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, dj h, dj h']; ring)
  have s2 := split_pairs (f := f 0) (f' := f 1) (g := fun _ _ => 1) (c₁₁ := -(x₁ + x₂)) (c₁₀ := 1 / 4 - x₁ / 2 - x₂ / 4)
    (c₀₁ := 1 / 4 - x₁ / 2 - x₂ / 4) (c₀₀ := 0)
    (φ := fun i j => q i j * (1 - q i j / 2) ^ 2 - (x₁ * ((1 - 1 / 2) * q i j) + x₂ * (q i j * (1 - 2 / 2 + q i j / 2 ^ 2))))
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, ds h, ds h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, ds h, dj h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, dj h, ds h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, dj h, dj h']; ring)
  have s3 := split_pairs (f := f 0) (f' := f 1) (g := fun _ _ => 1) (c₁₁ := 0) (c₁₀ := 1 / 4 - x₁ / 2 - x₂ / 4)
    (c₀₁ := 1 / 4 - x₁ / 2 - x₂ / 4) (c₀₀ := 0)
    (φ := fun i j => q i j ^ 2 * (1 - q i j / 2) ^ 2 - x₁ * (q i j * (1 - q i j / 2)) - x₂ * (q i j * (1 - q i j / 2) ^ 2))
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, ds h, ds h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, ds h, dj h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, dj h, ds h']; ring)
    (fun i j h h' => by simp only [hq, Fin.sum_univ_two, dj h, dj h']; ring)
  have s4 := split_pairs (f := f 0) (f' := f 1) (g := fun i j => d i * d j) (c₁₁ := -(x₁ + x₂) / 2) (c₁₀ := 1 / 4 - x₁ / 2 - x₂ / 4)
    (c₀₁ := 1 / 4 - x₁ / 2 - x₂ / 4) (c₀₀ := -x₁ / 2)
    (φ := fun i j => (∑ r, δ r i j * u r i) * (∑ s, δ s i j * u s j) - x₁ * ∑ r, u r i * u r j - x₂ * ∑ r, δ r i j * (u r i * u r j))
    (fun i j h h' => by simp only [hd, hu, Fin.sum_univ_two, ds h, ds h']; ring)
    (fun i j h h' => by simp only [hd, hu, Fin.sum_univ_two, ds h, dj h']; ring)
    (fun i j h h' => by simp only [hd, hu, Fin.sum_univ_two, dj h, ds h']; ring)
    (fun i j h h' => by simp only [hd, hu, Fin.sum_univ_two, dj h, dj h']; ring)
  simp only [Finset.sum_sub_distrib (f := fun j => q _ j * (1 - q _ j / 2)),
    Finset.sum_sub_distrib (f := fun j => q _ j * (1 - q _ j / 2) ^ 2)] at s1 s2
  rw [Finset.sum_sub_distrib, h1, sub_self] at s1
  rw [Finset.sum_sub_distrib, h2, sub_self] at s2
  rw [← hN] at s3
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at s1 s2 s3
  have e10 : m₁₀ = m₀₁ := by
    rw [hm₁₀, hm₀₁]; exact_mod_cast classes_eq (b := K * a) (fun k => hB.te_card le_rfl 0 k) fun k => hB.te_card le_rfl 1 k
  rw [← hm₁₁, ← hm₁₀, ← hm₀₁, ← hm₀₀] at s1 s2 s3
  rw [← e10] at s1 s2 s3
  have Npos : 0 < N := by
    have eq' : ∀ i j, q i j = sep f i j := fun i j => by
      rw [hq, ← apart_sum]; exact Finset.sum_congr rfl fun r _ => hδ r i j
    simp only [eq'] at h1 h2 hN
    have := hB.norm_pos hK le_rfl ha (x₁ := x₁) (x₂ := x₂)
      (by simp only [sub_sub, Finset.sum_sub_distrib]; push_cast; exact sub_eq_zero.2 h1)
      (by simp only [sub_sub, Finset.sum_sub_distrib]; push_cast; exact sub_eq_zero.2 h2)
    push_cast at this
    rwa [hN]
  have r1 : (x₁ + x₂) * m₁₁ = N := by linarith
  have r2 : x₁ * m₀₀ = N := by linarith
  have r3 : (1 / 4 - x₁ / 2 - x₂ / 4) * (2 * m₁₀) = N := by linarith
  have n1 : m₁₁ ≠ 0 := fun h => Npos.ne' (by rw [← r1, h, mul_zero])
  have n2 : m₀₀ ≠ 0 := fun h => Npos.ne' (by rw [← r2, h, mul_zero])
  have n3 : m₁₀ ≠ 0 := fun h => Npos.ne' (by rw [← r3, h, mul_zero, mul_zero])
  have N0 := Npos.ne'
  have t1 : (x₁ + x₂) / N = 1 / m₁₁ := by rw [div_eq_div_iff N0 n1, one_mul, r1]
  have t2 : x₁ / N = 1 / m₀₀ := by rw [div_eq_div_iff N0 n2, one_mul, r2]
  have t3 : (1 / 4 - x₁ / 2 - x₂ / 4) / N = 1 / (2 * m₁₀) := by rw [div_eq_div_iff N0 (mul_ne_zero two_ne_zero n3), one_mul, r3]
  constructor
  · rw [s4, h₁₁, h₁₀, h₀₁, h₀₀, ← e10]
    have r0 : ∀ S₁₁ S₁₀ S₀₁ S₀₀ : ℝ, (-(x₁ + x₂) / 2 * S₁₁ + (1 / 4 - x₁ / 2 - x₂ / 4) * S₁₀ + (1 / 4 - x₁ / 2 - x₂ / 4) * S₀₁ + -x₁ / 2 * S₀₀) / N
        = -((x₁ + x₂) / N) / 2 * S₁₁ + (1 / 4 - x₁ / 2 - x₂ / 4) / N * S₁₀ + (1 / 4 - x₁ / 2 - x₂ / 4) / N * S₀₁ - x₁ / N / 2 * S₀₀ :=
      fun S₁₁ S₁₀ S₀₁ S₀₀ => by ring
    rw [r0, t1, t2, t3]
    field_simp
    ring
  · have r4 : 1 / N = (x₁ + x₂) / N + 4 * ((1 / 4 - x₁ / 2 - x₂ / 4) / N) + x₁ / N := by ring
    rw [r4, t1, t2, t3, ← e10]
    field_simp
    ring

end DoubleDifference
