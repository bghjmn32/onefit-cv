import DoubleDifference.HeadlineSameReading
import DoubleDifference.HeadlineTwoRounds
/-! # The two-way table of the loss differences

For two rounds let `d i` be the difference of the two losses of the row `i`. The rows are laid out in the `K × K` table of their two folds. The mean
square within the cells minus the mean square of the interaction is a sum over ordered pairs of rows, and it is the double difference. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip svar)

namespace DoubleDifference

section Squares

/-- Squares around the mean. -/
lemma sum_centred_sq {β : Type*} (S : Finset β) (v : β → ℝ) {m : ℝ} (hm : (S.card : ℝ) = m) (h0 : m ≠ 0) :
    ∑ i ∈ S, (v i - (∑ j ∈ S, v j) / m) ^ 2 = ∑ i ∈ S, v i ^ 2 - (∑ j ∈ S, v j) ^ 2 / m := by
  have e : ∀ i, (v i - (∑ j ∈ S, v j) / m) ^ 2 = v i ^ 2 - 2 * ((∑ j ∈ S, v j) / m) * v i + ((∑ j ∈ S, v j) / m) ^ 2 := fun i => by ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hm]
  field_simp
  ring

/-- The squares of the interaction in a square table. -/
lemma interaction_sq {K : ℕ} (hK : (K : ℝ) ≠ 0) (m : Fin K → Fin K → ℝ) :
    ∑ k, ∑ l, (m k l - (∑ l', m k l') / K - (∑ k', m k' l) / K + (∑ k', ∑ l', m k' l') / K ^ 2) ^ 2
      = ∑ k, ∑ l, m k l ^ 2 - (∑ k, (∑ l, m k l) ^ 2) / K - (∑ l, (∑ k, m k l) ^ 2) / K + (∑ k, ∑ l, m k l) ^ 2 / K ^ 2 := by
  have c : (((univ : Finset (Fin K)).card : ℕ) : ℝ) = K := by rw [Finset.card_univ, Fintype.card_fin]
  have s1 : ∀ k, ∑ l, (m k l - (∑ l', m k l') / K - (∑ k', m k' l) / K + (∑ k', ∑ l', m k' l') / K ^ 2) ^ 2
      = ∑ l, (m k l - (∑ k', m k' l) / K) ^ 2 - (∑ l, m k l - (∑ k', ∑ l', m k' l') / K) ^ 2 / K := fun k => by
    have e1 : ∑ l, (m k l - (∑ k', m k' l) / K) = ∑ l, m k l - (∑ k', ∑ l', m k' l') / K := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm (f := fun l k' => m k' l)]
    have e2 := sum_centred_sq univ (fun l => m k l - (∑ k', m k' l) / K) c hK
    rw [e1] at e2
    rw [← e2]
    exact Finset.sum_congr rfl fun l _ => by congr 1; field_simp; ring
  have s2 : ∑ k, ∑ l, (m k l - (∑ k', m k' l) / K) ^ 2 = ∑ k, ∑ l, m k l ^ 2 - (∑ l, (∑ k, m k l) ^ 2) / K := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => sum_centred_sq univ (fun k => m k l) c hK, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_comm (f := fun l k => m k l ^ 2)]
  have s3 := sum_centred_sq univ (fun k => ∑ l, m k l) c hK
  rw [Finset.sum_congr rfl fun k _ => s1 k, Finset.sum_sub_distrib, ← Finset.sum_div, s2, s3]
  field_simp
  ring

/-- Squares of the sums over the fibres of a map, as a sum over ordered pairs. -/
lemma fibre_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (g : ι → κ) (d : ι → ℝ) :
    ∑ k, (∑ i with g i = k, d i) ^ 2 = ∑ i, ∑ j, (if g i = g j then 1 else 0) * (d i * d j) := by
  have e : ∀ k, (∑ i with g i = k, d i) ^ 2 = ∑ i with g i = k, ∑ j, (if g i = g j then 1 else 0) * (d i * d j) := fun k => by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi' := (Finset.mem_filter.1 hi).2
    by_cases h : g j = k
    · rw [ite_eq_left h, ite_eq_left (hi'.trans h.symm), one_mul]
    · rw [ite_eq_right h, ite_eq_right fun e => h (e.symm.trans hi'), zero_mul]
  rw [Finset.sum_congr rfl fun k _ => e k]
  exact Finset.sum_fiberwise _ _ _

end Squares

section Table
variable {K a n : ℕ} {f f' : Fin n → Fin K}

/-- The two mean squares in terms of the sums over cells, rows and columns of the table. -/
lemma table_squares (hK : 2 ≤ K) (ha : 2 ≤ a) (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) (d : Fin n → ℝ)
    {c : Fin K → Fin K → ℝ} (hc : ∀ k l, c k l = (∑ i with f i = k ∧ f' i = l, d i) / a) :
    ((K : ℝ) - 1) ^ 2 * ((∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d i - c k l) ^ 2) / (a - 1) / 2) / K ^ 2
      - a * (∑ k, ∑ l, (c k l - (∑ l', c k l') / K - (∑ k', c k' l) / K + (∑ k', ∑ l', c k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2)
      = ((K : ℝ) - 1) ^ 2 / (2 * K ^ 2 * (a - 1)) * ∑ i, d i ^ 2
        - (((K : ℝ) - 1) ^ 2 / (2 * K ^ 2 * (a * (a - 1))) + 1 / (2 * a)) * ∑ p : Fin K × Fin K, (∑ i with (f i, f' i) = p, d i) ^ 2
        + 1 / (2 * (K * a)) * ∑ k, (∑ i with f i = k, d i) ^ 2 + 1 / (2 * (K * a)) * ∑ l, (∑ i with f' i = l, d i) ^ 2
        - 1 / (2 * (K * (K * a))) * (∑ i, d i) ^ 2 := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hK1 : (K : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                                   linarith
  have ha1 : (a : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ a := by exact_mod_cast ha
                                   linarith
  have ep : ∀ k l, (univ.filter fun i => (f i, f' i) = (k, l)) = univ.filter fun i => f i = k ∧ f' i = l := fun k l =>
    Finset.filter_congr fun i _ => Prod.mk_inj
  have eC : ∑ p : Fin K × Fin K, (∑ i with (f i, f' i) = p, d i) ^ 2 = ∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, d i) ^ 2 := by
    rw [Fintype.sum_prod_type]; simp only [ep]
  have e1 : ∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d i - c k l) ^ 2)
      = ∑ i, d i ^ 2 - (∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, d i) ^ 2) / a := by
    have t : ∀ k l, (∑ i with f i = k ∧ f' i = l, (d i - c k l) ^ 2)
        = (∑ i with f i = k ∧ f' i = l, d i ^ 2) - (∑ i with f i = k ∧ f' i = l, d i) ^ 2 / a := fun k l => by
      rw [hc]; exact sum_centred_sq _ d (by rw [hf]) ha0
    have t2 : ∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, d i ^ 2) = ∑ i, d i ^ 2 := by
      rw [← Finset.sum_fiberwise univ (fun i => (f i, f' i)) fun i => d i ^ 2, Fintype.sum_prod_type]
      simp only [ep]
    simp only [t, Finset.sum_sub_distrib, t2, Finset.sum_div]
  have r1 : ∀ k, ∑ l, (∑ i with f i = k ∧ f' i = l, d i) = ∑ i with f i = k, d i := fun k => by
    rw [← Finset.sum_fiberwise (univ.filter fun i => f i = k) f' d]
    simp only [Finset.filter_filter]
  have r2 : ∀ l, ∑ k, (∑ i with f i = k ∧ f' i = l, d i) = ∑ i with f' i = l, d i := fun l => by
    rw [← Finset.sum_fiberwise (univ.filter fun i => f' i = l) f d]
    simp only [Finset.filter_filter]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr (Finset.filter_congr fun i _ => and_comm) fun _ _ => rfl
  have r3 : ∑ k, (∑ i with f i = k, d i) = ∑ i, d i := Finset.sum_fiberwise _ _ _
  have e2 := interaction_sq hK0 c
  have q1 : ∑ k, ∑ l, c k l ^ 2 = (∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, d i) ^ 2) / a ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by rw [hc, div_pow]
  have q2 : ∀ k, ∑ l, c k l = (∑ i with f i = k, d i) / a := fun k => by simp only [hc]; rw [← Finset.sum_div, r1]
  have q3 : ∀ l, ∑ k, c k l = (∑ i with f' i = l, d i) / a := fun l => by simp only [hc]; rw [← Finset.sum_div, r2]
  have q4 : ∑ k, ∑ l, c k l = (∑ i, d i) / a := by simp only [q2]; rw [← Finset.sum_div, r3]
  rw [e2, q1, q4]
  simp only [q2, q3, div_pow, ← Finset.sum_div]
  rw [e1, eC]
  field_simp
  ring

/-- The difference of the two mean squares as a sum over the ordered pairs of different rows. -/
theorem table_form (hK : 2 ≤ K) (ha : 2 ≤ a) (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) (d : Fin n → ℝ)
    {c : Fin K → Fin K → ℝ} (hc : ∀ k l, c k l = (∑ i with f i = k ∧ f' i = l, d i) / a) :
    ((K : ℝ) - 1) ^ 2 * ((∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d i - c k l) ^ 2) / (a - 1) / 2) / K ^ 2
      - a * (∑ k, ∑ l, (c k l - (∑ l', c k l') / K - (∑ k', c k' l) / K + (∑ k', ∑ l', c k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2)
      = -1 / (2 * (K * (K * a))) * (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2, d p.1 * d p.2)
        + (K - 1) / (2 * (K * (K * a))) * (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2, d p.1 * d p.2)
        + (K - 1) / (2 * (K * (K * a))) * (∑ p : Fin n × Fin n with f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2, d p.1 * d p.2)
        + -((K - 1) ^ 2 * a) / (2 * (K * (K * a)) * (a - 1))
          * (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2, d p.1 * d p.2) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have ha1 : (a : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ a := by exact_mod_cast ha
                                   linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ((K : ℝ) - 1) ^ 2 / (2 * K ^ 2 * (a - 1)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ((K : ℝ) - 1) ^ 2 / (2 * K ^ 2 * (a * (a - 1))) + 1 / (2 * a) := ⟨_, rfl⟩
  let φ : Fin n → Fin n → ℝ := fun i j => (-β * (if (f i, f' i) = (f j, f' j) then 1 else 0) + 1 / (2 * (K * a)) * (if f i = f j then 1 else 0)
    + 1 / (2 * (K * a)) * (if f' i = f' j then 1 else 0) - 1 / (2 * (K * (K * a)))) * (d i * d j)
  have s := split_pairs (f := f) (f' := f') (g := fun i j => d i * d j) (φ := φ) (c₁₁ := -1 / (2 * (K * (K * a))))
    (c₁₀ := (K - 1) / (2 * (K * (K * a)))) (c₀₁ := (K - 1) / (2 * (K * (K * a)))) (c₀₀ := -((K - 1) ^ 2 * a) / (2 * (K * (K * a)) * (a - 1)))
    (fun i j h h' => by simp only [φ, Prod.mk_inj, h, h', false_and, ite_false]; ring)
    (fun i j h h' => by simp only [φ, Prod.mk_inj, h, h', false_and, ite_false, ite_true]; field_simp; ring)
    (fun i j h h' => by simp only [φ, Prod.mk_inj, h, h', and_false, ite_false, ite_true]; field_simp; ring)
    (fun i j h h' => by simp only [φ, h, h', ite_true, hβ]; field_simp; ring)
  have s0 : ∑ i, ∑ j, φ i j = ∑ i, ∑ j with j ≠ i, φ i j + ∑ i, φ i i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_ne' univ i, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have s1 : ∑ i, φ i i = -α * ∑ i, d i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [φ, ite_true, hα, hβ]; field_simp; ring
  have s2 : ∑ i, ∑ j, φ i j = -β * ∑ p : Fin K × Fin K, (∑ i with (f i, f' i) = p, d i) ^ 2 + 1 / (2 * (K * a)) * ∑ k, (∑ i with f i = k, d i) ^ 2
      + 1 / (2 * (K * a)) * ∑ l, (∑ i with f' i = l, d i) ^ 2 - 1 / (2 * (K * (K * a))) * (∑ i, d i) ^ 2 := by
    rw [fibre_sq (fun i => (f i, f' i)) d, fibre_sq f d, fibre_sq f' d, sq (∑ i, d i), Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [φ]; ring
  rw [table_squares hK ha hf d hc, ← hα, ← hβ, ← s]
  linarith

/-- The numbers of ordered pairs of different rows in the four classes. -/
theorem class_counts (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) (hf1 : ∀ k, (univ.filter fun i => f i = k).card = K * a)
    (hf2 : ∀ l, (univ.filter fun i => f' i = l).card = K * a) (hn : n = K * (K * a)) :
    ((univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2).card : ℝ) = K * (K * a) * ((K - 1) ^ 2 * a) ∧
    ((univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2).card : ℝ) = K * (K * a) * ((K - 1) * a) ∧
    ((univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2).card : ℝ) = K * (K * a) * ((K - 1) * a) ∧
    ((univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2).card : ℝ) = K * (K * a) * (a - 1) := by
  have hnr : (n : ℝ) = K * (K * a) := by rw [hn]; push_cast; ring
  have off : ∀ (g : Fin n → Fin n → Prop) [∀ i j, Decidable (g i j)] (m : ℕ), (∀ i, g i i) → (∀ i, (univ.filter fun j => g i j).card = m) →
      ∑ i, ∑ j with j ≠ i, (if g i j then (1 : ℝ) else 0) = n * (m - 1) := by
    intro g _ m h0 h1
    have t : ∀ i, ∑ j with j ≠ i, (if g i j then (1 : ℝ) else 0) = m - 1 := fun i => by
      have e : ∑ j, (if g i j then (1 : ℝ) else 0) = m := by rw [← h1 i, Finset.card_filter]; push_cast; rfl
      rw [Finset.filter_ne' univ i, ← e, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left (h0 i)]; ring
    rw [Finset.sum_congr rfl fun i _ => t i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c0 := off (fun i j => f j = f i ∧ f' j = f' i) a (fun i => ⟨rfl, rfl⟩) fun i => hf _ _
  have c1 := off (fun i j => f j = f i) (K * a) (fun i => rfl) fun i => hf1 _
  have c2 := off (fun i j => f' j = f' i) (K * a) (fun i => rfl) fun i => hf2 _
  have c3 := off (fun _ _ => True) n (fun i => trivial) fun i => by simp
  rw [split_pairs (f := f) (f' := f') (g := fun _ _ => 1) (c₁₁ := 0) (c₁₀ := 0) (c₀₁ := 0) (c₀₀ := 1)
    (fun i j h h' => by simp [Ne.symm h]) (fun i j h h' => by simp [Ne.symm h]) (fun i j h h' => by simp [Ne.symm h'])
    (fun i j h h' => by simp [h, h'])] at c0
  rw [split_pairs (f := f) (f' := f') (g := fun _ _ => 1) (c₁₁ := 0) (c₁₀ := 0) (c₀₁ := 1) (c₀₀ := 1)
    (fun i j h h' => by simp [Ne.symm h]) (fun i j h h' => by simp [Ne.symm h]) (fun i j h h' => by simp [h])
    (fun i j h h' => by simp [h])] at c1
  rw [split_pairs (f := f) (f' := f') (g := fun _ _ => 1) (c₁₁ := 0) (c₁₀ := 1) (c₀₁ := 0) (c₀₀ := 1)
    (fun i j h h' => by simp [Ne.symm h']) (fun i j h h' => by simp [h']) (fun i j h h' => by simp [Ne.symm h'])
    (fun i j h h' => by simp [h'])] at c2
  rw [split_pairs (f := f) (f' := f') (g := fun _ _ => 1) (c₁₁ := 1) (c₁₀ := 1) (c₀₁ := 1) (c₀₀ := 1)
    (fun i j h h' => by simp) (fun i j h h' => by simp) (fun i j h h' => by simp) (fun i j h h' => by simp)] at c3
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, zero_mul, one_mul, zero_add] at c0 c1 c2 c3
  rw [hnr] at c0 c1 c2 c3
  push_cast at c0 c1 c2 c3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination c3 - c1 - c2 + c0
  · linear_combination c2 - c0
  · linear_combination c1 - c0
  · linear_combination c0

/-- Folds have `K a` rows, and there are `K (K a)` rows in all. -/
lemma pair_sizes (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) :
    (∀ k, (univ.filter fun i => f i = k).card = K * a) ∧ (∀ l, (univ.filter fun i => f' i = l).card = K * a) ∧ n = K * (K * a) := by
  have s1 : ∀ k, (univ.filter fun i => f i = k).card = K * a := fun k => by
    rw [Finset.card_eq_sum_card_fiberwise (f := f') (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    simp only [Finset.filter_filter, hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have s2 : ∀ l, (univ.filter fun i => f' i = l).card = K * a := fun l => by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    simp only [Finset.filter_filter, and_comm (a := f' _ = l), hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨s1, s2, ?_⟩
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := f) (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  simpa only [s1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using this

end Table

section Mean

/-- The sum over a finite set of functions with the same mean. -/
lemma sum_mean {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset β} {g : β → Ω → ℝ} {c : ℝ}
    (hg : ∀ p ∈ S, Integrable (g p) μ) (hc : ∀ p ∈ S, ∫ ω, g p ω ∂μ = c) :
    Integrable (fun ω => ∑ p ∈ S, g p ω) μ ∧ ∫ ω, ∑ p ∈ S, g p ω ∂μ = S.card * c :=
  ⟨integrable_finsetSum _ hg, by rw [integral_finsetSum _ hg, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]⟩

/-- The integral of a combination of four functions. -/
lemma integral_lin4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g₁ g₂ g₃ g₄ : Ω → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ)
    (h₃ : Integrable g₃ μ) (h₄ : Integrable g₄ μ) (c₁ c₂ c₃ c₄ : ℝ) :
    Integrable (fun ω => c₁ * g₁ ω + c₂ * g₂ ω + c₃ * g₃ ω + c₄ * g₄ ω) μ ∧ ∫ ω, (c₁ * g₁ ω + c₂ * g₂ ω + c₃ * g₃ ω + c₄ * g₄ ω) ∂μ
      = c₁ * ∫ ω, g₁ ω ∂μ + c₂ * ∫ ω, g₂ ω ∂μ + c₃ * ∫ ω, g₃ ω ∂μ + c₄ * ∫ ω, g₄ ω ∂μ := by
  have i2 : Integrable (fun ω => c₁ * g₁ ω + c₂ * g₂ ω) μ := (h₁.const_mul c₁).add (h₂.const_mul c₂)
  have i3 : Integrable (fun ω => c₁ * g₁ ω + c₂ * g₂ ω + c₃ * g₃ ω) μ := i2.add (h₃.const_mul c₃)
  refine ⟨i3.add (h₄.const_mul c₄), ?_⟩
  rw [integral_add i3 (h₄.const_mul c₄), integral_add i2 (h₃.const_mul c₃), integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)]
  simp only [integral_const_mul]

/-- **The mean of the table** for random differences whose mean products depend only on which of the two rounds separate the two rows. -/
theorem table_mean_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K a n : ℕ} {f f' : Fin n → Fin K} (hK : 2 ≤ K) (ha : 2 ≤ a)
    (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) {d : Fin n → Ω → ℝ} {A B γ : ℝ}
    (hM : ∀ i j, i ≠ j → Integrable (fun ω => d i ω * d j ω) μ ∧ ∫ ω, d i ω * d j ω ∂μ
      = A + B * ((if f i = f j then 0 else 1) + if f' i = f' j then 0 else 1)
        - 2 * γ * ((if f i = f j then 0 else 1) * if f' i = f' j then 0 else 1))
    {c : Ω → Fin K → Fin K → ℝ} (hc : ∀ ω k l, c ω k l = (∑ i with f i = k ∧ f' i = l, d i ω) / a) {W : Ω → ℝ}
    (hW : ∀ ω, W ω = ((K : ℝ) - 1) ^ 2 * ((∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d i ω - c ω k l) ^ 2) / (a - 1) / 2) / K ^ 2
      - a * (∑ k, ∑ l, (c ω k l - (∑ l', c ω k l') / K - (∑ k', c ω k' l) / K + (∑ k', ∑ l', c ω k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2)) :
    Integrable W μ ∧ ∫ ω, W ω ∂μ = ((K - 1) * (K * a) - (K * a - a) : ℕ) * γ := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have ha1 : (a : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ a := by exact_mod_cast ha
                                   linarith
  have eW : W = fun ω => _ := funext fun ω => (hW ω).trans (table_form hK ha hf (fun i => d i ω) (hc ω))
  obtain ⟨a1, a1'⟩ := sum_mean (μ := μ) (c := A + 2 * B - 2 * γ)
    (S := univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2) (g := fun p ω => d p.1 ω * d p.2 ω)
    (fun p hp => (hM p.1 p.2 fun e => (Finset.mem_filter.1 hp).2.1 (by rw [e])).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      rw [(hM p.1 p.2 fun e => hp'.1 (by rw [e])).2, ite_eq_right hp'.1, ite_eq_right hp'.2]; ring)
  obtain ⟨a2, a2'⟩ := sum_mean (μ := μ) (c := A + B)
    (S := univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2) (g := fun p ω => d p.1 ω * d p.2 ω)
    (fun p hp => (hM p.1 p.2 fun e => (Finset.mem_filter.1 hp).2.1 (by rw [e])).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      rw [(hM p.1 p.2 fun e => hp'.1 (by rw [e])).2, ite_eq_right hp'.1, ite_eq_left hp'.2]; ring)
  obtain ⟨a3, a3'⟩ := sum_mean (μ := μ) (c := A + B)
    (S := univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2) (g := fun p ω => d p.1 ω * d p.2 ω)
    (fun p hp => (hM p.1 p.2 fun e => (Finset.mem_filter.1 hp).2.2 (by rw [e])).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      rw [(hM p.1 p.2 fun e => hp'.2 (by rw [e])).2, ite_eq_left hp'.1, ite_eq_right hp'.2]; ring)
  obtain ⟨a4, a4'⟩ := sum_mean (μ := μ) (c := A)
    (S := univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2) (g := fun p ω => d p.1 ω * d p.2 ω)
    (fun p hp => (hM p.1 p.2 (Finset.mem_filter.1 hp).2.1).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      rw [(hM p.1 p.2 hp'.1).2, ite_eq_left hp'.2.1, ite_eq_left hp'.2.2]; ring)
  obtain ⟨z1, z2, z3⟩ := pair_sizes hf
  obtain ⟨n1, n2, n3, n4⟩ := class_counts hf z1 z2 z3
  rw [n1] at a1'
  rw [n2] at a2'
  rw [n3] at a3'
  rw [n4] at a4'
  obtain ⟨v1, v2⟩ := integral_lin4 a1 a2 a3 a4 (-1 / (2 * ((K : ℝ) * (K * a)))) (((K : ℝ) - 1) / (2 * (K * (K * a))))
    (((K : ℝ) - 1) / (2 * (K * (K * a)))) (-(((K : ℝ) - 1) ^ 2 * a) / (2 * (K * (K * a)) * (a - 1)))
  rw [eW]
  refine ⟨v1, v2.trans ?_⟩
  rw [a1', a2', a3', a4', shared_cast (by omega)]
  field_simp
  ring

/-- Row effects and column effects of the table leave both mean squares unchanged. -/
lemma table_shift {K a n : ℕ} {f f' : Fin n → Fin K} (hK0 : (K : ℝ) ≠ 0) (ha0 : (a : ℝ) ≠ 0)
    (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a) {d D : Fin n → ℝ} (x y : Fin K → ℝ) (hd : ∀ i, d i = D i + x (f i) + y (f' i))
    {c c' : Fin K → Fin K → ℝ} (hc : ∀ k l, c k l = (∑ i with f i = k ∧ f' i = l, d i) / a)
    (hc' : ∀ k l, c' k l = (∑ i with f i = k ∧ f' i = l, D i) / a) :
    (∀ k l, ∑ i with f i = k ∧ f' i = l, (d i - c k l) ^ 2 = ∑ i with f i = k ∧ f' i = l, (D i - c' k l) ^ 2) ∧
    ∀ k l, c k l - (∑ l', c k l') / K - (∑ k', c k' l) / K + (∑ k', ∑ l', c k' l') / K ^ 2
      = c' k l - (∑ l', c' k l') / K - (∑ k', c' k' l) / K + (∑ k', ∑ l', c' k' l') / K ^ 2 := by
  have e : ∀ k l, c k l = c' k l + x k + y l := fun k l => by
    rw [hc, hc', Finset.sum_congr rfl fun i hi => show d i = D i + (x k + y l) by
      rw [hd, (Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2, add_assoc], Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hf]
    field_simp
    ring
  refine ⟨fun k l => Finset.sum_congr rfl fun i hi => ?_, fun k l => ?_⟩
  · rw [e, hd, (Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2]; ring
  · simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    field_simp
    ring

variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K R a n : ℕ} {f : Fin R → Fin n → Fin K} {r s : Fin R}

/-- The mean of the table of two rounds of cross-validation with one common seed. -/
theorem table_mean (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hK : 2 ≤ K) (ha : 2 ≤ a) (hrs : r ≠ s)
    {c : (Fin n → Z) × 𝒰 → Fin K → Fin K → ℝ}
    (hc : ∀ ω k l, c ω k l = (∑ i with f r i = k ∧ f s i = l, (ls T f r i ω - ls T f s i ω)) / a) {W : (Fin n → Z) × 𝒰 → ℝ}
    (hW : ∀ ω, W ω = ((K : ℝ) - 1) ^ 2
      * ((∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (ls T f r i ω - ls T f s i ω - c ω k l) ^ 2) / (a - 1) / 2) / K ^ 2
        - a * (∑ k, ∑ l, (c ω k l - (∑ l', c ω k l') / K - (∑ k', c ω k' l) / K + (∑ k', ∑ l', c ω k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2)) :
    Integrable W ((Measure.pi fun _ => P).prod ν) ∧ ∫ ω, W ω ∂(Measure.pi fun _ => P).prod ν
      = ((K - 1) * (K * a) - (K * a - a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := by
  have hc2 : ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a := hf r s hrs
  obtain ⟨F, hF⟩ : ∃ F : Fin 2 → Fin n → Fin K, F = ![f r, f s] := ⟨_, rfl⟩
  have F0 : F 0 = f r := by rw [hF]; rfl
  have F1 : F 1 = f s := by rw [hF]; rfl
  have hB : Balanced F a := by
    intro t t' htt k l
    unfold cell
    fin_cases t <;> fin_cases t'
    · exact absurd rfl htt
    · show (univ.filter fun j => F 0 j = k ∧ F 1 j = l).card = a
      rw [F0, F1]; exact hc2 k l
    · show (univ.filter fun j => F 1 j = k ∧ F 0 j = l).card = a
      rw [F0, F1, ← hc2 l k]
      exact congrArg Finset.card (Finset.filter_congr fun j _ => and_comm)
    · exact absurd rfl htt
  have l0 : ∀ i ω, ls T F 0 i ω = ls T f r i ω := fun i ω => by unfold ls tr; rw [F0]
  have l1 : ∀ i ω, ls T F 1 i ω = ls T f s i ω := fun i ω => by unfold ls tr; rw [F1]
  have ap0 : ∀ i j, apart F i j 0 = if f r i = f r j then 0 else 1 := fun i j => by unfold apart; rw [F0]
  have ap1 : ∀ i j, apart F i j 1 = if f s i = f s j then 0 else 1 := fun i j => by unfold apart; rw [F1]
  obtain ⟨A, B, hM⟩ := diff_moments h hB
  simp only [l0, l1, ap0, ap1] at hM
  exact table_mean_of hK ha hc2 hM hc hW

end Mean

end DoubleDifference
