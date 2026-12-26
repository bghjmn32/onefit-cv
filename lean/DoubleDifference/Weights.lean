import DoubleDifference.Plan
/-! # The two weights of the quadratic form

For two rows `i ≠ j` let `q` be the number of rounds in which they lie in different folds. The form with weights `x₁`, `x₂` has squared
length `sizeAt R q x₁ x₂`. Under the two linear conditions on the weights the normalising constant `N` is the sum of these squared lengths.
In a balanced plan `N` is positive, and exactly one pair of weights satisfies the two conditions. -/

open Finset

namespace DoubleDifference

section Size
variable {R t : ℕ} {x₁ x₂ y : ℝ}

/-- The squared length of the form at a pair with `t` separating rounds; `y = t` for the form itself, `y = 0` for its homogeneous part. -/
noncomputable def sizeAt (R t : ℕ) (y x₁ x₂ : ℝ) : ℝ :=
  (t - 1) * (x₁ + x₂) ^ 2 + (R - t - 1) * x₁ ^ 2 + ((1 - t / R) * (y - x₂) - x₁) ^ 2

lemma sizeAt_expand (hR : (R : ℝ) ≠ 0) (y : ℝ) : sizeAt R t y x₁ x₂
    = y ^ 2 * (1 - t / R) ^ 2 - 2 * x₁ * (y * (1 - t / R)) - 2 * x₂ * (y * (1 - t / R) ^ 2)
      + x₁ ^ 2 * (R - 1) + 2 * x₁ * x₂ * ((1 - 1 / R) * t) + x₂ ^ 2 * (t * (1 - 2 / R + t / R ^ 2)) := by
  unfold sizeAt; field_simp; ring

lemma sizeAt_nonneg (hR : 1 ≤ R) (ht : t ≤ R) (hy : t = 0 → y = 0) : 0 ≤ sizeAt R t y x₁ x₂ := by
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR1 : (R : ℝ) ≠ 0 := by positivity
  unfold sizeAt
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [hy rfl]
    have : ((0 : ℕ) - 1 : ℝ) * (x₁ + x₂) ^ 2 + (R - (0 : ℕ) - 1) * x₁ ^ 2 + ((1 - (0 : ℕ) / R) * (0 - x₂) - x₁) ^ 2 = (R - 1) * x₁ ^ 2 := by
      push_cast; ring
    rw [this]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · rcases Nat.lt_or_ge t R with h1 | h1
    · have a1 : (1 : ℝ) ≤ t := by exact_mod_cast h0
      have a2 : (t : ℝ) + 1 ≤ R := by exact_mod_cast h1
      have := mul_nonneg (show (0 : ℝ) ≤ t - 1 by linarith) (sq_nonneg (x₁ + x₂))
      have := mul_nonneg (show (0 : ℝ) ≤ R - t - 1 by linarith) (sq_nonneg x₁)
      positivity
    · obtain rfl : t = R := le_antisymm ht h1
      have : ((t : ℝ) - 1) * (x₁ + x₂) ^ 2 + (t - t - 1) * x₁ ^ 2 + ((1 - t / t) * (y - x₂) - x₁) ^ 2 = (t - 1) * (x₁ + x₂) ^ 2 := by
        rw [div_self hR1]; ring
      rw [this]
      exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Two separating rounds: the length vanishes only if `x₁ + x₂ = 0`. -/
lemma sizeAt_two (ht : 2 ≤ t) (htR : t ≤ R) (h : sizeAt R t y x₁ x₂ = 0) : x₁ + x₂ = 0 := by
  have a1 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hR1 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  unfold sizeAt at h
  rcases Nat.lt_or_ge t R with h1 | h1
  · have a2 : (t : ℝ) + 1 ≤ R := by exact_mod_cast h1
    have b1 := mul_nonneg (show (0 : ℝ) ≤ t - 1 by linarith) (sq_nonneg (x₁ + x₂))
    have b2 := mul_nonneg (show (0 : ℝ) ≤ R - t - 1 by linarith) (sq_nonneg x₁)
    have b3 := sq_nonneg ((1 - t / R) * (y - x₂) - x₁)
    have : ((t : ℝ) - 1) * (x₁ + x₂) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  · obtain rfl : t = R := le_antisymm htR h1
    have e : ((t : ℝ) - 1) * (x₁ + x₂) ^ 2 + (t - t - 1) * x₁ ^ 2 + ((1 - t / t) * (y - x₂) - x₁) ^ 2 = (t - 1) * (x₁ + x₂) ^ 2 := by
      rw [div_self hR1]; ring
    rw [e] at h
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- Two joining rounds: the length vanishes only if `x₁ = 0`. -/
lemma sizeAt_joined (htR : t + 2 ≤ R) (hy : t = 0 → y = 0) (h : sizeAt R t y x₁ x₂ = 0) : x₁ = 0 := by
  have a2 : (t : ℝ) + 2 ≤ R := by exact_mod_cast htR
  unfold sizeAt at h
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [hy rfl] at h
    have e : ((0 : ℕ) - 1 : ℝ) * (x₁ + x₂) ^ 2 + (R - (0 : ℕ) - 1) * x₁ ^ 2 + ((1 - (0 : ℕ) / R) * (0 - x₂) - x₁) ^ 2 = (R - 1) * x₁ ^ 2 := by
      push_cast; ring
    rw [e] at h
    push_cast at a2
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  · have a1 : (1 : ℝ) ≤ t := by exact_mod_cast h0
    have b1 := mul_nonneg (show (0 : ℝ) ≤ t - 1 by linarith) (sq_nonneg (x₁ + x₂))
    have b2 := mul_nonneg (show (0 : ℝ) ≤ R - t - 1 by linarith) (sq_nonneg x₁)
    have b3 := sq_nonneg ((1 - t / R) * (y - x₂) - x₁)
    have : ((R : ℝ) - t - 1) * x₁ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact pow_eq_zero_iff two_ne_zero |>.1 h

end Size

section Pairs
variable {K R a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}

/-- The number of rounds that put two rows into different folds. -/
def sep (f : Fin R → ι → Fin K) (i j : ι) : ℕ := (univ.filter fun r => f r i ≠ f r j).card

omit [Fintype ι] [DecidableEq ι] in
lemma sep_le (i j : ι) : sep f i j ≤ R := by
  unfold sep; exact (Finset.card_le_univ _).trans (by simp)

omit [DecidableEq ι] in
/-- A balanced plan has a pair of rows that two rounds join, a pair that two rounds separate, and a pair that one round joins and one separates. -/
lemma Balanced.pairs (h : Balanced f a) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) :
    (∃ i j, j ≠ i ∧ sep f i j + 2 ≤ R) ∧ (∃ i j, j ≠ i ∧ 2 ≤ sep f i j) ∧ ∃ i j, j ≠ i ∧ 1 ≤ sep f i j ∧ sep f i j + 1 ≤ R := by
  let r : Fin R := ⟨0, by omega⟩
  let s : Fin R := ⟨1, by omega⟩
  have hrs : r ≠ s := fun e => by have := congrArg Fin.val e; simp [r, s] at this
  let k : Fin K := ⟨0, by omega⟩
  let l : Fin K := ⟨1, by omega⟩
  have hkl : k ≠ l := fun e => by have := congrArg Fin.val e; simp [k, l] at this
  have cR : Fintype.card (Fin R) = R := Fintype.card_fin R
  have key : ∀ i j, (univ.filter fun r => f r i ≠ f r j).card + (univ.filter fun r => ¬ f r i ≠ f r j).card = R := fun i j => by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, cR]
  obtain ⟨i₀, hi₀, j₀, hj₀, hne⟩ := Finset.one_lt_card.1 (show 1 < (cell f r s k k).card by rw [h r s hrs]; omega)
  obtain ⟨i₁, hi₁⟩ : (cell f r s l l).Nonempty := Finset.card_pos.1 (by rw [h r s hrs]; omega)
  obtain ⟨i₂, hi₂⟩ : (cell f r s l k).Nonempty := Finset.card_pos.1 (by rw [h r s hrs]; omega)
  have m0 := mem_cell.1 hi₀
  have m0' := mem_cell.1 hj₀
  have m1 := mem_cell.1 hi₁
  have m2 := mem_cell.1 hi₂
  have pair : ({r, s} : Finset (Fin R)).card = 2 := Finset.card_pair hrs
  refine ⟨⟨i₀, j₀, hne.symm, ?_⟩, ⟨i₀, i₁, fun e => hkl ?_, ?_⟩, i₀, i₂, fun e => hkl ?_, ?_, ?_⟩
  · have := Finset.card_le_card (show ({r, s} : Finset (Fin R)) ⊆ univ.filter fun r => ¬ f r i₀ ≠ f r j₀ from fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp [m0.1, m0'.1]
      · rw [Finset.mem_singleton.1 ht]; simp [m0.2, m0'.2])
    have := key i₀ j₀
    unfold sep; omega
  · rw [← m0.1, ← m1.1, e]
  · have := Finset.card_le_card (show ({r, s} : Finset (Fin R)) ⊆ univ.filter fun r => f r i₀ ≠ f r i₁ from fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp [m0.1, m1.1, hkl]
      · rw [Finset.mem_singleton.1 ht]; simp [m0.2, m1.2, hkl])
    unfold sep; omega
  · rw [← m0.1, ← m2.1, e]
  · unfold sep
    exact Finset.card_pos.2 ⟨r, by simp [m0.1, m2.1, hkl]⟩
  · have := Finset.card_pos.2 (⟨s, by simp [m0.2, m2.2]⟩ : (univ.filter fun r => ¬ f r i₀ ≠ f r i₂).Nonempty)
    have := key i₀ i₂
    unfold sep; omega

/-- The sum over all ordered pairs of different rows. -/
lemma pairs_pos {g : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ g i j) (h1 : ∃ i j, j ≠ i ∧ g i j ≠ 0) : 0 < ∑ i, ∑ j with j ≠ i, g i j := by
  obtain ⟨i, j, hij, hg⟩ := h1
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => h0 i j) ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => h0 i j) ⟨j, by simp [hij], lt_of_le_of_ne (h0 i j) (Ne.symm hg)⟩

/-- The sum of the squared lengths is positive. -/
lemma Balanced.size_pos (h : Balanced f a) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (x₁ x₂ : ℝ) :
    0 < ∑ i, ∑ j with j ≠ i, sizeAt R (sep f i j) (sep f i j) x₁ x₂ := by
  obtain ⟨⟨i₀, j₀, n0, s0⟩, ⟨i₁, j₁, n1, s1⟩, i₂, j₂, n2, s2, s2'⟩ := h.pairs hK hR ha
  refine pairs_pos (fun i j => sizeAt_nonneg (by omega) (sep_le i j) fun e => by rw [e]; simp) ?_
  by_contra hc
  push Not at hc
  have z1 : x₁ = 0 := sizeAt_joined s0 (fun e => by rw [e]; simp) (hc i₀ j₀ n0)
  have z2 : x₁ + x₂ = 0 := sizeAt_two s1 (sep_le _ _) (hc i₁ j₁ n1)
  have z3 : x₂ = 0 := by linarith
  have e := hc i₂ j₂ n2
  have hR1 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have a1 : (1 : ℝ) ≤ sep f i₂ j₂ := by exact_mod_cast s2
  have a2 : (sep f i₂ j₂ : ℝ) + 1 ≤ R := by exact_mod_cast s2'
  unfold sizeAt at e
  rw [z1, z3] at e
  have a3 : 0 < 1 - (sep f i₂ j₂ : ℝ) / R := by rw [sub_pos, div_lt_one hR1]; linarith
  have : 0 < ((1 - (sep f i₂ j₂ : ℝ) / R) * (sep f i₂ j₂ - 0) - 0) ^ 2 := by
    have : 0 < (1 - (sep f i₂ j₂ : ℝ) / R) * (sep f i₂ j₂ - 0) - 0 := by
      rw [sub_zero, sub_zero]; exact mul_pos a3 (by linarith)
    positivity
  nlinarith

/-- The homogeneous part is positive definite. -/
lemma Balanced.gram_pos (h : Balanced f a) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) {x₁ x₂ : ℝ} (hx : ¬ (x₁ = 0 ∧ x₂ = 0)) :
    0 < ∑ i, ∑ j with j ≠ i, sizeAt R (sep f i j) 0 x₁ x₂ := by
  obtain ⟨⟨i₀, j₀, n0, s0⟩, ⟨i₁, j₁, n1, s1⟩, -⟩ := h.pairs hK hR ha
  refine pairs_pos (fun i j => sizeAt_nonneg (by omega) (sep_le i j) fun _ => rfl) ?_
  by_contra hc
  push Not at hc
  have z1 : x₁ = 0 := sizeAt_joined s0 (fun _ => rfl) (hc i₀ j₀ n0)
  have z2 : x₁ + x₂ = 0 := sizeAt_two s1 (sep_le _ _) (hc i₁ j₁ n1)
  exact hx ⟨z1, by linarith⟩

end Pairs

end DoubleDifference
