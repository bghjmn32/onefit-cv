import CVNet.Design.SignMoments
import CVNet.StableTraining.TangentTable
/-! # Readings with random signs

With one random sign per source, one pass through a stored run reads all sources at the same time. Here two tables with close
entries are shown to give signed readings that are close for all but an exponentially small fraction of the signs. Signed sums
have sub-Gaussian tails, and a union bound over the sources controls every linear form in the reading. -/

open Finset

namespace CVNet
variable {K b : ℕ}

/-- Exponential moment of a signed sum. -/
theorem signMean_exp_le (c : Pt K b → ℝ) :
    signMean (fun e : Pt K b → Bool => Real.exp (∑ j, sg (e j) * c j)) ≤ Real.exp ((∑ j, c j ^ 2) / 2) := by
  classical
  have h1 : ∀ e : Pt K b → Bool, Real.exp (∑ j, sg (e j) * c j) = ∏ j, Real.exp (sg (e j) * c j) := fun e => Real.exp_sum _ _
  have h2 : ∑ e : Pt K b → Bool, ∏ j, Real.exp (sg (e j) * c j) = ∏ j : Pt K b, ∑ a : Bool, Real.exp (sg a * c j) :=
    (Fintype.prod_sum fun (j : Pt K b) (a : Bool) => Real.exp (sg a * c j)).symm
  have h3 : ∀ j : Pt K b, ∑ a : Bool, Real.exp (sg a * c j) = 2 * Real.cosh (c j) := by
    intro j
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [sg, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul]
    ring
  have hcard : Fintype.card (Pt K b) = K * b := by simp [Pt, Fintype.card_prod]
  have h4 : ∏ j : Pt K b, 2 * Real.cosh (c j) = 2 ^ (K * b) * ∏ j : Pt K b, Real.cosh (c j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
  have h5 : ∏ j : Pt K b, Real.cosh (c j) ≤ ∏ j : Pt K b, Real.exp (c j ^ 2 / 2) :=
    Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos (c j)).le) fun j _ => Real.cosh_le_exp_half_sq (c j)
  have h6 : ∏ j : Pt K b, Real.exp (c j ^ 2 / 2) = Real.exp (∑ j, c j ^ 2 / 2) := (Real.exp_sum _ _).symm
  have h7 : ∑ j : Pt K b, c j ^ 2 / 2 = (∑ j, c j ^ 2) / 2 := (Finset.sum_div _ _ _).symm
  rw [h6, h7] at h5
  have h8 : (0 : ℝ) < 2 ^ (K * b) := pow_pos two_pos _
  have h9 : signMean (fun e : Pt K b → Bool => Real.exp (∑ j, sg (e j) * c j)) = ∏ j : Pt K b, Real.cosh (c j) := by
    unfold signMean
    simp only [h1]
    rw [h2]
    simp only [h3]
    rw [h4]
    exact mul_div_cancel_left₀ _ h8.ne'
  rw [h9]
  exact h5

/-- **Sub-Gaussian tail of a signed sum.** -/
theorem signMean_tail_le (A : Finset (Pt K b)) {c : Pt K b → ℝ} {B u : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) (hc : ∀ j ∈ A, |c j| ≤ B) :
    signMean (fun e : Pt K b → Bool => if u * (√(A.card : ℝ) * B) < |∑ j ∈ A, sg (e j) * c j| then (1 : ℝ) else 0)
      ≤ 2 * Real.exp (-(u ^ 2 / 2)) := by
  classical
  set r := √(A.card : ℝ) * B with hr
  have hr0 : 0 ≤ r := by positivity
  let c' : Pt K b → ℝ := fun j => if j ∈ A then c j else 0
  have hX : ∀ e : Pt K b → Bool, ∑ j ∈ A, sg (e j) * c j = ∑ j, sg (e j) * c' j := by
    intro e
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · exact Finset.sum_congr rfl fun j hj => by simp only [c', ite_eq_left hj]
    · intro j _ hj; simp only [c', ite_eq_right hj, mul_zero]
  have hsq : ∑ j, c' j ^ 2 ≤ r ^ 2 := by
    have h1 : ∑ j, c' j ^ 2 = ∑ j ∈ A, c j ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · exact Finset.sum_congr rfl fun j hj => by simp only [c', ite_eq_left hj]
      · intro j _ hj; simp only [c', ite_eq_right hj]; norm_num
    rw [h1, hr, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum fun j hj => ?_).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc j hj) 2
  rcases hr0.eq_or_lt with h0 | h0
  · have h1 : ∀ j, c' j = 0 := by
      intro j
      have h2 : c' j ^ 2 ≤ r ^ 2 :=
        (Finset.single_le_sum (f := fun j => c' j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans hsq
      rw [← h0] at h2
      have h3 : c' j ^ 2 = 0 := le_antisymm (by simpa using h2) (sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1 h3
    have h2 : ∀ e : Pt K b → Bool, (if u * r < |∑ j ∈ A, sg (e j) * c j| then (1 : ℝ) else 0) = 0 := by
      intro e
      rw [hX]; simp [h1, ← h0]
    rw [dsg_signMean_congr h2, dsg_signMean_const]; positivity
  · set l := u / r with hl
    have hl0 : 0 ≤ l := div_nonneg hu hr0
    have hlr : l * (u * r) = u ^ 2 := by rw [hl]; field_simp
    have hlr2 : l ^ 2 * r ^ 2 = u ^ 2 := by rw [hl]; field_simp
    have key : ∀ e : Pt K b → Bool, (if u * r < |∑ j ∈ A, sg (e j) * c j| then (1 : ℝ) else 0)
        ≤ Real.exp (-u ^ 2) * Real.exp (∑ j, sg (e j) * (l * c' j)) + Real.exp (-u ^ 2) * Real.exp (∑ j, sg (e j) * (-l * c' j)) := by
      intro e
      have e1 : ∑ j, sg (e j) * (l * c' j) = l * ∑ j ∈ A, sg (e j) * c j := by
        rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ j, sg (e j) * (-l * c' j) = -(l * ∑ j ∈ A, sg (e j) * c j) := by
        rw [hX, Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
      generalize ∑ j ∈ A, sg (e j) * c j = X
      split_ifs with h
      · have h3 : u ^ 2 ≤ l * |X| := by rw [← hlr]; exact mul_le_mul_of_nonneg_left h.le hl0
        rcases abs_cases X with ⟨h4, _⟩ | ⟨h4, _⟩
        · rw [h4] at h3
          have h5 : 1 ≤ Real.exp (-u ^ 2 + l * X) := Real.one_le_exp (by linarith)
          linarith [Real.exp_pos (-u ^ 2 + -(l * X))]
        · rw [h4] at h3
          have h5 : 1 ≤ Real.exp (-u ^ 2 + -(l * X)) := Real.one_le_exp (by linarith)
          linarith [Real.exp_pos (-u ^ 2 + l * X)]
      · positivity
    refine (dsg_signMean_mono key).trans ?_
    rw [dsg_signMean_add, dsg_signMean_const_mul, dsg_signMean_const_mul]
    have e3 : ∀ s : ℝ, s ^ 2 = l ^ 2 → (∑ j, (s * c' j) ^ 2) / 2 ≤ u ^ 2 / 2 := by
      intro s hs
      have h4 : ∑ j, (s * c' j) ^ 2 = l ^ 2 * ∑ j, c' j ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, hs]
      have h5 : l ^ 2 * ∑ j, c' j ^ 2 ≤ l ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      rw [h4]; linarith
    have n1 := (signMean_exp_le (K := K) (b := b) fun j => l * c' j).trans (Real.exp_le_exp.2 (e3 l rfl))
    have n2 := (signMean_exp_le (K := K) (b := b) fun j => -l * c' j).trans (Real.exp_le_exp.2 (e3 (-l) (by ring)))
    have h7 : Real.exp (-u ^ 2) * Real.exp (u ^ 2 / 2) = Real.exp (-(u ^ 2 / 2)) := by rw [← Real.exp_add]; ring_nf
    have m1 := mul_le_mul_of_nonneg_left n1 (Real.exp_pos (-u ^ 2)).le
    have m2 := mul_le_mul_of_nonneg_left n2 (Real.exp_pos (-u ^ 2)).le
    rw [h7] at m1 m2
    linarith

/-- **Signed readings of two tables with close entries are close for all but an exponentially small fraction of the signs.** Only the
columns of the sources are used. -/
theorem signMean_sampledForm_far_le {M N : Pt K b → Pt K b → ℝ} {B₁ B₂ u : ℝ} (hn : 0 < (K : ℝ) * b) (h1 : 0 ≤ B₁) (h2 : 0 ≤ B₂)
    (hu : 0 ≤ u) {h : ℕ} (hh : 1 ≤ h) {a : Fin K → Finset (Fin b)} (ha : ∀ l, (a l).card = h)
    (hM : ∀ p, ∀ q ∈ srcPts a, |M p q| ≤ B₁) (hN : ∀ p, ∀ q ∈ srcPts a, |N p q| ≤ B₁)
    (hd : ∀ p, ∀ q ∈ srcPts a, |M p q - N p q| ≤ B₂) :
    signMean (fun e => if u ^ 2 * (2 * ((K : ℝ) * b) * (B₁ * B₂)) < |sampledForm true h M a e - sampledForm true h N a e|
        then (1 : ℝ) else 0) ≤ 8 * ((K : ℝ) * h) * Real.exp (-(u ^ 2 / 2)) := by
  classical
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hcard : ((srcPts a).card : ℝ) = (K : ℝ) * h := by
    rw [tbl_card_srcPts]; simp [ha]
  set A := srcPts a with hA
  set r := √(A.card : ℝ) with hr
  have hr2 : r * r = (K : ℝ) * h := by rw [hr, Real.mul_self_sqrt (Nat.cast_nonneg _), hcard]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  let I : ℝ → ℝ → ℝ := fun s X => if s < |X| then 1 else 0
  have hI0 : ∀ s X, 0 ≤ I s X := fun s X => by show 0 ≤ (if s < |X| then (1 : ℝ) else 0); split_ifs <;> norm_num
  have hI1 : ∀ s X, I s X < 1 → |X| ≤ s := by
    intro s X hlt
    by_contra hcon
    have h3 : I s X = 1 := ite_eq_left (not_le.1 hcon)
    linarith
  let G : (Pt K b → Bool) → Pt K b → ℝ := fun e i =>
    (I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M i j - N i j)) + I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * M j i))
      + (I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M j i - N j i)) + I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * N i j))
  have hG0 : ∀ e i, 0 ≤ G e i := fun e i => add_nonneg (add_nonneg (hI0 _ _) (hI0 _ _)) (add_nonneg (hI0 _ _) (hI0 _ _))
  have hc : 0 ≤ ((b : ℝ) / h) ^ 2 / ((K : ℝ) * b) := by positivity
  have key : ∀ e : Pt K b → Bool, (if u ^ 2 * (2 * ((K : ℝ) * b) * (B₁ * B₂)) < |sampledForm true h M a e - sampledForm true h N a e|
      then (1 : ℝ) else 0) ≤ ∑ i ∈ A, G e i := by
    intro e
    split_ifs with hfar
    · by_contra hcon
      rw [not_le] at hcon
      -- every linear form is below its level
      have hprod : ∀ i ∈ A, |(∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i)
          - (∑ j ∈ A, sg (e j) * N i j) * (∑ j ∈ A, sg (e j) * N j i)| ≤ 2 * u ^ 2 * ((K : ℝ) * h) * (B₁ * B₂) := by
        intro i hi
        have h3 : G e i < 1 := (Finset.single_le_sum (fun i _ => hG0 e i) hi).trans_lt hcon
        have t1 := hI0 (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M i j - N i j))
        have t2 := hI0 (u * (r * B₁)) (∑ j ∈ A, sg (e j) * M j i)
        have t3 := hI0 (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M j i - N j i))
        have t4 := hI0 (u * (r * B₁)) (∑ j ∈ A, sg (e j) * N i j)
        have h4 : (I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M i j - N i j)) + I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * M j i))
            + (I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M j i - N j i)) + I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * N i j)) < 1 := h3
        have s1 := hI1 _ _ (show I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M i j - N i j)) < 1 by linarith)
        have s2 := hI1 _ _ (show I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * M j i) < 1 by linarith)
        have s3 := hI1 _ _ (show I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M j i - N j i)) < 1 by linarith)
        have s4 := hI1 _ _ (show I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * N i j) < 1 by linarith)
        have e1 : ∑ j ∈ A, sg (e j) * (M i j - N i j) = ∑ j ∈ A, sg (e j) * M i j - ∑ j ∈ A, sg (e j) * N i j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        have e2 : ∑ j ∈ A, sg (e j) * (M j i - N j i) = ∑ j ∈ A, sg (e j) * M j i - ∑ j ∈ A, sg (e j) * N j i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        have e3 : (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i) - (∑ j ∈ A, sg (e j) * N i j) * (∑ j ∈ A, sg (e j) * N j i)
            = (∑ j ∈ A, sg (e j) * (M i j - N i j)) * (∑ j ∈ A, sg (e j) * M j i)
              + (∑ j ∈ A, sg (e j) * N i j) * (∑ j ∈ A, sg (e j) * (M j i - N j i)) := by rw [e1, e2]; ring
        rw [e3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have p1 := mul_le_mul s1 s2 (abs_nonneg _) (by positivity)
        have p2 := mul_le_mul s4 s3 (abs_nonneg _) (by positivity)
        have e4 : u * (r * B₂) * (u * (r * B₁)) = u ^ 2 * ((K : ℝ) * h) * (B₁ * B₂) := by rw [← hr2]; ring
        have e5 : u * (r * B₁) * (u * (r * B₂)) = u ^ 2 * ((K : ℝ) * h) * (B₁ * B₂) := by rw [← hr2]; ring
        rw [e4] at p1
        rw [e5] at p2
        linarith
      have e1 : sampledForm true h M a e - sampledForm true h N a e = ((b : ℝ) / h) ^ 2 / ((K : ℝ) * b) * ∑ i ∈ A,
          ((∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i)
            - (∑ j ∈ A, sg (e j) * N i j) * (∑ j ∈ A, sg (e j) * N j i)) := by
        unfold sampledForm
        simp only [ite_true]
        rw [Finset.sum_sub_distrib]; ring
      have h5 : |sampledForm true h M a e - sampledForm true h N a e| ≤ u ^ 2 * (2 * ((K : ℝ) * b) * (B₁ * B₂)) := by
        rw [e1, abs_mul, abs_of_nonneg hc]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hprod)) hc).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp
      exact absurd hfar (not_lt.2 h5)
    · exact Finset.sum_nonneg fun i _ => hG0 e i
  refine (dsg_signMean_mono key).trans ?_
  rw [dsg_signMean_sum]
  have h3 : ∀ i ∈ A, signMean (fun e => G e i) ≤ 8 * Real.exp (-(u ^ 2 / 2)) := by
    intro i hi
    have g1 := signMean_tail_le A (c := fun j => M i j - N i j) h2 hu fun j hj => hd i j hj
    have g2 := signMean_tail_le A (c := fun j => M j i) h1 hu fun j _ => hM j i hi
    have g3 := signMean_tail_le A (c := fun j => M j i - N j i) h2 hu fun j _ => hd j i hi
    have g4 := signMean_tail_le A (c := fun j => N i j) h1 hu fun j hj => hN i j hj
    have e1 : signMean (fun e => G e i)
        = (signMean (fun e => I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M i j - N i j)))
            + signMean (fun e => I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * M j i)))
          + (signMean (fun e => I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M j i - N j i)))
            + signMean (fun e => I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * N i j))) := by
      simp only [G, dsg_signMean_add]
    rw [e1]
    have k1 : signMean (fun e => I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M i j - N i j))) ≤ 2 * Real.exp (-(u ^ 2 / 2)) := g1
    have k2 : signMean (fun e => I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * M j i)) ≤ 2 * Real.exp (-(u ^ 2 / 2)) := g2
    have k3 : signMean (fun e => I (u * (r * B₂)) (∑ j ∈ A, sg (e j) * (M j i - N j i))) ≤ 2 * Real.exp (-(u ^ 2 / 2)) := g3
    have k4 : signMean (fun e => I (u * (r * B₁)) (∑ j ∈ A, sg (e j) * N i j)) ≤ 2 * Real.exp (-(u ^ 2 / 2)) := g4
    linarith
  refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  ring

end CVNet
