import Reciprocity.RowFolds
import Reciprocity.Envelope
/-! # The orders of a learner with randomness attached to rows

All differences of the curve at zero are nonnegative: each of them is the second moment of an alternating sum of averages. So the curve is
a combination of binomial coefficients with nonnegative weights, as for a symmetric learner, and the bound by one correlation holds. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)

namespace Reciprocity

section Signs
variable {ι : Type*} [DecidableEq ι]

/-- An alternating sum over the subsets of `B` of a function that ignores one element of `B`. -/
lemma alt_zero {B : Finset ι} {x : ι} (hx : x ∈ B) {f : Finset ι → ℝ} (hf : ∀ A, f (insert x A) = f A) :
    ∑ A ∈ B.powerset, (-1 : ℝ) ^ A.card * f A = 0 := by
  obtain ⟨C, hC, rfl⟩ : ∃ C, x ∉ C ∧ insert x C = B := ⟨B.erase x, Finset.notMem_erase x B, Finset.insert_erase hx⟩
  rw [Finset.sum_powerset_insert hC, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [hf, Finset.card_insert_of_notMem fun h => hC (Finset.mem_powerset.1 hA h), pow_succ]
  ring

/-- The square of an alternating sum over subsets, for a kernel that depends on the intersection. -/
lemma alt_square (B : Finset ι) (f : Finset ι → ℝ) :
    ∑ A ∈ B.powerset, ∑ A' ∈ B.powerset, ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A'.card) * f (A ∩ A')
      = (-1 : ℝ) ^ B.card * ∑ A ∈ B.powerset, (-1 : ℝ) ^ A.card * f A := by
  rw [Finset.sum_eq_single_of_mem B (Finset.mem_powerset_self B), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.inter_eq_right.2 (Finset.mem_powerset.1 hA)]; ring
  · intro A hA hne
    obtain ⟨x, hx, hxA⟩ : ∃ x ∈ B, x ∉ A := by
      by_contra h
      push Not at h
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hA) h)
    have z := alt_zero hx (f := fun A' => f (A ∩ A')) fun A' => by
      show f (A ∩ insert x A') = f (A ∩ A')
      rw [Finset.inter_insert_of_notMem hxA]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, z, mul_zero]

end Signs

section Shares
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b n m c : ℕ} {P : Measure Z} [IsProbabilityMeasure P]
  {ν : Measure 𝒰} [IsProbabilityMeasure ν] {loss : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ} {R : ℕ → ℝ}

/-- All differences of the curve at zero are nonnegative. -/
theorem IsCurve.diff_nonneg (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hn : n ≤ K * b) {k : ℕ} (hk : k ≤ n) :
    0 ≤ (fwdDiff (1 : ℕ))^[k] R 0 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Pt K b))) (n := n) (by simpa using hn)
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (s := S) (n := k) (by omega)
  have a := h.l2 hS
  let G : Finset (Pt K b) → (Pt K b → Z) × (𝒰 × Z) → ℝ := fun A q => (-1 : ℝ) ^ A.card * avgOver P (univ \ A) (cl loss P S) q
  have g2 : ∀ A ∈ B.powerset, MemLp (G A) 2 ((dataLaw K b P).prod (ν.prod P)) := fun A _ => ((a.avg (univ \ A)).sq.const_mul _)
  have e1 : ∫ q, (∑ A ∈ B.powerset, G A q) ^ 2 ∂(dataLaw K b P).prod (ν.prod P)
      = ∑ A ∈ B.powerset, ∑ A' ∈ B.powerset, ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A'.card) * R (A ∩ A').card := by
    simp only [sq]
    rw [Ladder.integral_sum_mul_sum _ _ g2 g2]
    refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun A' _ => ?_
    have x : ∀ q, G A q * G A' q = ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A'.card)
        * (avgOver P (univ \ A) (cl loss P S) q * avgOver P (univ \ A') (cl loss P S) q) := fun q => by show _ * _ * (_ * _) = _; ring
    simp only [x]
    rw [integral_const_mul, avg_mul a, ← hR S (A ∩ A') hS ((Finset.inter_subset_left.trans (Finset.mem_powerset.1 hA)).trans hBS),
      show (univ \ A ∪ univ \ A' : Finset (Pt K b)) = univ \ (A ∩ A') by ext p; simp; tauto]
  have p := integral_nonneg (μ := (dataLaw K b P).prod (ν.prod P)) fun q => sq_nonneg (∑ A ∈ B.powerset, G A q)
  rw [e1, alt_square B fun A => R A.card, Finset.sum_powerset_apply_card (fun j => (-1 : ℝ) ^ j * R j), hB, Finset.mul_sum] at p
  rw [fwdDiff_iter_eq_sum_shift]
  refine p.trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
  have hj' : j ≤ k := by have := Finset.mem_range.1 hj; omega
  have s : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (k - j) := by
    rw [← pow_add, show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul]; norm_num
  rw [nsmul_eq_mul, zsmul_eq_mul, zero_add, smul_eq_mul, mul_one]
  push_cast
  rw [← s]; ring

/-- The curve is a combination of binomial coefficients. -/
lemma IsCurve.eq_sum (R : ℕ → ℝ) {n c : ℕ} (hc : c ≤ n) :
    R c = ∑ k ∈ range (n + 1), (c.choose k : ℝ) * (fwdDiff (1 : ℕ))^[k] R 0 := by
  have e := shift_eq_sum_fwdDiff_iter 1 R c 0
  rw [zero_add, smul_eq_mul, mul_one] at e
  rw [e]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.1 hk; omega), Nat.cast_zero, zero_mul]

/-- Every concave function above the points bounds the slope at the correlation of two models that share `c` rows. -/
theorem IsCurve.envelope (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hn : n ≤ K * b) (hc : c ≤ n) (hm : m + 1 ≤ n) {A : ℝ → ℝ}
    (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ r ≤ n, ordWt n m r ≤ A ((c.choose r : ℝ) / n.choose r)) :
    n * (R (m + 1) - R m) ≤ A (R c / R n) * R n :=
  seq_envelope (fun _ hc => IsCurve.eq_sum R hc) (fun _ hk => hR.diff_nonneg h hn hk) hc hm hA hA1

/-- To the left of a maximiser a concave function may be replaced by its maximum; the new function does not increase. -/
lemma flat_left {A : ℝ → ℝ} {s x y : ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, A t ≤ A s) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) : A y ≤ A (max x s) := by
  rcases le_total y s with h | h
  · rw [max_eq_right (hxy.trans h)]; exact hm y hy
  · exact (le_min (hm y hy) le_rfl).trans (hA.min_le_of_mem_Icc hs hy ⟨le_max_right _ _, max_le hxy h⟩)

/-- The bound at a number that may be too small, such as the correlation of two models that are trained on different sets of rows. -/
theorem IsCurve.envelope_flat (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hn : n ≤ K * b) (hc : c ≤ n) (hm : m + 1 ≤ n)
    {A : ℝ → ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ r ≤ n, ordWt n m r ≤ A ((c.choose r : ℝ) / n.choose r)) {s x : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, A t ≤ A s) (hx : x ≤ R c / R n) :
    n * (R (m + 1) - R m) ≤ A (max x s) * R n := by
  have d : ∀ k ∈ range (n + 1), 0 ≤ (fwdDiff (1 : ℕ))^[k] R 0 := fun k hk =>
    hR.diff_nonneg h hn (by have := Finset.mem_range.1 hk; omega)
  have r0 : ∀ c ≤ n, 0 ≤ R c := fun c hc => by
    rw [IsCurve.eq_sum R hc]; exact Finset.sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _) (d k hk)
  have r1 : R c ≤ R n := by
    rw [IsCurve.eq_sum R hc, IsCurve.eq_sum R le_rfl]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hc) (d k hk)
  exact (hR.envelope h hn hc hm hA hA1).trans (mul_le_mul_of_nonneg_right
    (flat_left hA hs hs1 ⟨div_nonneg (r0 c hc) (r0 n le_rfl), div_le_one_of_le₀ r1 (r0 n le_rfl)⟩ hx) (r0 n le_rfl))

end Shares

end Reciprocity
