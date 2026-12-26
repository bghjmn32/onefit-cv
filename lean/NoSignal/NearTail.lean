import NoSignal.NcmAvg

/-! The perturbation bound in terms of the tails of the non-linear remainder. -/

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}

/-- the two signs differ only if the linear score is small or the remainder is large -/
lemma sgn_diff_le_tail (f g t : ℝ) : (sgn f - sgn g) ^ 2 ≤
    4 * (if |g| ≤ t then (1:ℝ) else 0) + 4 * (if t < |f - g| then (1:ℝ) else 0) := by
  have h0 := sgn_diff_sq_le f g
  by_cases h1 : |g| ≤ t
  · rw [ite_eq_left h1]; split_ifs <;> linarith
  · by_cases h2 : t < |f - g|
    · rw [ite_eq_left h2, ite_eq_right h1]; linarith
    · have h3 := sgn_add_small (g := g) (r := f - g) (by linarith [not_le.1 h1, not_lt.1 h2])
      rw [add_sub_cancel] at h3
      rw [h3, ite_eq_right h1, ite_eq_right h2]; simp

/-- **Classifiers that are nearly linear in the labels.**  `f i` is an arbitrary score that does not
use the labels of the own fold, `h` label-free weights, `r_i = f_i - ∑_j h_ij y_j`,
`v_i = ∑_m h_im²`.  For every `τ > 0` the variance formula of `h` holds for the rule `sign f_i` with an
extra term made of the share of bad rows, `τ`, `η²/τ⁴` and the average probability of
`|r_i| > τ √v_i`. -/
theorem nearly_linear_tail [Nonempty ι] (hK : 2 ≤ Fintype.card κ) (fold : ι → κ) (h : ι → ι → ℝ)
    (hh : ∀ i j, fold i = fold j → h i j = 0) {f : ι → (ι → ℝ) → ℝ} (hf : OwnBlind fold f)
    (hy : FairSigns P y) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (G : Finset ι)
    (hG : ∀ i ∈ G, 0 < ∑ m, h i m ^ 2 ∧ ∀ l, |nrm h i l| ≤ η) {τ : ℝ} (hτ : 0 < τ) :
    |4 * Fintype.card ι * variance (fun ω => errOf f (fun i => y i ω)) P - 1 -
        2 / Real.pi * factorA h| ≤
      21 * Fintype.card κ * √(#(univ \ G) / Fintype.card ι + η ^ (1 / 4 : ℝ)) +
      2 * (Fintype.card κ + 1) * √(4 * (#(univ \ G) / Fintype.card ι) +
        8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) +
        4 * ((∑ i ∈ G, ∫ ω, (if τ * √(∑ m, h i m ^ 2) <
          |f i (fun j => y j ω) - ∑ j, h i j * y j ω| then (1:ℝ) else 0) ∂P) / Fintype.card ι)) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine (nearly_linear hK fold h hh hf hy η hη hη1 G hG).trans ?_
  set c := 8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) with hc
  have hc0 : 0 ≤ c := by positivity
  set pr : ι → ℝ := fun i => ∫ ω, (if τ * √(∑ m, h i m ^ 2) <
          |f i (fun j => y j ω) - ∑ j, h i j * y j ω| then (1:ℝ) else 0) ∂P with hpr
  have hpe : ∀ i, pr i = avg fun s : ι → Bool => if τ * √(∑ m, h i m ^ 2) <
      |f i (fun j => sg (s j)) - ∑ j, h i j * sg (s j)| then (1:ℝ) else 0 := fun i =>
    integral_eq_avg hy fun v => if τ * √(∑ m, h i m ^ 2) < |f i v - ∑ j, h i j * v j|
      then (1:ℝ) else 0
  have hrow : ∀ i, avg (fun s : ι → Bool =>
      (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2) ≤
      c + (if i ∈ univ \ G then 4 else 0) + if i ∈ G then 4 * pr i else 0 := by
    intro i
    by_cases hi : i ∈ G
    · rw [ite_eq_right (by simp [hi]), ite_eq_left hi, add_zero]
      have h2 := avg_small_ball (h := h) (i := i) (s0 := 2 * ∑ m, h i m ^ 2)
        (by linarith [(hG i hi).1]) hτ (by linarith) (hG i hi).2
      rw [mul_div_cancel_left₀ _ (two_ne_zero)] at h2
      calc _ ≤ avg (fun s : ι → Bool =>
              4 * (if |∑ j, h i j * sg (s j)| ≤ τ * √(∑ m, h i m ^ 2) then (1:ℝ) else 0) +
              4 * (if τ * √(∑ m, h i m ^ 2) < |f i (fun j => sg (s j)) - ∑ j, h i j * sg (s j)|
                then (1:ℝ) else 0)) := avg_mono fun s => sgn_diff_le_tail _ _ _
        _ ≤ _ := by
              rw [avg_add, avg_const_mul, avg_const_mul, ← hpe]
              linarith
    · rw [ite_eq_left (by simp [hi]), ite_eq_right hi, add_zero]
      have h1 : avg (fun s : ι → Bool =>
          (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2) ≤ 4 :=
        (avg_mono fun s => sgn_diff_sq_le _ _).trans (le_of_eq (avg_const 4))
      linarith
  have hsum : ∑ i, avg (fun s : ι → Bool =>
      (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2) ≤
      Fintype.card ι * c + 4 * #(univ \ G) + 4 * ∑ i ∈ G, pr i := by
    refine (sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
    have hf1 : (univ.filter fun i => i ∈ univ \ G) = univ \ G := by ext i; simp
    have hf2 : (univ.filter fun i => i ∈ G) = G := by ext i; simp
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter,
      ← sum_filter, hf1, hf2, sum_const, nsmul_eq_mul, mul_sum]
    ring
  have hdiv : (∑ i, avg fun s : ι → Bool =>
        (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2) / Fintype.card ι ≤
      4 * (#(univ \ G) / Fintype.card ι) + c + 4 * ((∑ i ∈ G, pr i) / Fintype.card ι) := by
    rw [div_le_iff₀ hn]
    refine hsum.trans (le_of_eq ?_)
    field_simp
    ring
  have hsq := Real.sqrt_le_sqrt hdiv
  gcongr

end NoSignal
