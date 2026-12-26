import NoSignal.Near
import NoSignal.NearestMean

/-! The genuine nearest class mean rule (random class counts, midpoint cut): exact comparison of its
sign with the sign of the label-linear score. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory NetPrice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- label-weighted sum of the training rows -/
def vS (S : Finset ι) (X : ι → Fin p → ℝ) (y : ι → ℝ) (l : Fin p) : ℝ := ∑ j ∈ S, y j * X j l

/-- nearest class mean trained on `S`, evaluated at `x`: squared distance to the mean of class `-1`
minus squared distance to the mean of class `+1` (the mean of an absent class is `0`) -/
noncomputable def ncmScore (S : Finset ι) (X : ι → Fin p → ℝ) (x : Fin p → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ l, (x l - (∑ j ∈ S, (1 - y j) / 2 * X j l) / ∑ j ∈ S, (1 - y j) / 2) ^ 2 -
  ∑ l, (x l - (∑ j ∈ S, (1 + y j) / 2 * X j l) / ∑ j ∈ S, (1 + y j) / 2) ^ 2

lemma ncm_coord {L D x s v : ℝ} (hL : L ≠ 0) (h1 : L + D ≠ 0) (h2 : L - D ≠ 0) :
    (L ^ 2 - D ^ 2) / (4 * L) * ((x - ((s - v) / 2) / ((L - D) / 2)) ^ 2 -
        (x - ((s + v) / 2) / ((L + D) / 2)) ^ 2) =
      v * x - D / L * (s * x) -
        ((L ^ 2 + D ^ 2) * (v * s) - L * D * (v * v + s * s)) / (L * (L ^ 2 - D ^ 2)) := by
  have e1 : ((s - v) / 2) / ((L - D) / 2) = (s - v) / (L - D) := by field_simp
  have e2 : ((s + v) / 2) / ((L + D) / 2) = (s + v) / (L + D) := by field_simp
  have e3 : L ^ 2 - D ^ 2 = (L + D) * (L - D) := by ring
  rw [e1, e2, e3]
  field_simp
  ring

lemma ncm_identity (S : Finset ι) (X : ι → Fin p → ℝ) (x : Fin p → ℝ) (y : ι → ℝ)
    (hL : (#S : ℝ) ≠ 0) (h1 : (#S : ℝ) + ∑ j ∈ S, y j ≠ 0) (h2 : (#S : ℝ) - ∑ j ∈ S, y j ≠ 0) :
    ((#S : ℝ) ^ 2 - (∑ j ∈ S, y j) ^ 2) / (4 * #S) * ncmScore S X x y =
      dot (vS S X y) x - (∑ j ∈ S, y j) / #S * dot (vS S X fun _ => 1) x -
        (((#S : ℝ) ^ 2 + (∑ j ∈ S, y j) ^ 2) * dot (vS S X y) (vS S X fun _ => 1) -
          #S * (∑ j ∈ S, y j) * (dot (vS S X y) (vS S X y) +
            dot (vS S X fun _ => 1) (vS S X fun _ => 1))) /
          (#S * ((#S : ℝ) ^ 2 - (∑ j ∈ S, y j) ^ 2)) := by
  set L : ℝ := (#S : ℝ) with hLd
  set D := ∑ j ∈ S, y j with hD
  have n0 : ∑ j ∈ S, (1 - y j) / 2 = (L - D) / 2 := by
    rw [← sum_div, sum_sub_distrib]; simp [hLd, hD]
  have n1 : ∑ j ∈ S, (1 + y j) / 2 = (L + D) / 2 := by
    rw [← sum_div, sum_add_distrib]; simp [hLd, hD]
  have w0 : ∀ l, ∑ j ∈ S, (1 - y j) / 2 * X j l = (vS S X (fun _ => 1) l - vS S X y l) / 2 := by
    intro l; unfold vS; rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun j _ => by ring
  have w1 : ∀ l, ∑ j ∈ S, (1 + y j) / 2 * X j l = (vS S X (fun _ => 1) l + vS S X y l) / 2 := by
    intro l; unfold vS; rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun j _ => by ring
  unfold ncmScore
  rw [← sum_sub_distrib, mul_sum]
  simp_rw [n0, n1, w0, w1]
  rw [sum_congr rfl fun l _ => ncm_coord hL h1 h2]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_add_distrib]
  rfl

lemma sgn_mul_pos {Q f : ℝ} (hQ : 0 < Q) : sgn (Q * f) = sgn f := by
  unfold sgn; rw [sign_mul, sign_pos hQ, one_mul]

lemma sgn_add_small {g r : ℝ} (h : |r| < |g|) : sgn (g + r) = sgn g := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  unfold sgn
  rcases lt_trichotomy g 0 with hg | hg | hg
  · rw [abs_of_neg hg] at h1 h2
    rw [sign_neg hg, sign_neg (by linarith)]
  · rw [hg] at h; simp at h; exact absurd h (abs_nonneg r).not_gt
  · rw [abs_of_pos hg] at h1 h2
    rw [sign_pos hg, sign_pos (by linarith)]

lemma sgn_diff_sq_le (a c : ℝ) : (sgn a - sgn c) ^ 2 ≤ 4 := by
  have h1 := abs_sgn_le_one a
  have h2 := abs_sgn_le_one c
  have h3 : |sgn a - sgn c| ≤ 2 := by
    calc _ ≤ |sgn a| + |sgn c| := abs_sub _ _
      _ ≤ 2 := by linarith
  rw [← sq_abs]
  nlinarith [abs_nonneg (sgn a - sgn c)]

lemma sgn_ne_bound {Q f g r R1 R2 R3 t : ℝ} (hQ : 0 < Q) (ht : 0 < t) (e : Q * f = g + r)
    (h1 : 0 ≤ R1) (h2 : 0 ≤ R2) (h3 : 0 ≤ R3) (hr : |r| ≤ R1 + R2 + R3) :
    (sgn f - sgn g) ^ 2 ≤
      4 * ((if |g| ≤ t then 1 else 0) + 9 * R1 ^ 2 / t ^ 2 + 9 * R2 ^ 2 / t ^ 2 + 3 * R3 / t) := by
  have p1 : 0 ≤ 9 * R1 ^ 2 / t ^ 2 := by positivity
  have p2 : 0 ≤ 9 * R2 ^ 2 / t ^ 2 := by positivity
  have p3 : 0 ≤ 3 * R3 / t := by positivity
  by_cases hg : |g| ≤ t
  · rw [ite_eq_left hg]
    have := sgn_diff_sq_le f g
    linarith
  · rw [ite_eq_right hg]
    by_cases hR : R1 + R2 + R3 < t
    · have h4 : sgn f = sgn g := by
        rw [← sgn_mul_pos (f := f) hQ, e]
        exact sgn_add_small (by linarith [not_le.1 hg])
      rw [h4]; simp only [sub_self]; nlinarith
    · have h5 := sgn_diff_sq_le f g
      have h6 : 1 ≤ 9 * R1 ^ 2 / t ^ 2 + 9 * R2 ^ 2 / t ^ 2 + 3 * R3 / t := by
        have e1 : 9 * R1 ^ 2 / t ^ 2 = 9 * (R1 / t) ^ 2 := by rw [div_pow]; ring
        have e2 : 9 * R2 ^ 2 / t ^ 2 = 9 * (R2 / t) ^ 2 := by rw [div_pow]; ring
        have e3 : 3 * R3 / t = 3 * (R3 / t) := by ring
        have h7 : 1 ≤ R1 / t + R2 / t + R3 / t := by
          rw [← add_div, ← add_div, le_div_iff₀ ht]; linarith [not_lt.1 hR]
        have a1 : 0 ≤ R1 / t := by positivity
        have a2 : 0 ≤ R2 / t := by positivity
        rw [e1, e2, e3]
        nlinarith [sq_nonneg (3 * (R1 / t) - 1), sq_nonneg (3 * (R2 / t) - 1)]
      linarith

lemma dot_self_nonneg' (v : Fin p → ℝ) : 0 ≤ dot v v := by
  unfold dot; exact sum_nonneg fun l _ => mul_self_nonneg _

/-- one held-out point, one labelling -/
lemma ncm_row_bound (S : Finset ι) (X : ι → Fin p → ℝ) (x : Fin p → ℝ) (y : ι → ℝ)
    (hL : 0 < (#S : ℝ)) {t : ℝ} (ht : 0 < t) :
    (sgn (ncmScore S X x y) - sgn (dot (vS S X y) x)) ^ 2 ≤
      4 * (4 * (∑ j ∈ S, y j) ^ 2 / (#S : ℝ) ^ 2 + (if |dot (vS S X y) x| ≤ t then 1 else 0) +
        9 * ((∑ j ∈ S, y j) / #S * dot (vS S X fun _ => 1) x) ^ 2 / t ^ 2 +
        9 * (2 / #S * dot (vS S X y) (vS S X fun _ => 1)) ^ 2 / t ^ 2 +
        3 * (2 * |∑ j ∈ S, y j| / (#S : ℝ) ^ 2 * (dot (vS S X y) (vS S X y) +
            dot (vS S X fun _ => 1) (vS S X fun _ => 1))) / t) := by
  set L : ℝ := (#S : ℝ) with hLd
  set D := ∑ j ∈ S, y j with hD
  set g := dot (vS S X y) x with hg
  set a := dot (vS S X y) (vS S X fun _ => 1) with ha
  set c := dot (vS S X y) (vS S X y) + dot (vS S X fun _ => 1) (vS S X fun _ => 1) with hc
  have hc0 : 0 ≤ c := add_nonneg (dot_self_nonneg' _) (dot_self_nonneg' _)
  have q0 : 0 ≤ 4 * D ^ 2 / L ^ 2 := by positivity
  have q1 : (0:ℝ) ≤ if |g| ≤ t then 1 else 0 := by split_ifs <;> norm_num
  have q2 : 0 ≤ 9 * (D / L * dot (vS S X fun _ => 1) x) ^ 2 / t ^ 2 := by positivity
  have q3 : 0 ≤ 9 * (2 / L * a) ^ 2 / t ^ 2 := by positivity
  have q4 : 0 ≤ 3 * (2 * |D| / L ^ 2 * c) / t := by positivity
  by_cases hDL : D ^ 2 ≤ L ^ 2 / 4
  · have hd : 0 < L ^ 2 - D ^ 2 := by nlinarith [sq_nonneg D, pow_pos hL 2]
    have hfac : (L + D) * (L - D) ≠ 0 := by
      have : (L + D) * (L - D) = L ^ 2 - D ^ 2 := by ring
      rw [this]; exact hd.ne'
    have e := ncm_identity S X x y hL.ne' (left_ne_zero_of_mul hfac) (right_ne_zero_of_mul hfac)
    have hQ : 0 < (L ^ 2 - D ^ 2) / (4 * L) := by positivity
    have e' : (L ^ 2 - D ^ 2) / (4 * L) * ncmScore S X x y = g +
        (-(D / L * dot (vS S X fun _ => 1) x) - ((L ^ 2 + D ^ 2) / (L * (L ^ 2 - D ^ 2)) * a -
          D / (L ^ 2 - D ^ 2) * c)) := by
      rw [e]
      have : L * D * c / (L * (L ^ 2 - D ^ 2)) = D / (L ^ 2 - D ^ 2) * c := by
        field_simp
      rw [sub_div, this]
      ring
    have b1 : (L ^ 2 + D ^ 2) / (L * (L ^ 2 - D ^ 2)) ≤ 2 / L := by
      rw [div_le_div_iff₀ (by positivity) hL]
      nlinarith [mul_nonneg hL.le (show 0 ≤ L ^ 2 - 3 * D ^ 2 by nlinarith [sq_nonneg D])]
    have b1' : 0 ≤ (L ^ 2 + D ^ 2) / (L * (L ^ 2 - D ^ 2)) := by positivity
    have b2 : |D / (L ^ 2 - D ^ 2)| ≤ 2 * |D| / L ^ 2 := by
      rw [abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by positivity)]
      nlinarith [mul_nonneg (abs_nonneg D) (show 0 ≤ L ^ 2 - 2 * D ^ 2 by nlinarith [sq_nonneg D])]
    have hr : |-(D / L * dot (vS S X fun _ => 1) x) - ((L ^ 2 + D ^ 2) / (L * (L ^ 2 - D ^ 2)) * a -
          D / (L ^ 2 - D ^ 2) * c)| ≤ |D / L * dot (vS S X fun _ => 1) x| + |2 / L * a| +
          2 * |D| / L ^ 2 * c := by
      have t1 : |(L ^ 2 + D ^ 2) / (L * (L ^ 2 - D ^ 2)) * a| ≤ |2 / L * a| := by
        rw [abs_mul, abs_mul, abs_of_nonneg b1', abs_of_pos (show 0 < 2 / L by positivity)]
        exact mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
      have t2 : |D / (L ^ 2 - D ^ 2) * c| ≤ 2 * |D| / L ^ 2 * c := by
        rw [abs_mul, abs_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_right b2 hc0
      calc _ ≤ |-(D / L * dot (vS S X fun _ => 1) x)| + |(L ^ 2 + D ^ 2) / (L * (L ^ 2 - D ^ 2)) * a -
          D / (L ^ 2 - D ^ 2) * c| := abs_sub _ _
        _ ≤ |-(D / L * dot (vS S X fun _ => 1) x)| + (|(L ^ 2 + D ^ 2) / (L * (L ^ 2 - D ^ 2)) * a| +
          |D / (L ^ 2 - D ^ 2) * c|) := by gcongr; exact abs_sub _ _
        _ ≤ _ := by rw [abs_neg]; linarith
    have h := sgn_ne_bound hQ ht e' (abs_nonneg _) (abs_nonneg _)
      (show 0 ≤ 2 * |D| / L ^ 2 * c by positivity) hr
    rw [sq_abs, sq_abs] at h
    linarith
  · have h1 := sgn_diff_sq_le (ncmScore S X x y) g
    have h2 : 1 ≤ 4 * D ^ 2 / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith [not_le.1 hDL]
    linarith

end NoSignal
