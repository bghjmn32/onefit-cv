import Mathlib
/-! # The factor `1 / √(max u (c/2))`: expansion at `S ≥ c` -/

namespace CVNet.AnyLearner

/-- `1 / √(max u (c/2))`. -/
noncomputable def invRoot (c u : ℝ) : ℝ := (√(max u (c / 2)))⁻¹

/-- Upper bound of `invRoot c`. -/
noncomputable def rootBd (c : ℝ) : ℝ := (√(c / 2))⁻¹

section
variable {c : ℝ} (hc : 0 < c)
include hc

theorem rootBd_pos : 0 < rootBd c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem max_pos' (u : ℝ) : 0 < max u (c / 2) := lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem invRoot_pos (u : ℝ) : 0 < invRoot c u := inv_pos.mpr (Real.sqrt_pos.mpr (max_pos' hc u))

theorem invRoot_le (u : ℝ) : invRoot c u ≤ rootBd c :=
  inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (le_max_right _ _))

theorem invRoot_sq (u : ℝ) : invRoot c u ^ 2 * max u (c / 2) = 1 := by
  unfold invRoot
  rw [inv_pow, Real.sq_sqrt (max_pos' hc u).le]
  exact inv_mul_cancel₀ (max_pos' hc u).ne'

theorem rootBd_sq : rootBd c ^ 2 = 2 / c := by
  unfold rootBd
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

omit hc in
theorem max_sub_max_abs (u w h : ℝ) : |max u h - max w h| ≤ |u - w| := by
  exact (abs_max_sub_max_le_max u h w h).trans (max_le le_rfl (by rw [sub_self, abs_zero]; exact abs_nonneg _))

/-- `(α - β)(α + β) = - α² β² (κ u - κ w)` for `α = invRoot c u`, `β = invRoot c w`. -/
theorem invRoot_rel (u w : ℝ) : (invRoot c u - invRoot c w) * (invRoot c u + invRoot c w)
    = -(invRoot c u ^ 2 * invRoot c w ^ 2) * (max u (c / 2) - max w (c / 2)) := by
  have h1 := invRoot_sq hc u
  have h2 := invRoot_sq hc w
  linear_combination invRoot c w ^ 2 * h1 - invRoot c u ^ 2 * h2

/-- Lipschitz bound. -/
theorem invRoot_lip (u w : ℝ) : |invRoot c u - invRoot c w| ≤ rootBd c ^ 3 * |u - w| := by
  have ha := invRoot_pos hc u
  have hb := invRoot_pos hc w
  have ha' := invRoot_le hc u
  have hb' := invRoot_le hc w
  have hG := rootBd_pos hc
  set α := invRoot c u with hα
  set β := invRoot c w with hβ
  set G := rootBd c with hGd
  have h1 := congrArg abs (invRoot_rel hc u w)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < α + β), abs_of_pos (by positivity : 0 < α ^ 2 * β ^ 2)] at h1
  have h2 := max_sub_max_abs u w (c / 2)
  have h3 : α ^ 2 * β ^ 2 ≤ G ^ 3 * (α + β) := by
    have h4 : α ^ 2 * β ^ 2 ≤ α * G ^ 3 := by
      calc α ^ 2 * β ^ 2 = α * (α * β ^ 2) := by ring
        _ ≤ α * (G * G ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ ha.le
            exact mul_le_mul ha' (pow_le_pow_left₀ hb.le hb' 2) (by positivity) hG.le
        _ = α * G ^ 3 := by ring
    nlinarith [mul_pos hb (pow_pos hG 3)]
  have h5 : |α - β| * (α + β) ≤ G ^ 3 * |u - w| * (α + β) := by
    rw [h1]
    calc α ^ 2 * β ^ 2 * |max u (c / 2) - max w (c / 2)| ≤ G ^ 3 * (α + β) * |u - w| :=
          mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h5 (by positivity)

theorem invRoot_of_ge {S : ℝ} (hS : c ≤ S) : invRoot c S = (√S)⁻¹ := by
  unfold invRoot; rw [max_eq_left (by linarith)]

theorem invRoot_sq_of_ge {S : ℝ} (hS : c ≤ S) : invRoot c S ^ 2 * S = 1 := by
  have h := invRoot_sq hc S
  rwa [max_eq_left (by linarith)] at h

/-- `1 - S γ(u)² = (u - S) / S + O((u - S)²)`. -/
theorem one_sub_sq_bound {S B : ℝ} (hS : c ≤ S) (hSB : S ≤ B) (u : ℝ) :
    |1 - S * invRoot c u ^ 2 - (u - S) / S| ≤ ((1 + 2 * B / c) * (4 / c ^ 2) + 2 / c ^ 2) * (u - S) ^ 2 := by
  have hS0 : 0 < S := lt_of_lt_of_le hc hS
  have hB0 : 0 < B := lt_of_lt_of_le hS0 hSB
  have hq := invRoot_sq hc u
  have hx := sq_nonneg (u - S)
  rcases le_total (c / 2) u with h | h
  · have hu : 0 < u := lt_of_lt_of_le (by positivity) h
    rw [max_eq_left h] at hq
    have e1 : invRoot c u ^ 2 = 1 / u := by rw [eq_div_iff hu.ne']; exact hq
    have e2 : 1 - S * invRoot c u ^ 2 - (u - S) / S = -((u - S) ^ 2 / (u * S)) := by
      rw [e1]; field_simp; ring
    rw [e2, abs_neg, abs_of_nonneg (by positivity)]
    have h3 : c ^ 2 / 2 ≤ u * S := by nlinarith
    have h4 : (u - S) ^ 2 / (u * S) ≤ (u - S) ^ 2 / (c ^ 2 / 2) :=
      div_le_div_of_nonneg_left hx (by positivity) h3
    refine h4.trans ?_
    have h5 : (u - S) ^ 2 / (c ^ 2 / 2) = 2 / c ^ 2 * (u - S) ^ 2 := by field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx
  · rw [max_eq_right h] at hq
    have e1 : invRoot c u ^ 2 = 2 / c := by
      rw [eq_div_iff hc.ne']; linear_combination 2 * hq
    rw [e1]
    have h1 : c / 2 ≤ S - u := by linarith
    have h2 : 1 ≤ 4 / c ^ 2 * (u - S) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : |1 - S * (2 / c)| ≤ 1 + 2 * B / c := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_of_pos (by positivity)]
      have : S * (2 / c) ≤ 2 * B / c := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hc.le
      linarith
    have h4 : |(u - S) / S| ≤ 2 / c ^ 2 * (u - S) ^ 2 := by
      rw [abs_div, abs_of_pos hS0, abs_sub_comm, abs_of_pos (by linarith)]
      rw [div_le_iff₀ hS0]
      have h5 : 1 ≤ 2 / c * (S - u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have h6 : 1 ≤ S / c := by rw [le_div_iff₀ hc]; linarith
      calc S - u = (S - u) * (1 * 1) := by ring
        _ ≤ (S - u) * ((2 / c * (S - u)) * (S / c)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 zero_le_one (by positivity)) (by linarith)
        _ = 2 / c ^ 2 * (u - S) ^ 2 * S := by field_simp; ring
    refine (abs_sub _ _).trans ?_
    have h7 : (1 + 2 * B / c) * 1 ≤ (1 + 2 * B / c) * (4 / c ^ 2 * (u - S) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [mul_one] at h7
    calc |1 - S * (2 / c)| + |(u - S) / S| ≤ (1 + 2 * B / c) * (4 / c ^ 2 * (u - S) ^ 2) + 2 / c ^ 2 * (u - S) ^ 2 :=
          add_le_add (h3.trans h7) h4
      _ = _ := by ring

/-- Expansion of the increment `γ(u) - γ(w)` with the slope at `S`. -/
theorem invRoot_expand {S : ℝ} (hS : c ≤ S) (u w : ℝ) :
    |invRoot c u - invRoot c w + invRoot c S ^ 3 / 2 * (u - w)|
      ≤ (rootBd c ^ 5 + rootBd c ^ 3 / c) * |u - w| * (|u - S| + |w - S|) := by
  have ha := invRoot_pos hc u
  have hb := invRoot_pos hc w
  have hs := invRoot_pos hc S
  have ha' := invRoot_le hc u
  have hb' := invRoot_le hc w
  have hs' := invRoot_le hc S
  have hG := rootBd_pos hc
  have la := invRoot_lip hc u S
  have lb := invRoot_lip hc w S
  have hrel := invRoot_rel hc u w
  have hk := max_sub_max_abs u w (c / 2)
  set α := invRoot c u with hα
  set β := invRoot c w with hβ
  set σ := invRoot c S with hσ
  set G := rootBd c with hGd
  set k := max u (c / 2) - max w (c / 2) with hkd
  set D := |u - S| + |w - S| with hD
  have hD0 : 0 ≤ D := by positivity
  -- first part: replace `u - w` by the difference of the truncated values
  have h1 : |α - β + σ ^ 3 / 2 * k| ≤ G ^ 5 * |u - w| * D := by
    have e1 : (α - β + σ ^ 3 / 2 * k) * (2 * (α + β)) = k * (α * (σ ^ 3 - α * β ^ 2) + β * (σ ^ 3 - α ^ 2 * β)) := by
      linear_combination 2 * hrel
    have h2 : |σ ^ 3 - α * β ^ 2| ≤ 2 * G ^ 2 * (|α - σ| + |β - σ|) := by
      have e2 : σ ^ 3 - α * β ^ 2 = -(β ^ 2 * (α - σ)) + -(σ * (β + σ) * (β - σ)) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β), abs_of_pos (by positivity : 0 < σ * (β + σ))]
      have b1 : β ^ 2 ≤ 2 * G ^ 2 := by nlinarith
      have b2 : σ * (β + σ) ≤ 2 * G ^ 2 := by nlinarith
      have b3 := mul_le_mul_of_nonneg_right b1 (abs_nonneg (α - σ))
      have b4 := mul_le_mul_of_nonneg_right b2 (abs_nonneg (β - σ))
      linarith
    have h3 : |σ ^ 3 - α ^ 2 * β| ≤ 2 * G ^ 2 * (|α - σ| + |β - σ|) := by
      have e2 : σ ^ 3 - α ^ 2 * β = -(α ^ 2 * (β - σ)) + -(σ * (α + σ) * (α - σ)) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_pos (by positivity : 0 < σ * (α + σ))]
      have b1 : α ^ 2 ≤ 2 * G ^ 2 := by nlinarith
      have b2 : σ * (α + σ) ≤ 2 * G ^ 2 := by nlinarith
      have b3 := mul_le_mul_of_nonneg_right b1 (abs_nonneg (β - σ))
      have b4 := mul_le_mul_of_nonneg_right b2 (abs_nonneg (α - σ))
      linarith
    have h4 : |α - σ| + |β - σ| ≤ G ^ 3 * D := by rw [hD, mul_add]; exact add_le_add la lb
    have h5 : |α * (σ ^ 3 - α * β ^ 2) + β * (σ ^ 3 - α ^ 2 * β)| ≤ (α + β) * (2 * G ^ 2 * (G ^ 3 * D)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
      have b1 : 2 * G ^ 2 * (|α - σ| + |β - σ|) ≤ 2 * G ^ 2 * (G ^ 3 * D) := mul_le_mul_of_nonneg_left h4 (by positivity)
      have b2 := mul_le_mul_of_nonneg_left (h2.trans b1) ha.le
      have b3 := mul_le_mul_of_nonneg_left (h3.trans b1) hb.le
      linarith
    have h6 : |α - β + σ ^ 3 / 2 * k| * (2 * (α + β)) ≤ G ^ 5 * |u - w| * D * (2 * (α + β)) := by
      have e3 := congrArg abs e1
      rw [abs_mul _ (2 * (α + β)), abs_mul k, abs_of_pos (by positivity : 0 < 2 * (α + β))] at e3
      rw [e3]
      calc _ ≤ |u - w| * ((α + β) * (2 * G ^ 2 * (G ^ 3 * D))) := mul_le_mul hk h5 (abs_nonneg _) (abs_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h6 (by positivity)
  -- second part: `u - w` and the truncated difference agree unless one of them is below `c/2`
  have h2 : |(u - w) - k| ≤ 2 / c * |u - w| * D := by
    by_cases hcase : c / 2 ≤ u ∧ c / 2 ≤ w
    · rw [hkd, max_eq_left hcase.1, max_eq_left hcase.2, sub_self, abs_zero]; positivity
    · have h3 : c / 2 ≤ D := by
        rw [not_and_or, not_le, not_le] at hcase
        have a1 := neg_abs_le (u - S)
        have a2 := neg_abs_le (w - S)
        have a3 := abs_nonneg (u - S)
        have a4 := abs_nonneg (w - S)
        rcases hcase with h | h <;> (rw [hD]; linarith)
      have h4 : |(u - w) - k| ≤ |u - w| := by
        rw [hkd]
        rcases le_total u (c / 2) with h5 | h5 <;> rcases le_total w (c / 2) with h6 | h6
        · rw [max_eq_right h5, max_eq_right h6, sub_self, sub_zero]
        · rw [max_eq_right h5, max_eq_left h6, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left h5, max_eq_right h6, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left h5, max_eq_left h6, sub_self, abs_zero]; exact abs_nonneg _
      refine h4.trans ?_
      have h5 : 1 ≤ 2 / c * D := by rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      calc |u - w| = |u - w| * 1 := (mul_one _).symm
        _ ≤ |u - w| * (2 / c * D) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
        _ = _ := by ring
  have e4 : α - β + σ ^ 3 / 2 * (u - w) = (α - β + σ ^ 3 / 2 * k) + σ ^ 3 / 2 * ((u - w) - k) := by ring
  rw [e4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < σ ^ 3 / 2)]
  have h5 : σ ^ 3 / 2 * |(u - w) - k| ≤ G ^ 3 / 2 * (2 / c * |u - w| * D) :=
    mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hs' 3) (by norm_num)) h2 (abs_nonneg _) (by positivity)
  calc _ ≤ G ^ 5 * |u - w| * D + G ^ 3 / 2 * (2 / c * |u - w| * D) := add_le_add h1 h5
    _ = _ := by field_simp

end

end CVNet.AnyLearner
