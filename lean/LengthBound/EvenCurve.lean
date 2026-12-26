import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! # Three numbers of the tree curve

The curve is `ϱ₀ c = 0.724 - 1.24 arccos (c / 1800) / π`. Its value at `1620` and its increments at `1600` and at `1620` are placed in short
intervals: the value by the Taylor polynomials of the cosine at `0.4502` and `0.4518`, the increments by the mean value theorem, because the
derivative `-1 / √(1 - x²)` of the arccosine is monotone on `[0, 1)`. -/

open Set

namespace LengthBound

/-- `0.4502 ≤ arccos 0.9 ≤ 0.4518`. -/
lemma arccos_nine_tenths : 0.4502 ≤ Real.arccos 0.9 ∧ Real.arccos 0.9 ≤ 0.4518 := by
  have hπ := Real.pi_gt_d2
  constructor
  · have h := Real.sum_lt_cos (x := 0.4502) (by norm_num) (n := 4) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h1 := Real.arccos_le_arccos (show (0.9 : ℝ) ≤ Real.cos 0.4502 by norm_num; linarith)
    rwa [Real.arccos_cos (by norm_num) (by linarith)] at h1
  · have h := Real.cos_le_one_sub_sq_div_two_add_pow_four 0.4518
    norm_num at h
    have h1 := Real.arccos_le_arccos (show Real.cos 0.4518 ≤ (0.9 : ℝ) by norm_num; linarith)
    rwa [Real.arccos_cos (by norm_num) (by linarith)] at h1

/-- The increment of the arccosine between two points of `[0, 1)`. -/
lemma arccos_increment {x y p q : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) (hp : p ^ 2 * (1 - x ^ 2) ≤ 1) (hq0 : 0 ≤ q)
    (hq : 1 ≤ q ^ 2 * (1 - y ^ 2)) :
    p * (y - x) ≤ Real.arccos x - Real.arccos y ∧ Real.arccos x - Real.arccos y ≤ q * (y - x) := by
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_slope Real.arccos (fun z => -(1 / √(1 - z ^ 2))) hxy Real.continuous_arccos.continuousOn
    fun z hz => Real.hasDerivAt_arccos (by linarith [hz.1]) (by linarith [hz.2])
  have hd : 0 < y - x := by linarith
  have hw : 0 < 1 - ξ ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hw.le
  have hs0 := Real.sqrt_pos.2 hw
  set w := √(1 - ξ ^ 2)
  have h4 : Real.arccos x - Real.arccos y = 1 / w * (y - x) := by
    rw [eq_div_iff hd.ne'] at h3; linarith
  have h5 : p * w ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, hs, one_pow]
    exact (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg p)).trans hp
  have h6 : 1 ≤ q * w := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hs, one_pow]
    exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg q))
  rw [h4]
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ hs0).2 h5) hd.le, mul_le_mul_of_nonneg_right ((div_le_iff₀ hs0).2 h6) hd.le⟩

/-- **The three numbers of the tree curve.** For `ϱ₀ c = 0.724 - 1.24 arccos (c / 1800) / π`, the value at `1620` is within `0.0005` of
`0.545978`, and `1800` times the two increments, each with the factor `0.45`, is within 1% of `0.388163` and of `0.408019`. -/
theorem even_curve (ϱ₀ : ℕ → ℝ) (hϱ₀ : ∀ c : ℕ, ϱ₀ c = 0.724 - 1.24 * Real.arccos (c / 1800) / Real.pi) :
    |ϱ₀ 1620 - 0.545978| ≤ 0.0005 ∧ |1800 * (0.45 * (ϱ₀ 1601 - ϱ₀ 1600)) - 0.388163| ≤ 0.00388163 ∧
    |1800 * (0.45 * (ϱ₀ 1621 - ϱ₀ 1620)) - 0.408019| ≤ 0.00408019 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 : 0 < Real.pi := by linarith
  -- the increments, as multiples of `1 / π`
  have key : ∀ m n : ℕ, 1800 * (0.45 * (ϱ₀ m - ϱ₀ n)) = 1004.4 * (Real.arccos (n / 1800) - Real.arccos (m / 1800)) / Real.pi := fun m n => by
    rw [hϱ₀, hϱ₀]; ring
  have bound : ∀ {A lo hi : ℝ}, lo * 3.1416 ≤ A → A ≤ hi * 3.1415 → 0 ≤ lo → 0 ≤ hi → lo ≤ A / Real.pi ∧ A / Real.pi ≤ hi :=
    fun h1 h2 h3 h4 => ⟨(le_div_iff₀ p0).2 (by nlinarith), (div_le_iff₀ p0).2 (by nlinarith)⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := arccos_nine_tenths
    have h := bound (A := 1.24 * Real.arccos 0.9) (lo := 0.1776) (hi := 0.1784) (by linarith) (by linarith) (by norm_num) (by norm_num)
    rw [hϱ₀, show ((1620 : ℕ) : ℝ) / 1800 = 0.9 by norm_num, abs_le]
    constructor <;> linarith [h.1, h.2]
  · obtain ⟨a1, a2⟩ := arccos_increment (x := (1600 : ℕ) / 1800) (y := (1601 : ℕ) / 1800) (p := 2.18) (q := 2.19) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h := bound (A := 1004.4 * (Real.arccos ((1600 : ℕ) / 1800) - Real.arccos ((1601 : ℕ) / 1800))) (lo := 0.387) (hi := 0.3892)
      (by norm_num at a1 ⊢; linarith) (by norm_num at a2 ⊢; linarith) (by norm_num) (by norm_num)
    rw [key, abs_le]
    constructor <;> linarith [h.1, h.2]
  · obtain ⟨a1, a2⟩ := arccos_increment (x := (1620 : ℕ) / 1800) (y := (1621 : ℕ) / 1800) (p := 2.29) (q := 2.31) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h := bound (A := 1004.4 * (Real.arccos ((1620 : ℕ) / 1800) - Real.arccos ((1621 : ℕ) / 1800))) (lo := 0.4065) (hi := 0.4106)
      (by norm_num at a1 ⊢; linarith) (by norm_num at a2 ⊢; linarith) (by norm_num) (by norm_num)
    rw [key, abs_le]
    constructor <;> linarith [h.1, h.2]

end LengthBound
