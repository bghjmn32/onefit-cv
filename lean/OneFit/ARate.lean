import OneFit.Base
/-! # The size of the error terms

Every error term of the assembly is at most a constant times `rate K b h ℓ` for `√(K b) ≤ h ≤ b / 4`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace OneFit
namespace BlkA

/-- The range of sizes of the theorem. -/
structure Sizes (K b h : ℕ) (ℓ : ℝ) : Prop where
  K2 : 2 ≤ K
  b2 : 2 ≤ b
  lo : √((K : ℝ) * b) ≤ h
  hi : 4 * h ≤ b
  one : 1 ≤ ℓ

namespace Sizes
variable {K b h : ℕ} {ℓ : ℝ} (S : Sizes K b h ℓ)
include S

/-! Elementary consequences. -/

theorem Kr : (2 : ℝ) ≤ K := by exact_mod_cast S.K2
theorem br : (2 : ℝ) ≤ b := by exact_mod_cast S.b2
theorem b_pos : (0 : ℝ) < b := by linarith [S.br]
theorem b_le_n : (b : ℝ) ≤ (K : ℝ) * b := le_mul_of_one_le_left S.b_pos.le (by linarith [S.Kr])
theorem n_pos : (0 : ℝ) < (K : ℝ) * b := S.b_pos.trans_le S.b_le_n
theorem sqrt_n_ge : (1 : ℝ) ≤ √((K : ℝ) * b) := by
  rw [Real.one_le_sqrt]; linarith [S.b_le_n, S.br]
theorem h_ge : (1 : ℝ) ≤ h := S.sqrt_n_ge.trans S.lo
theorem h_pos : (0 : ℝ) < h := by linarith [S.h_ge]
theorem h_pos' : 0 < h := by exact_mod_cast S.h_pos
theorem h_le : (h : ℝ) ≤ b := by
  have h1 : (4 : ℝ) * h ≤ b := by exact_mod_cast S.hi
  linarith [S.h_pos]
theorem h_le' : h ≤ b := by exact_mod_cast S.h_le
theorem sqrt_h_ge : (1 : ℝ) ≤ √(h : ℝ) := by rw [Real.one_le_sqrt]; exact S.h_ge
theorem sqrt_h_pos : (0 : ℝ) < √(h : ℝ) := by linarith [S.sqrt_h_ge]
theorem ℓ_pos : 0 < ℓ := by linarith [S.one]
theorem sqrt_b_le : √(b : ℝ) ≤ h := (Real.sqrt_le_sqrt S.b_le_n).trans S.lo

/-! The two parts of the rate. -/

theorem part1 : 0 < (K : ℝ) * b / (h * √(h : ℝ)) := div_pos S.n_pos (mul_pos S.h_pos S.sqrt_h_pos)
theorem part2 : 0 < ℓ ^ 3 * h / ((K : ℝ) * b) := div_pos (mul_pos (pow_pos S.ℓ_pos 3) S.h_pos) S.n_pos
theorem rate_pos : 0 < rate K b h ℓ := add_pos S.part1 S.part2
theorem part1_le : (K : ℝ) * b / (h * √(h : ℝ)) ≤ rate K b h ℓ := le_add_of_nonneg_right S.part2.le
theorem part2_le : ℓ ^ 3 * h / ((K : ℝ) * b) ≤ rate K b h ℓ := le_add_of_nonneg_left S.part1.le

/-- The term `√b / h` is at most the rate. -/
theorem r1 : √(b : ℝ) / h ≤ rate K b h ℓ := by
  refine le_trans ?_ S.part1_le
  rw [div_le_div_iff₀ S.h_pos (mul_pos S.h_pos S.sqrt_h_pos)]
  have h1 : √(b : ℝ) * √(h : ℝ) ≤ (K : ℝ) * b := by
    calc √(b : ℝ) * √(h : ℝ) ≤ √(b : ℝ) * √(b : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt S.h_le) (Real.sqrt_nonneg _)
      _ = b := Real.mul_self_sqrt S.b_pos.le
      _ ≤ _ := S.b_le_n
  calc √(b : ℝ) * (h * √(h : ℝ)) = (√(b : ℝ) * √(h : ℝ)) * h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 S.h_pos.le

/-- The term `ℓ³ h / b` is at most `K` times the rate. -/
theorem r3 : ℓ ^ 3 * h / b ≤ K * rate K b h ℓ := by
  have hK : (0 : ℝ) < K := by linarith [S.Kr]
  have hb := S.b_pos
  have e : ℓ ^ 3 * h / b = K * (ℓ ^ 3 * h / ((K : ℝ) * b)) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left S.part2_le hK.le

/-- `ℓ² ≤ ℓ³`, since `1 ≤ ℓ`. -/
theorem sq_le_cube : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ S.one (by norm_num)

/-- The term `ℓ² h / b` is at most `K` times the rate. -/
theorem r3' : ℓ ^ 2 * h / b ≤ K * rate K b h ℓ :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right S.sq_le_cube S.h_pos.le) S.b_pos.le).trans S.r3

/-- The term `ℓ² / b` is at most `K` times the rate. -/
theorem r3'' : ℓ ^ 2 / b ≤ K * rate K b h ℓ :=
  (div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg ℓ) S.h_ge) S.b_pos.le).trans S.r3'

/-- The term `ℓ² / √b` is at most `K` times the rate. -/
theorem r2 : ℓ ^ 2 / √(b : ℝ) ≤ K * rate K b h ℓ := by
  refine le_trans ?_ S.r3
  have hs : 0 < √(b : ℝ) := Real.sqrt_pos.mpr S.b_pos
  rw [div_le_div_iff₀ hs S.b_pos]
  calc ℓ ^ 2 * (b : ℝ) = ℓ ^ 2 * √(b : ℝ) * √(b : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt S.b_pos.le]
    _ ≤ ℓ ^ 3 * h * √(b : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul S.sq_le_cube S.sqrt_b_le hs.le (pow_nonneg S.ℓ_pos.le 3)) hs.le

/-- The term `ℓ / √h` is at most the rate: it is at most the first part if `ℓ h ≤ n` and at most the second part otherwise. -/
theorem r4 : ℓ / √(h : ℝ) ≤ rate K b h ℓ := by
  have hh := S.h_pos
  have hs := S.sqrt_h_pos
  have hn := S.n_pos
  have hℓ := S.ℓ_pos
  rcases le_total (ℓ * h) ((K : ℝ) * b) with h1 | h1
  · refine le_trans ?_ S.part1_le
    rw [div_le_div_iff₀ hs (mul_pos hh hs)]
    calc ℓ * (h * √(h : ℝ)) = ℓ * h * √(h : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hs.le
  · refine le_trans ?_ S.part2_le
    calc ℓ / √(h : ℝ) ≤ ℓ := div_le_self hℓ.le S.sqrt_h_ge
      _ ≤ ℓ ^ 2 := by nlinarith [S.one]
      _ ≤ ℓ ^ 3 * h / ((K : ℝ) * b) := by
          rw [le_div_iff₀ hn]
          calc ℓ ^ 2 * ((K : ℝ) * b) ≤ ℓ ^ 2 * (ℓ * h) := mul_le_mul_of_nonneg_left h1 (sq_nonneg ℓ)
            _ = _ := by ring

/-- The term `ℓ² / √n` is at most the rate. -/
theorem r5 : ℓ ^ 2 / √((K : ℝ) * b) ≤ rate K b h ℓ := by
  refine le_trans ?_ S.part2_le
  have hs : 0 < √((K : ℝ) * b) := by linarith [S.sqrt_n_ge]
  rw [div_le_div_iff₀ hs S.n_pos]
  calc ℓ ^ 2 * ((K : ℝ) * b) = ℓ ^ 2 * √((K : ℝ) * b) * √((K : ℝ) * b) := by rw [mul_assoc, Real.mul_self_sqrt S.n_pos.le]
    _ ≤ ℓ ^ 3 * h * √((K : ℝ) * b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul S.sq_le_cube S.lo hs.le (pow_nonneg S.ℓ_pos.le 3)) hs.le

/-- The term `b h^{-3/2}` is at most the rate. -/
theorem r6 : (b : ℝ) / h / √(h : ℝ) ≤ rate K b h ℓ := by
  rw [div_div]
  exact (div_le_div_of_nonneg_right S.b_le_n (mul_pos S.h_pos S.sqrt_h_pos).le).trans S.part1_le

/-- The term `1 / n` is at most the rate. -/
theorem r7 : 1 / ((K : ℝ) * b) ≤ rate K b h ℓ := by
  refine le_trans (div_le_div_of_nonneg_right ?_ S.n_pos.le) S.part2_le
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ S.one) S.h_ge

/-! The ratio `b / h`. -/

theorem ratio_ge : (1 : ℝ) ≤ (b : ℝ) / h := by rw [le_div_iff₀ S.h_pos]; linarith [S.h_le]
theorem ratio_le : (b : ℝ) / h ≤ (K : ℝ) * b := (div_le_self S.b_pos.le S.h_ge).trans S.b_le_n
theorem ratio_pos : (0 : ℝ) < (b : ℝ) / h := div_pos S.b_pos S.h_pos

/-- If `b ≤ B₀ h`, a constant is at most a constant times the rate. -/
theorem const_le {B₀ : ℝ} (hB : (b : ℝ) ≤ B₀ * h) : 1 ≤ K * B₀ * rate K b h ℓ := by
  have hK : (0 : ℝ) < K := by linarith [S.Kr]
  have hb := S.b_pos
  have hh := S.h_pos
  have hB0 : 0 < B₀ := by
    by_contra h1
    nlinarith [not_lt.mp h1]
  have h1 : (h : ℝ) / ((K : ℝ) * b) ≤ rate K b h ℓ :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hh.le (one_le_pow₀ S.one)) S.n_pos.le).trans S.part2_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ S.n_pos]
  nlinarith

end Sizes

/-- If the logarithmic condition fails, the number of points is bounded. -/
theorem small_of_log {K b h : ℕ} {ℓ : ℝ} (S : Sizes K b h ℓ) (hL : (h : ℝ) < 30 * Real.log (Real.exp 1 * b)) :
    (b : ℝ) ≤ 2 * 10 ^ 8 := by
  have hb := S.b_pos
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  set y : ℝ := Real.exp 1 * b with hy
  have hy0 : 0 < y := by positivity
  set w : ℝ := √(√y) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy0)
  have hw4 : w ^ 4 = y := by
    have h1 : w ^ 2 = √y := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = y := by rw [h1, Real.sq_sqrt hy0.le]
  have h1 : Real.log y ≤ 4 * w := by
    rw [← hw4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hw0
    push_cast; linarith
  have h2 : (h : ℝ) ≤ 120 * w := by linarith
  have h3 : (K : ℝ) * b ≤ (h : ℝ) ^ 2 := by
    have := Real.sq_sqrt S.n_pos.le
    rw [← this]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) S.lo 2
  have h4 : 2 * (b : ℝ) ≤ (120 * w) ^ 2 :=
    (mul_le_mul_of_nonneg_right S.Kr hb.le).trans (h3.trans (pow_le_pow_left₀ S.h_pos.le h2 2))
  have h5 : (b : ℝ) ≤ 7200 * w ^ 2 := by nlinarith
  have h6 : (b : ℝ) ^ 2 ≤ 7200 ^ 2 * (Real.exp 1 * b) := by
    rw [← hy, ← hw4]
    calc (b : ℝ) ^ 2 ≤ (7200 * w ^ 2) ^ 2 := pow_le_pow_left₀ hb.le h5 2
      _ = _ := by ring
  have h7 : (b : ℝ) ≤ 7200 ^ 2 * Real.exp 1 := by
    refine le_of_mul_le_mul_right ?_ hb
    calc (b : ℝ) * b = (b : ℝ) ^ 2 := by ring
      _ ≤ _ := h6
      _ = _ := by ring
  nlinarith

end BlkA
end OneFit
