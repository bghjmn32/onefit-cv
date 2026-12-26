import NoSignal.Final

/-! # Numerical values of the factors -/

namespace NoSignal

/-- numerical values of the ceiling `√(1 + (2/π) μ_K)`, `μ_K = (K-1)((K-2)/(K-1))^(K-2)`,
for five and ten folds -/
lemma ceiling_values :
    (1.440 < √(1 + 2 / Real.pi * (((5:ℝ) - 1) * ((5 - 2) / (5 - 1)) ^ (5 - 2))) ∧
      √(1 + 2 / Real.pi * (((5:ℝ) - 1) * ((5 - 2) / (5 - 1)) ^ (5 - 2))) < 1.441) ∧
    (1.798 < √(1 + 2 / Real.pi * (((10:ℝ) - 1) * ((10 - 2) / (10 - 1)) ^ (10 - 2))) ∧
      √(1 + 2 / Real.pi * (((10:ℝ) - 1) * ((10 - 2) / (10 - 1)) ^ (10 - 2))) < 1.799) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h0 := Real.pi_pos
  have lo : (2:ℝ) / 3.141593 < 2 / Real.pi := div_lt_div_of_pos_left (by norm_num) h0 h2
  have hi : 2 / Real.pi < (2:ℝ) / 3.141592 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h1
  set c := 2 / Real.pi with hc
  norm_num at lo hi ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  · rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith

/-- for two and three folds the ceiling is the label-linear value `√(1 + 2/π)` -/
lemma ceiling_two_three :
    ((2:ℝ) - 1) * ((2 - 2) / (2 - 1)) ^ (2 - 2) = 1 ∧ ((3:ℝ) - 1) * ((3 - 2) / (3 - 1)) ^ (3 - 2) = 1 := by
  constructor <;> norm_num

end NoSignal
