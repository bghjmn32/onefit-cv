import CVNet.AnyLearner.Restate
/-! # The studentized statistic and the interval

The event that the studentized statistic is at most `z` in absolute value is the event that the interval
`r ± z √(max V 0 / n)` contains the target. -/

namespace Freeze

/-- `|√n (r - s)| ≤ z √V` says that `s` lies in the interval `r ± z √(max V 0 / n)`. -/
theorem abs_le_iff_mem_Icc {n r s V z : ℝ} (hn : 0 < n) :
    |√n * (r - s)| ≤ z * √V ↔ s ∈ Set.Icc (r - z * √(max V 0 / n)) (r + z * √(max V 0 / n)) := by
  have hs : 0 < √n := Real.sqrt_pos.mpr hn
  have hmax : √(max V 0) = √V := by
    rcases le_total V 0 with h | h
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
    · rw [max_eq_left h]
  have hr : √(max V 0 / n) = √V / √n := by rw [Real.sqrt_div (le_max_right _ _), hmax]
  have h1 : |√n * (r - s)| ≤ z * √V ↔ |r - s| ≤ z * (√V / √n) := by
    rw [abs_mul, abs_of_pos hs, ← mul_div_assoc, le_div_iff₀ hs, mul_comm]
  rw [h1, hr, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h2, h3⟩; constructor <;> linarith
  · rintro ⟨h2, h3⟩; constructor <;> linarith

end Freeze
