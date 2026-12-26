import Mathlib
/-! # The window of source counts is nonempty

The trace reading uses `h` sources per fold with `b ^ τ ≤ h ≤ b ^ (1 - τ)`. For every fixed `0 < τ < 1/2` this window contains an integer `h`,
`1 ≤ h ≤ b`, as soon as `b` is large (`source_window_nonempty`); for `τ > 1/2` it contains none once `b ≥ 2` (`source_window_empty`),
so the condition `τ < 1/2` cannot be weakened to `τ > 0`: for `τ > 1/2` a statement "for all `h` in the window" is empty. -/

namespace CVNet

/-- For `0 < τ < 1/2` and all large `b` there is an integer `h` with `1 ≤ h ≤ b` and `b ^ τ ≤ h ≤ b ^ (1 - τ)`. -/
theorem source_window_nonempty {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 - 2 * τ)) Filter.atTop Filter.atTop := tendsto_rpow_atTop (by linarith)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop 2)
  refine ⟨max 1 ⌈X⌉₊, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have h2 : (2 : ℝ) ≤ (b : ℝ) ^ (1 - 2 * τ) :=
    hX b ((Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hb))
  have h3 : (1 : ℝ) ≤ (b : ℝ) ^ τ := Real.one_le_rpow hb1' hτ.le
  have h4 : (b : ℝ) ^ (1 - τ) = (b : ℝ) ^ τ * (b : ℝ) ^ (1 - 2 * τ) := by
    rw [← Real.rpow_add hb0]
    congr 1
    ring
  have h5 : ((⌈(b : ℝ) ^ τ⌉₊ : ℕ) : ℝ) < (b : ℝ) ^ τ + 1 := Nat.ceil_lt_add_one (by linarith)
  have h6 : ((⌈(b : ℝ) ^ τ⌉₊ : ℕ) : ℝ) ≤ (b : ℝ) ^ (1 - τ) := by
    rw [h4]
    nlinarith
  refine ⟨⌈(b : ℝ) ^ τ⌉₊, Nat.one_le_ceil_iff.2 (by linarith), ?_, Nat.le_ceil _, h6⟩
  have h7 : (b : ℝ) ^ (1 - τ) ≤ b := by
    calc (b : ℝ) ^ (1 - τ) ≤ (b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1' (by linarith)
      _ = b := Real.rpow_one _
  exact_mod_cast h6.trans h7

/-- For `τ > 1/2` the window is empty as soon as `b ≥ 2`. -/
theorem source_window_empty {τ : ℝ} (hτ : 1 / 2 < τ) {b : ℕ} (hb : 2 ≤ b) :
    ¬ ∃ h : ℕ, (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) := by
  rintro ⟨h, h1, h2⟩
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le one_lt_two hb)
  exact absurd (h1.trans h2) (not_le.2 (Real.rpow_lt_rpow_of_exponent_lt hb1 (by linarith)))

end CVNet
