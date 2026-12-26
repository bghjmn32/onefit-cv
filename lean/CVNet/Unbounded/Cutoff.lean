import CVNet.Reading.Rademacher
/-! # A smooth cutoff function -/

open MeasureTheory Finset

namespace CVNet

/-- Smooth cutoff function. -/
noncomputable def cutφ (s : ℝ) : ℝ := s * Real.smoothTransition (2 - s ^ 2)

theorem cutφ_contDiff (n : ℕ∞) : ContDiff ℝ n cutφ := by
  unfold cutφ
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

theorem cutφ_eq {s : ℝ} (h : |s| ≤ 1) : cutφ s = s := by
  have h1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  rw [cutφ, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem cutφ_eq_zero {s : ℝ} (h : 2 ≤ s ^ 2) : cutφ s = 0 := by
  rw [cutφ, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem abs_cutφ_le (s : ℝ) : |cutφ s| ≤ |s| := by
  rw [cutφ, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem abs_cutφ_le_two (s : ℝ) : |cutφ s| ≤ 2 := by
  by_cases h : 2 ≤ s ^ 2
  · rw [cutφ_eq_zero h]; norm_num
  · refine (abs_cutφ_le s).trans ?_
    have h1 : |s| ^ 2 < 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg s]

theorem abs_sub_cutφ_le (s : ℝ) (q : ℕ) : |s - cutφ s| ≤ |s| ^ (q + 1) := by
  by_cases h : |s| ≤ 1
  · rw [cutφ_eq h, sub_self, abs_zero]; positivity
  · have h1 : 1 ≤ |s| := (not_le.mp h).le
    have h0 := Real.smoothTransition.nonneg (2 - s ^ 2)
    have h2 := Real.smoothTransition.le_one (2 - s ^ 2)
    have h3 : s - cutφ s = s * (1 - Real.smoothTransition (2 - s ^ 2)) := by unfold cutφ; ring
    rw [h3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.smoothTransition (2 - s ^ 2))]
    calc |s| * (1 - Real.smoothTransition (2 - s ^ 2)) ≤ |s| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |s| ^ 1 := by rw [mul_one, pow_one]
      _ ≤ |s| ^ (q + 1) := pow_le_pow_right₀ h1 (by omega)

theorem cutφ_hasCompactSupport : HasCompactSupport cutφ := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-2 : ℝ) 2) isCompact_Icc fun s hs => ?_
  have h1 : ¬ 2 ≤ s ^ 2 := fun h => hs (cutφ_eq_zero h)
  constructor <;> nlinarith

theorem exists_cutφ_bound : ∃ C : ℝ, 1 ≤ C ∧ (∀ i ≤ 3, ∀ s, ‖iteratedFDeriv ℝ i cutφ s‖ ≤ C) ∧ ∀ s, |deriv cutφ s| ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ s, ‖iteratedFDeriv ℝ i cutφ s‖ ≤ C := fun i =>
    ((cutφ_contDiff i).continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
      (cutφ_hasCompactSupport.iteratedFDeriv i)
  choose C hC using h
  obtain ⟨D, hD⟩ := ((cutφ_contDiff 1).continuous_deriv le_rfl).bounded_above_of_compact_support cutφ_hasCompactSupport.deriv
  refine ⟨1 + |C 0| + |C 1| + |C 2| + |C 3| + |D|, by nlinarith [abs_nonneg (C 0), abs_nonneg (C 1), abs_nonneg (C 2), abs_nonneg (C 3), abs_nonneg D],
    fun i hi s => (hC i s).trans ?_, fun s => (hD s).trans ?_⟩
  · have h0 := abs_nonneg (C 0)
    have h1 := abs_nonneg (C 1)
    have h2 := abs_nonneg (C 2)
    have h3 := abs_nonneg (C 3)
    have h4 := abs_nonneg D
    interval_cases i
    · linarith [le_abs_self (C 0)]
    · linarith [le_abs_self (C 1)]
    · linarith [le_abs_self (C 2)]
    · linarith [le_abs_self (C 3)]
  · linarith [le_abs_self D, abs_nonneg (C 0), abs_nonneg (C 1), abs_nonneg (C 2), abs_nonneg (C 3)]

/-- Common bound for the derivatives of order zero to three of the cutoff. -/
noncomputable def cutC : ℝ := exists_cutφ_bound.choose
theorem one_le_cutC : 1 ≤ cutC := exists_cutφ_bound.choose_spec.1
theorem cutφ_iter_le {i : ℕ} (hi : i ≤ 3) (s : ℝ) : ‖iteratedFDeriv ℝ i cutφ s‖ ≤ cutC := exists_cutφ_bound.choose_spec.2.1 i hi s
theorem abs_deriv_cutφ_le (s : ℝ) : |deriv cutφ s| ≤ cutC := exists_cutφ_bound.choose_spec.2.2 s

theorem deriv_cutφ_eq_one {s : ℝ} (h : |s| < 1) : deriv cutφ s = 1 := by
  have h1 : cutφ =ᶠ[nhds s] fun s => s := by
    have h2 : {s : ℝ | |s| < 1} ∈ nhds s := (isOpen_lt continuous_abs continuous_const).mem_nhds h
    filter_upwards [h2] with u hu using cutφ_eq (le_of_lt hu)
  rw [h1.deriv_eq]; exact deriv_id s

theorem cut_score_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 3 f) {C : ℝ} {c : ℕ}
    (hC : 1 ≤ C) (h : ∀ e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f e‖ ≤ C * (1 + ‖e‖) ^ c) {m : ℝ} (hm : 1 ≤ m) (e : E) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun e => cutφ (f e / m)) e‖ ≤ 6 * cutC * C ^ 3 * (1 + ‖e‖) ^ (3 * c) := by
  have hcC := one_le_cutC
  have hm0 : 0 < m := by linarith
  set D : ℝ := C * (1 + ‖e‖) ^ c with hD
  have hp : (1 : ℝ) ≤ (1 + ‖e‖) ^ c := one_le_pow₀ (by linarith [norm_nonneg e])
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC hp
  have hg : ContDiff ℝ 3 fun e => m⁻¹ • f e := contDiff_const.fun_smul hf
  have heq : (fun e => cutφ (f e / m)) = cutφ ∘ fun e => m⁻¹ • f e := by
    funext e; simp [div_eq_inv_mul]
  rw [heq]
  have h1 := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := cutφ) (f := fun e => m⁻¹ • f e) (n := i) (N := 3)
    (cutφ_contDiff 3) hg (by exact_mod_cast hi) e (C := cutC) (D := D)
    (fun j hj => cutφ_iter_le (hj.trans hi) _) (fun j hj1 hj => by
      have h2 : ‖iteratedFDeriv ℝ j (fun e => m⁻¹ • f e) e‖ ≤ D := by
        have h3 : iteratedFDeriv ℝ j (fun e => m⁻¹ • f e) e = m⁻¹ • iteratedFDeriv ℝ j f e := by
          have h4 : (fun e => m⁻¹ • f e) = m⁻¹ • f := rfl
          rw [h4]
          exact iteratedFDeriv_const_smul_apply ((hf.of_le (by exact_mod_cast hj.trans hi)).contDiffAt)
        rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm0)]
        calc m⁻¹ * ‖iteratedFDeriv ℝ j f e‖ ≤ 1 * D :=
              mul_le_mul (inv_le_one_of_one_le₀ hm) (h e j (hj.trans hi)) (norm_nonneg _) zero_le_one
          _ = D := one_mul _
      exact h2.trans (le_self_pow₀ hD1 (by omega)))
  refine h1.trans ?_
  have hfac : ((i.factorial : ℕ) : ℝ) ≤ 6 := by
    have : i.factorial ≤ Nat.factorial 3 := Nat.factorial_le hi
    have h6 : Nat.factorial 3 = 6 := rfl
    exact_mod_cast h6 ▸ this
  calc (i.factorial : ℝ) * cutC * D ^ i ≤ 6 * cutC * D ^ 3 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hfac (by linarith)) (pow_le_pow_right₀ hD1 hi) (by positivity) (by positivity)
    _ = 6 * cutC * C ^ 3 * (1 + ‖e‖) ^ (3 * c) := by rw [hD, mul_pow, ← pow_mul, mul_comm c 3]; ring

end CVNet
