import CVNet.StableTraining.GroupedDeletion
import CVNet.StableTraining.PairDeletion
/-! # Source terms of the grouped second-order recursion

Fix a deleted point `j` and sum the second-order effects of `j` and `r` over `r` with coefficients
`c_r`. The recursion of this sum is linearised along the run without `j`; here the source term is
bounded at each training point `s`. The bilinear part is `g''[X_s ξ^j, X_s ∑_r c_r ξ^{r|j}]`, so
the cancellation in the sum over `r` is kept. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

theorem norm_three_sq_le {V : Type*} [NormedAddCommGroup V] (a b c : V) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := c)) 2).trans (three_sq_le _ _ _)

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RunFam

/-- residual of the second-order recursion, linearised along the run without `j` -/
noncomputable def res2 (F : RunFam ι Θ E) (j r : ι) (t : ℕ) (s : ι) : E :=
  (F.gv ∅ t s - F.gv {r} t s) - (F.gv {j} t s - F.gv {r, j} t s) - F.mv {j} t s (F.δ j r t)

variable {F : RunFam ι Θ E} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ}

namespace Ctl
variable (C : F.Ctl T H h Λ τ w)
include C

/-- the source at the deleted point `j` itself -/
theorem pair_src_diag (c : ι → ℝ) {j : ι} (hj : j ∈ F.J) {t : ℕ} (ht : t ≤ T) {q : ℝ}
    (hq : q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h) :
    ‖∑ r ∈ F.J \ {j}, c r • F.res2 j r t j‖ ^ 2
      ≤ 3 * (H ^ 2 * ‖F.X j (∑ r ∈ F.J, c r • F.ξ ∅ r t)‖ ^ 2 + H ^ 2 * (3 * H ^ 3 * Λ) ^ 2 * c j ^ 2
        + (∑ r ∈ F.J, c r ^ 2) * (h ^ 2 * (H * q ^ 2) ^ 2)) := by
  have hH0 := C.H0; have hh := C.h0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E, L = fderiv ℝ (F.g t j) (F.X j (F.θ ∅ t)) := ⟨_, rfl⟩
  have hLle : ∀ v, ‖L v‖ ≤ H * ‖v‖ := fun v => by rw [hL]; exact C.fderiv_le t j _ v
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ι → E, ρ = fun r => F.res2 j r t j - L (F.X j (F.ξ ∅ r t)) := ⟨_, rfl⟩
  have hρle : ∀ r ∈ F.J \ {j}, ‖ρ r‖ ≤ H * q ^ 2 := by
    intro r hr
    have hrJ := (Finset.mem_sdiff.1 hr).1
    have hrj : r ≠ j := by simpa using (Finset.mem_sdiff.1 hr).2
    have h1 := (taylor_first (F.g t j) (C.smooth t j) (C.der t j) (F.X j (F.θ ∅ t))
      (F.X j (F.θ {r} t))).2
    have e1 : F.X j (F.θ ∅ t) - F.X j (F.θ {r} t) = F.X j (F.ξ ∅ r t) := by
      unfold ξ; rw [map_sub, insert_empty_eq]
    have e2 : F.res2 j r t j = F.g t j (F.X j (F.θ ∅ t)) - F.g t j (F.X j (F.θ {r} t)) := by
      unfold res2 gv mv; simp [hrj.symm]
    rw [e1, ← hL] at h1
    rw [hρ]
    show ‖F.res2 j r t j - L (F.X j (F.ξ ∅ r t))‖ ≤ _
    rw [e2]
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hH0.le)
    rw [hq]; exact C.read_le_q hrJ hj hrj.symm ht
  have hsum : ∑ r ∈ F.J \ {j}, c r • F.res2 j r t j
      = L (F.X j (∑ r ∈ F.J, c r • F.ξ ∅ r t)) + -(c j • L (F.X j (F.ξ ∅ j t)))
        + ∑ r ∈ F.J \ {j}, c r • ρ r := by
    have h2 : ∑ r ∈ F.J, c r • L (F.X j (F.ξ ∅ r t)) = c j • L (F.X j (F.ξ ∅ j t))
        + ∑ r ∈ F.J \ {j}, c r • L (F.X j (F.ξ ∅ r t)) := by
      rw [Finset.sdiff_singleton_eq_erase]
      exact (Finset.add_sum_erase F.J (fun r => c r • L (F.X j (F.ξ ∅ r t))) hj).symm
    have h3 : ∑ r ∈ F.J \ {j}, c r • ρ r = ∑ r ∈ F.J \ {j}, c r • F.res2 j r t j
        - ∑ r ∈ F.J \ {j}, c r • L (F.X j (F.ξ ∅ r t)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hρ, smul_sub]
    simp only [map_sum, map_smul]
    rw [h2, h3]
    abel
  rw [hsum]
  refine (norm_three_sq_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLle _) 2
  · rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm,
      ← mul_pow H (3 * H ^ 3 * Λ) 2]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    exact (hLle _).trans (mul_le_mul_of_nonneg_left
      (C.read_self_le (D := ∅) (by simp) (by simpa using hj) ht j) hH0.le)
  · refine (norm_sum_smul_sq_le_card _ c ρ
      (C.card_le _ Finset.sdiff_subset) hρle).trans ?_
    exact mul_le_mul_of_nonneg_right (sum_sq_mono Finset.sdiff_subset c) (by positivity)

/-- second-order expansion along the run without `j`: bilinear part and remainder -/
theorem res2_expand {j r s : ι} (hr : r ∈ F.J) (hj : j ∈ F.J) (hs : s ∈ F.J) (hrj : r ≠ j)
    (hsj : s ≠ j) (hsr : s ≠ r) {t : ℕ} (ht : t ≤ T) {q : ℝ}
    (hq : q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h) (hq1 : q ≤ 1) :
    ‖F.res2 j r t s - fderiv ℝ (fderiv ℝ (F.g t s)) (F.X s (F.θ {j} t)) (F.X s (F.ξ ∅ j t))
        (F.X s (F.ξ {j} r t))‖
      ≤ H * (3 * q * ‖F.X s (F.δ j r t)‖ + ‖F.X s (F.δ j r t)‖ ^ 2 + 2 * q ^ 3) := by
  have h1 := taylor_second (F.g t s) (C.smooth t s) (C.der t s) (F.X s (F.θ {j} t))
    (F.X s (F.θ ∅ t)) (F.X s (F.θ {r, j} t)) (F.X s (F.θ {r} t))
  have e1 : F.X s (F.θ {j} t) - F.X s (F.θ ∅ t) = -F.X s (F.ξ ∅ j t) := by
    unfold ξ; rw [map_sub, insert_empty_eq]; abel
  have e2 : F.X s (F.θ {j} t) - F.X s (F.θ {r, j} t) = F.X s (F.ξ {j} r t) := by
    unfold ξ; rw [map_sub]
  have e3 : F.X s (F.θ {j} t) - F.X s (F.θ ∅ t) - F.X s (F.θ {r, j} t) + F.X s (F.θ {r} t)
      = -F.X s (F.δ j r t) := by rw [read_δ]; abel
  rw [e3, e1, e2] at h1
  have e4 : F.res2 j r t s - fderiv ℝ (fderiv ℝ (F.g t s)) (F.X s (F.θ {j} t)) (F.X s (F.ξ ∅ j t))
        (F.X s (F.ξ {j} r t))
      = -(F.g t s (F.X s (F.θ {j} t)) - F.g t s (F.X s (F.θ ∅ t)) - F.g t s (F.X s (F.θ {r, j} t))
          + F.g t s (F.X s (F.θ {r} t))
          - fderiv ℝ (F.g t s) (F.X s (F.θ {j} t)) (-F.X s (F.δ j r t))
          - fderiv ℝ (fderiv ℝ (F.g t s)) (F.X s (F.θ {j} t)) (-F.X s (F.ξ ∅ j t))
              (F.X s (F.ξ {j} r t))) := by
    unfold res2 gv mv
    simp only [Finset.notMem_empty, ite_false, Finset.mem_singleton, Finset.mem_insert, hsj, hsr,
      or_self, map_neg, _root_.neg_apply]
    abel
  rw [e4, norm_neg]
  refine h1.trans ?_
  have ha : ‖F.X s (F.ξ ∅ j t)‖ ≤ q := by rw [hq]; exact C.read_le_q hj hs hsj ht
  have hc : ‖F.X s (F.ξ {j} r t)‖ ≤ q := by rw [hq]; exact C.read_le_q' hr hs hrj hsj hsr ht
  have h2 := quad_err (norm_nonneg _) (norm_nonneg (F.X s (F.ξ {j} r t)))
    (norm_nonneg (F.X s (F.δ j r t))) ha hc hq1
  rw [norm_neg, norm_neg, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) C.H0.le
  have h3 : 2 * q ^ 2 * ‖F.X s (F.ξ ∅ j t)‖ ≤ 2 * q ^ 2 * q := mul_le_mul_of_nonneg_left ha (by positivity)
  nlinarith [h3]

/-- the source at a training point `s ≠ j` -/
theorem pair_src_off (c : ι → ℝ) {j s : ι} (hj : j ∈ F.J) (hs : s ∈ F.J) (hsj : s ≠ j) {t : ℕ}
    (ht : t ≤ T) {q : ℝ} (hq : q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h) (hq1 : q ≤ 1) :
    ‖∑ r ∈ F.J \ {j}, c r • F.res2 j r t s‖ ^ 2
      ≤ 3 * ((49 * H ^ 7 * Λ ^ 2 * q) ^ 2 * c s ^ 2
        + H ^ 2 * q ^ 2 * (2 * ‖F.X s (∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t)‖ ^ 2
            + 2 * ((3 * H ^ 3 * Λ) ^ 2 * c s ^ 2))
        + (∑ r ∈ F.J, c r ^ 2) * ∑ r ∈ F.J \ {j}, 3 * H ^ 2 * (9 * q ^ 2 * ‖F.X s (F.δ j r t)‖ ^ 2
            + ‖F.X s (F.δ j r t)‖ ^ 4 + 4 * q ^ 6)) := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hsA : s ∈ F.J \ {j} := by simp [hs, hsj]
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] E, B = fderiv ℝ (fderiv ℝ (F.g t s)) (F.X s (F.θ {j} t))
    (F.X s (F.ξ ∅ j t)) := ⟨_, rfl⟩
  have hBle : ∀ v, ‖B v‖ ≤ H * q * ‖v‖ := fun v => by
    rw [hB]
    refine (C.norm_snd_le t s _ _ v).trans ?_
    have : ‖F.X s (F.ξ ∅ j t)‖ ≤ q := by rw [hq]; exact C.read_le_q hj hs hsj ht
    gcongr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ι → E, ρ = fun r => F.res2 j r t s - B (F.X s (F.ξ {j} r t)) := ⟨_, rfl⟩
  have hsum : ∑ r ∈ F.J \ {j}, c r • F.res2 j r t s
      = c s • F.res2 j s t s
        + B (F.X s (∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t) - c s • F.X s (F.ξ {j} s t))
        + ∑ r ∈ (F.J \ {j}).erase s, c r • ρ r := by
    have h1 : ∑ r ∈ F.J \ {j}, c r • F.res2 j r t s = c s • F.res2 j s t s
        + ∑ r ∈ (F.J \ {j}).erase s, c r • F.res2 j r t s := (Finset.add_sum_erase _ _ hsA).symm
    have h2 : F.X s (∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t) - c s • F.X s (F.ξ {j} s t)
        = ∑ r ∈ (F.J \ {j}).erase s, c r • F.X s (F.ξ {j} r t) := by
      rw [map_sum, ← Finset.add_sum_erase _ _ hsA, map_smul, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun r _ => map_smul _ _ _
    have h3 : ∑ r ∈ (F.J \ {j}).erase s, c r • ρ r = ∑ r ∈ (F.J \ {j}).erase s, c r • F.res2 j r t s
        - ∑ r ∈ (F.J \ {j}).erase s, c r • B (F.X s (F.ξ {j} r t)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hρ, smul_sub]
    rw [h1, h2, h3, map_sum]
    simp only [map_smul]
    abel
  rw [hsum]
  refine (norm_three_sq_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- the term `r = s`
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    have e1 : F.res2 j s t s = (F.g t s (F.X s (F.θ ∅ t)) - F.g t s (F.X s (F.θ {j} t)))
        - fderiv ℝ (F.g t s) (F.X s (F.θ {j} t)) (F.X s (F.δ j s t)) := by
      unfold res2 gv mv; simp [hsj]
    rw [e1]
    have h1 := (taylor_first (F.g t s) (C.smooth t s) (C.der t s) (F.X s (F.θ ∅ t))
      (F.X s (F.θ {j} t))).1
    have e2 : F.X s (F.θ ∅ t) - F.X s (F.θ {j} t) = F.X s (F.ξ ∅ j t) := by
      unfold ξ; rw [map_sub, insert_empty_eq]
    rw [e2] at h1
    have h2 : ‖F.X s (F.ξ ∅ j t)‖ ≤ q := by rw [hq]; exact C.read_le_q hj hs hsj ht
    have h3 : ‖F.X s (F.δ j s t)‖ ≤ 48 * H ^ 6 * Λ ^ 2 * q := by
      refine (C.read_le s _).trans ((mul_le_mul_of_nonneg_left
        (C.pair_deletion hj hs hsj.symm t ht) (by positivity)).trans (le_of_eq ?_))
      rw [hq]; field_simp; ring
    have h4 := C.fderiv_le t s (F.X s (F.θ {j} t)) (F.X s (F.δ j s t))
    have h5 : H * q ≤ H ^ 7 * Λ ^ 2 * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq0
      have := mono_le hH hΛ le_rfl (c := 1) (c' := 1) le_rfl (by norm_num)
        (show 1 ≤ 7 by norm_num) (show 0 ≤ 2 by norm_num) (le_refl 0)
      norm_num at this
      linarith
    refine (norm_sub_le _ _).trans ?_
    have h6 := mul_le_mul_of_nonneg_left h2 hH0.le
    have h7 := mul_le_mul_of_nonneg_left h3 hH0.le
    calc _ ≤ H * q + H * (48 * H ^ 6 * Λ ^ 2 * q) := add_le_add (h1.trans h6) (h4.trans h7)
      _ ≤ 49 * H ^ 7 * Λ ^ 2 * q := by nlinarith [h5]
  · -- the bilinear part
    refine (pow_le_pow_left₀ (norm_nonneg _) (hBle _) 2).trans ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := norm_add_sq_le_two (F.X s (∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t))
      (-(c s • F.X s (F.ξ {j} s t)))
    rw [← sub_eq_add_neg, norm_neg] at h1
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (C.read_self_le (D := {j}) (by simp) hsA ht s) 2) (sq_nonneg _)
  · -- the remainder
    have hρle : ∀ r ∈ (F.J \ {j}).erase s, ‖ρ r‖ ^ 2 ≤ 3 * H ^ 2 * (9 * q ^ 2 * ‖F.X s (F.δ j r t)‖ ^ 2
        + ‖F.X s (F.δ j r t)‖ ^ 4 + 4 * q ^ 6) := by
      intro r hr
      obtain ⟨hrs, hrA⟩ := Finset.mem_erase.1 hr
      have hrJ := (Finset.mem_sdiff.1 hrA).1
      have hrj : r ≠ j := by simpa using (Finset.mem_sdiff.1 hrA).2
      have h1 := C.res2_expand hrJ hj hs hrj hsj hrs.symm ht hq hq1
      rw [← hB] at h1
      rw [hρ]
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      have h2 := three_sq_le (3 * q * ‖F.X s (F.δ j r t)‖) (‖F.X s (F.δ j r t)‖ ^ 2) (2 * q ^ 3)
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg H)
      nlinarith [h3]
    refine (norm_sum_smul_sq_le _ c ρ).trans ?_
    refine mul_le_mul (sum_sq_mono ((Finset.erase_subset _ _).trans Finset.sdiff_subset) c) ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine (Finset.sum_le_sum hρle).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity

end Ctl
end RunFam
end CVNet.StableTraining
