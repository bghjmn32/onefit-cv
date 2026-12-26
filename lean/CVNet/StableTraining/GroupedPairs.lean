import CVNet.StableTraining.PairSources
/-! # Weighted sums of second-order deletion effects

For arbitrary coefficients `c`, the squares of `∑_r c_r δ^{jr}` summed over the first deleted
point `j` are at most `O(|c|₂² / n)`. The maximum over time is taken after the sum over `j`; this
is where a common envelope for all runs is used. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the numerical comparison for the total source -/
theorem pair_src_numeric {H Λ τ : ℝ} (hH : 1 ≤ H) (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) {m z Q : ℝ}
    (hm : m = 3 * H ^ 3 * Λ) (hz : z = 3400 * H ^ 16 * Λ ^ 7 * τ ^ 4)
    (hQ : Q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2) :
    3 * (H ^ 4 * z ^ 2 + H ^ 2 * m ^ 2 + H ^ 2 * Q ^ 4)
      + 3 * ((49 * H ^ 7 * Λ ^ 2 * Q) ^ 2 + H ^ 2 * Q ^ 2 * (2 * (H ^ 2 * z ^ 2) + 2 * m ^ 2)
        + 3 * H ^ 2 * (9 * Q ^ 2 * (48 * H ^ 6 * Λ ^ 2 * Q) ^ 2 + (48 * H ^ 6 * Λ ^ 2 * Q) ^ 4
          + 4 * Q ^ 6)) ≤ (8100000 * H ^ 27 * Λ ^ 10 * τ ^ 6) ^ 2 := by
  have mm : ∀ (c : ℝ) (a b d : ℕ), 0 ≤ c → a ≤ 54 → b ≤ 20 → d ≤ 12 →
      c * H ^ a * Λ ^ b * τ ^ d ≤ c * H ^ 54 * Λ ^ 20 * τ ^ 12 :=
    fun c a b d hc ha hb hd => mono_le hH hΛ hτ le_rfl hc ha hb hd
  have h1 := mm 34680000 36 14 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := mm 27 8 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := mm 4009008 30 12 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := mm 8326668 28 10 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := mm 80180160000 50 20 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := mm 62424 22 8 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := mm 249392369664 42 16 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := mm 63844446633984 54 20 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := mm 55612958976 44 18 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : 3 * (H ^ 4 * z ^ 2 + H ^ 2 * m ^ 2 + H ^ 2 * Q ^ 4)
      + 3 * ((49 * H ^ 7 * Λ ^ 2 * Q) ^ 2 + H ^ 2 * Q ^ 2 * (2 * (H ^ 2 * z ^ 2) + 2 * m ^ 2)
        + 3 * H ^ 2 * (9 * Q ^ 2 * (48 * H ^ 6 * Λ ^ 2 * Q) ^ 2 + (48 * H ^ 6 * Λ ^ 2 * Q) ^ 4
          + 4 * Q ^ 6))
      = 34680000 * H ^ 36 * Λ ^ 14 * τ ^ 8 + 27 * H ^ 8 * Λ ^ 2 * τ ^ 0
        + 4009008 * H ^ 30 * Λ ^ 12 * τ ^ 8 + 8326668 * H ^ 28 * Λ ^ 10 * τ ^ 4
        + 80180160000 * H ^ 50 * Λ ^ 20 * τ ^ 12 + 62424 * H ^ 22 * Λ ^ 8 * τ ^ 4
        + 249392369664 * H ^ 42 * Λ ^ 16 * τ ^ 8 + 63844446633984 * H ^ 54 * Λ ^ 20 * τ ^ 8
        + 55612958976 * H ^ 44 * Λ ^ 18 * τ ^ 12 := by
    rw [hm, hz, hQ]; ring
  have e2 : (8100000 * H ^ 27 * Λ ^ 10 * τ ^ 6) ^ 2 = 65610000000000 * H ^ 54 * Λ ^ 20 * τ ^ 12 := by ring
  have h0 : 0 ≤ H ^ 54 * Λ ^ 20 * τ ^ 12 := by
    have : 0 ≤ H := by linarith
    have : 0 ≤ Λ := by linarith
    have : 0 ≤ τ := by linarith
    positivity
  rw [e1, e2]
  linarith

namespace RunFam
variable {F : RunFam ι Θ E} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ}

namespace Ctl
variable (C : F.Ctl T H h Λ τ w)
include C

/-- total size of the sources, summed over the deleted point and over the training points -/
theorem pair_src_total (c : ι → ℝ) {t : ℕ} (ht : t ≤ T) :
    ∑ j ∈ F.J, ∑ s ∈ F.J, ‖∑ r ∈ F.J \ {j}, c r • F.res2 j r t s‖ ^ 2
      ≤ (8100000 * H ^ 27 * Λ ^ 10 * τ ^ 6) ^ 2 * ∑ r ∈ F.J, c r ^ 2 := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ r ∈ F.J, c r ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hh]
    exact (mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans C.small
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 3 * H ^ 3 * Λ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 3400 * H ^ 16 * Λ ^ 7 * τ ^ 4 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 48 * H ^ 6 * Λ ^ 2 * q := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hzh : H * h * (z / h) = H * z := by field_simp
  -- grouped first-order bound with one point already deleted
  have hZ : ∀ j ∈ F.J, (H * h * ‖∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t‖) ^ 2 ≤ H ^ 2 * z ^ 2 * S := by
    intro j _
    have h1 := C.grouped_deletion (D := {j}) (by simp) c ht
    rw [← hz] at h1
    have h2 : ∑ r ∈ F.J \ {j}, c r ^ 2 ≤ S := hS ▸ sum_sq_mono Finset.sdiff_subset c
    calc (H * h * ‖∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t‖) ^ 2
        = (H * h) ^ 2 * ‖∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t‖ ^ 2 := by ring
      _ ≤ (H * h) ^ 2 * ((z / h) ^ 2 * S) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (H * h * (z / h)) ^ 2 * S := by ring
      _ = H ^ 2 * z ^ 2 * S := by rw [hzh]; ring
  have hZ0 : (H * h * ‖∑ r ∈ F.J, c r • F.ξ ∅ r t‖) ^ 2 ≤ H ^ 2 * z ^ 2 * S := by
    have h1 := C.grouped_deletion (D := ∅) (by simp) c ht
    rw [← hz, Finset.sdiff_empty, ← hS] at h1
    calc (H * h * ‖∑ r ∈ F.J, c r • F.ξ ∅ r t‖) ^ 2
        = (H * h) ^ 2 * ‖∑ r ∈ F.J, c r • F.ξ ∅ r t‖ ^ 2 := by ring
      _ ≤ (H * h) ^ 2 * ((z / h) ^ 2 * S) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (H * h * (z / h)) ^ 2 * S := by ring
      _ = H ^ 2 * z ^ 2 * S := by rw [hzh]; ring
  have hδ : ∀ j ∈ F.J, ∀ r ∈ F.J \ {j}, H * h * ‖F.δ j r t‖ ≤ g := by
    intro j hj r hr
    have hrJ := (Finset.mem_sdiff.1 hr).1
    have hrj : r ≠ j := by simpa using (Finset.mem_sdiff.1 hr).2
    refine (mul_le_mul_of_nonneg_left (C.pair_deletion hj hrJ hrj.symm t ht) (by positivity)).trans
      (le_of_eq ?_)
    rw [hg, hq]; field_simp; ring
  -- one deleted point
  have hone : ∀ j ∈ F.J, ∑ s ∈ F.J, ‖∑ r ∈ F.J \ {j}, c r • F.res2 j r t s‖ ^ 2
      ≤ 3 * (H ^ 2 * ‖F.X j (∑ r ∈ F.J, c r • F.ξ ∅ r t)‖ ^ 2 + H ^ 2 * m ^ 2 * c j ^ 2
          + S * (h ^ 2 * (H * q ^ 2) ^ 2))
        + 3 * ((49 * H ^ 7 * Λ ^ 2 * q) ^ 2 * S
          + H ^ 2 * q ^ 2 * (2 * (H ^ 2 * z ^ 2 * S) + 2 * (m ^ 2 * S))
          + S * (h ^ 2 * (3 * H ^ 2 * (9 * q ^ 2 * g ^ 2 + g ^ 4 + 4 * (h ^ 2 * q ^ 6))))) := by
    intro j hj
    obtain ⟨O, hO⟩ : ∃ O : ι → ℝ, O = fun s => 3 * ((49 * H ^ 7 * Λ ^ 2 * q) ^ 2 * c s ^ 2
        + H ^ 2 * q ^ 2 * (2 * ‖F.X s (∑ r ∈ F.J \ {j}, c r • F.ξ {j} r t)‖ ^ 2
            + 2 * (m ^ 2 * c s ^ 2))
        + S * ∑ r ∈ F.J \ {j}, 3 * H ^ 2 * (9 * q ^ 2 * ‖F.X s (F.δ j r t)‖ ^ 2
            + ‖F.X s (F.δ j r t)‖ ^ 4 + 4 * q ^ 6)) := ⟨_, rfl⟩
    have hO0 : ∀ s, 0 ≤ O s := fun s => by
      rw [hO]
      have : 0 ≤ ∑ r ∈ F.J \ {j}, 3 * H ^ 2 * (9 * q ^ 2 * ‖F.X s (F.δ j r t)‖ ^ 2
            + ‖F.X s (F.δ j r t)‖ ^ 4 + 4 * q ^ 6) := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    obtain ⟨Dj, hDj⟩ : ∃ Dj : ℝ, Dj = 3 * (H ^ 2 * ‖F.X j (∑ r ∈ F.J, c r • F.ξ ∅ r t)‖ ^ 2
        + H ^ 2 * m ^ 2 * c j ^ 2 + S * (h ^ 2 * (H * q ^ 2) ^ 2)) := ⟨_, rfl⟩
    have h1 : ∀ s ∈ F.J, ‖∑ r ∈ F.J \ {j}, c r • F.res2 j r t s‖ ^ 2 ≤ (if s = j then Dj else 0) + O s := by
      intro s hs
      by_cases hsj : s = j
      · rw [ite_eq_left hsj, hsj]
        have := C.pair_src_diag c hj ht hq
        rw [← hm, ← hS, ← hDj] at this
        linarith [hO0 j]
      · rw [ite_eq_right hsj, zero_add]
        have := C.pair_src_off c hj hs hsj ht hq hq1
        rw [← hm, ← hS] at this
        rw [hO]; exact this
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F.J j, ite_eq_left hj, ← hDj]
    refine add_le_add le_rfl ?_
    rw [hO, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [← Finset.mul_sum, ← hS]
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← hS]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
      exact mul_le_mul_of_nonneg_left ((C.sum_sq_le F.J _).trans (hZ j hj)) (by norm_num)
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hS0
      rw [Finset.sum_comm]
      have h2 : ∀ r ∈ F.J \ {j}, ∑ s ∈ F.J, 3 * H ^ 2 * (9 * q ^ 2 * ‖F.X s (F.δ j r t)‖ ^ 2
          + ‖F.X s (F.δ j r t)‖ ^ 4 + 4 * q ^ 6)
          ≤ 3 * H ^ 2 * (9 * q ^ 2 * g ^ 2 + g ^ 4 + 4 * (h ^ 2 * q ^ 6)) := by
        intro r hr
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 := hδ j hj r hr
        have h4 : 0 ≤ H * h * ‖F.δ j r t‖ := by positivity
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left ((C.sum_sq_le F.J _).trans (pow_le_pow_left₀ h4 h3 2))
            (by positivity)
        · exact (C.sum_four_le F.J _).trans (pow_le_pow_left₀ h4 h3 4)
        · calc (F.J.card : ℝ) * (4 * q ^ 6) ≤ h ^ 2 * (4 * q ^ 6) :=
                mul_le_mul_of_nonneg_right C.card (by positivity)
            _ = 4 * (h ^ 2 * q ^ 6) := by ring
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (C.card_le _ Finset.sdiff_subset) (by positivity)
  -- sum over the deleted point
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hS, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  have k1 : ∑ j ∈ F.J, ‖F.X j (∑ r ∈ F.J, c r • F.ξ ∅ r t)‖ ^ 2 ≤ H ^ 2 * z ^ 2 * S :=
    (C.sum_sq_le F.J _).trans hZ0
  have k2 : (F.J.card : ℝ) * (S * (h ^ 2 * (H * q ^ 2) ^ 2)) ≤ h ^ 2 * (S * (h ^ 2 * (H * q ^ 2) ^ 2)) :=
    mul_le_mul_of_nonneg_right C.card (by positivity)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 3 * ((49 * H ^ 7 * Λ ^ 2 * q) ^ 2 * S
          + H ^ 2 * q ^ 2 * (2 * (H ^ 2 * z ^ 2 * S) + 2 * (m ^ 2 * S))
          + S * (h ^ 2 * (3 * H ^ 2 * (9 * q ^ 2 * g ^ 2 + g ^ 4 + 4 * (h ^ 2 * q ^ 6))))) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  rw [← hP]
  have k3 : (F.J.card : ℝ) * P ≤ h ^ 2 * P := mul_le_mul_of_nonneg_right C.card hP0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = h * q := ⟨_, rfl⟩
  have hQ' : Q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 := by rw [hQ, hq]; field_simp
  have k4 := pair_src_numeric hH hΛ hτ hm hz hQ'
  have k5 := mul_le_mul_of_nonneg_right k4 hS0
  refine le_trans ?_ k5
  have k6 : H ^ 2 * ∑ j ∈ F.J, ‖F.X j (∑ r ∈ F.J, c r • F.ξ ∅ r t)‖ ^ 2 ≤ H ^ 2 * (H ^ 2 * z ^ 2 * S) :=
    mul_le_mul_of_nonneg_left k1 (sq_nonneg _)
  calc _ ≤ 3 * (H ^ 2 * (H ^ 2 * z ^ 2 * S) + H ^ 2 * m ^ 2 * S + h ^ 2 * (S * (h ^ 2 * (H * q ^ 2) ^ 2)))
        + h ^ 2 * P := by linarith
    _ = _ := by rw [hP, hg, hQ]; ring

/-- Squares of the weighted sums of second-order effects, summed over the first deleted point: at
most `O(Λ²² τ¹² |c|₂² / n)` at every time. -/
theorem grouped_pairs (c : ι → ℝ) {t : ℕ} (ht : t ≤ T) :
    ∑ j ∈ F.J, ‖∑ r ∈ F.J \ {j}, c r • F.δ j r t‖ ^ 2
      ≤ (16200000 * H ^ 28 * Λ ^ 11 * τ ^ 6 / h) ^ 2 * ∑ r ∈ F.J, c r ^ 2 := by
  have hh := C.h0
  have hS0 : 0 ≤ ∑ r ∈ F.J, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨f, hf⟩ : ∃ f : ι → ℕ → Θ, f = fun j e => -(F.a • ∑ s ∈ F.J, (adjoint (F.X s))
    (∑ r ∈ F.J \ {j}, c r • F.res2 j r e s)) := ⟨_, rfl⟩
  have hstep : ∀ j t, (∑ r ∈ F.J \ {j}, c r • F.δ j r (t + 1))
      = F.M {j} t (∑ r ∈ F.J \ {j}, c r • F.δ j r t) + F.η t • f j t := by
    intro j t
    have h1 : ∑ s ∈ F.J, (adjoint (F.X s)) (∑ r ∈ F.J \ {j}, c r • F.res2 j r t s)
        = ∑ r ∈ F.J \ {j}, c r • ∑ s ∈ F.J, (adjoint (F.X s)) (F.res2 j r t s) := by
      simp only [map_sum, map_smul, Finset.smul_sum]
      exact Finset.sum_comm
    rw [hf]
    show _ = _ + F.η t • -(F.a • ∑ s ∈ F.J, (adjoint (F.X s)) (∑ r ∈ F.J \ {j}, c r • F.res2 j r t s))
    rw [h1, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [F.δ_succ {j} j r t, map_smul]
    unfold res2
    module
  have hduh := fun j => F.duhamel {j} (fun t => ∑ r ∈ F.J \ {j}, c r • F.δ j r t) (f j)
    (by simp [F.δ_zero]) (hstep j) t
  simp only [hduh]
  refine (C.sum_sq_family_le F.J (fun j => {j}) (fun j => by simp) ht f
    (G := (2 * H / h) ^ 2 * ((8100000 * H ^ 27 * Λ ^ 10 * τ ^ 6) ^ 2 * ∑ r ∈ F.J, c r ^ 2))
    (by positivity) (fun e he => ?_)).trans (le_of_eq (by ring))
  rw [hf]
  refine (Finset.sum_le_sum fun j _ => C.src_sq_le F.J _).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (C.pair_src_total c (by omega)) (sq_nonneg _)

end Ctl
end RunFam
end CVNet.StableTraining
