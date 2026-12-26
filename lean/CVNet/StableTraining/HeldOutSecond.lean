import CVNet.StableTraining.HeldOutFirst
import CVNet.StableTraining.PairSources
/-! # Second-order deletion differences of the held-out losses

The table with rows `(i, j)` (held-out point, first deleted point) and columns `r` (second deleted
point) has bounded operator norm. The bound for the parameters, summed over `j`, is a hypothesis
here (`hW`); it is proved in `GroupedPairs`. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the numerical comparison for the second-order table -/
theorem second_numeric {H Λ τ : ℝ} (hH : 1 ≤ H) (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) {W z P g : ℝ}
    (hW : W = 16200000 * H ^ 28 * Λ ^ 11 * τ ^ 6) (hz : z = 3400 * H ^ 16 * Λ ^ 7 * τ ^ 4)
    (hP : P = 3 * H ^ 2 * Λ * τ) (hg : g = 1632 * H ^ 13 * Λ ^ 5 * τ ^ 2) :
    3 * (H ^ 4 * W ^ 2 + H ^ 4 * P ^ 2 * z ^ 2
        + 3 * H ^ 2 * (9 * P ^ 2 * g ^ 2 + g ^ 4 + 4 * P ^ 6))
      ≤ (30000000 * H ^ 30 * Λ ^ 11 * τ ^ 6) ^ 2 := by
  have mm : ∀ (c : ℝ) (a b d : ℕ), 0 ≤ c → a ≤ 60 → b ≤ 22 → d ≤ 12 →
      c * H ^ a * Λ ^ b * τ ^ d ≤ c * H ^ 60 * Λ ^ 22 * τ ^ 12 :=
    fun c a b d hc ha hb hd => mono_le hH hΛ hτ le_rfl hc ha hb hd
  have h2 := mm 312120000 40 16 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := mm 1941636096 32 12 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := mm 63844446633984 54 20 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := mm 26244 14 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : 3 * (H ^ 4 * W ^ 2 + H ^ 4 * P ^ 2 * z ^ 2
        + 3 * H ^ 2 * (9 * P ^ 2 * g ^ 2 + g ^ 4 + 4 * P ^ 6))
      = 787320000000000 * H ^ 60 * Λ ^ 22 * τ ^ 12 + 312120000 * H ^ 40 * Λ ^ 16 * τ ^ 10
        + 1941636096 * H ^ 32 * Λ ^ 12 * τ ^ 6 + 63844446633984 * H ^ 54 * Λ ^ 20 * τ ^ 8
        + 26244 * H ^ 14 * Λ ^ 6 * τ ^ 6 := by
    rw [hW, hz, hP, hg]; ring
  have e2 : (30000000 * H ^ 30 * Λ ^ 11 * τ ^ 6) ^ 2 = 900000000000000 * H ^ 60 * Λ ^ 22 * τ ^ 12 := by
    ring
  have h0 : 0 ≤ H ^ 60 * Λ ^ 22 * τ ^ 12 := by
    have : 0 ≤ H := by linarith
    have : 0 ≤ Λ := by linarith
    have : 0 ≤ τ := by linarith
    positivity
  rw [e1, e2]
  linarith

namespace RunFam
variable {F : RunFam ι Θ E} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ} {I : Finset ι} {ψ : ι → E → ℝ}

/-- second-order deletion difference of the evaluation loss at `i` -/
def eval2 (F : RunFam ι Θ E) (T : ℕ) (ψ : ι → E → ℝ) (i j r : ι) : ℝ :=
  F.eval T ψ ∅ i - F.eval T ψ {j} i - F.eval T ψ {r} i + F.eval T ψ {r, j} i

namespace Ctl
variable (C : F.Ctl T H h Λ τ w) (Q : F.HeldOut T H h τ I ψ)
include C Q

/-- expansion of the second-order difference at one held-out point and one pair -/
theorem eval2_expand {i j r : ι} (hi : i ∈ I) (hj : j ∈ F.J) (hr : r ∈ F.J) (hrj : r ≠ j) {p : ℝ}
    (hp : p = 3 * H ^ 2 * Λ * τ / h) (hp1 : p ≤ 1) :
    ‖F.eval2 T ψ i j r - fderiv ℝ (ψ i) (F.X i (F.θ {j} T)) (F.X i (F.δ j r T))
        - fderiv ℝ (fderiv ℝ (ψ i)) (F.X i (F.θ {j} T)) (F.X i (F.ξ ∅ j T)) (F.X i (F.ξ {j} r T))‖
      ≤ H * (3 * p * ‖F.X i (F.δ j r T)‖ + ‖F.X i (F.δ j r T)‖ ^ 2 + 2 * p ^ 3) := by
  have h1 := taylor_second (ψ i) (Q.smooth i) (Q.der i) (F.X i (F.θ {j} T))
    (F.X i (F.θ ∅ T)) (F.X i (F.θ {r, j} T)) (F.X i (F.θ {r} T))
  have e1 : F.X i (F.θ {j} T) - F.X i (F.θ ∅ T) = -F.X i (F.ξ ∅ j T) := by
    unfold ξ; rw [map_sub, insert_empty_eq]; abel
  have e2 : F.X i (F.θ {j} T) - F.X i (F.θ {r, j} T) = F.X i (F.ξ {j} r T) := by
    unfold ξ; rw [map_sub]
  have e3 : F.X i (F.θ {j} T) - F.X i (F.θ ∅ T) - F.X i (F.θ {r, j} T) + F.X i (F.θ {r} T)
      = -F.X i (F.δ j r T) := by rw [read_δ]; abel
  rw [e3, e1, e2] at h1
  have e4 : F.eval2 T ψ i j r - fderiv ℝ (ψ i) (F.X i (F.θ {j} T)) (F.X i (F.δ j r T))
        - fderiv ℝ (fderiv ℝ (ψ i)) (F.X i (F.θ {j} T)) (F.X i (F.ξ ∅ j T)) (F.X i (F.ξ {j} r T))
      = -(ψ i (F.X i (F.θ {j} T)) - ψ i (F.X i (F.θ ∅ T)) - ψ i (F.X i (F.θ {r, j} T))
          + ψ i (F.X i (F.θ {r} T))
          - fderiv ℝ (ψ i) (F.X i (F.θ {j} T)) (-F.X i (F.δ j r T))
          - fderiv ℝ (fderiv ℝ (ψ i)) (F.X i (F.θ {j} T)) (-F.X i (F.ξ ∅ j T))
              (F.X i (F.ξ {j} r T))) := by
    unfold eval2 eval
    simp only [map_neg, _root_.neg_apply]
    ring
  rw [e4, norm_neg]
  refine h1.trans ?_
  have ha : ‖F.X i (F.ξ ∅ j T)‖ ≤ p := by
    rw [hp]; exact C.heldOut_read_le Q (D := ∅) (by simp) hi (by simpa using hj)
  have hc : ‖F.X i (F.ξ {j} r T)‖ ≤ p := by
    rw [hp]; exact C.heldOut_read_le Q (D := {j}) (by simp) hi (by simp [hr, hrj])
  have h2 := quad_err (norm_nonneg _) (norm_nonneg (F.X i (F.ξ {j} r T)))
    (norm_nonneg (F.X i (F.δ j r T))) ha hc hp1
  rw [norm_neg, norm_neg, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) C.H0.le
  have h3 : 2 * p ^ 2 * ‖F.X i (F.ξ ∅ j T)‖ ≤ 2 * p ^ 2 * p := mul_le_mul_of_nonneg_left ha (by positivity)
  nlinarith [h3]

/-- one row of the second-order table -/
theorem eval2_row (c : ι → ℝ) {i j : ι} (hi : i ∈ I) (hj : j ∈ F.J) {p : ℝ}
    (hp : p = 3 * H ^ 2 * Λ * τ / h) (hp1 : p ≤ 1) :
    (∑ r ∈ F.J \ {j}, c r * F.eval2 T ψ i j r) ^ 2
      ≤ 3 * (H ^ 2 * ‖F.X i (∑ r ∈ F.J \ {j}, c r • F.δ j r T)‖ ^ 2
        + H ^ 2 * p ^ 2 * ‖F.X i (∑ r ∈ F.J \ {j}, c r • F.ξ {j} r T)‖ ^ 2
        + (∑ r ∈ F.J, c r ^ 2) * ∑ r ∈ F.J \ {j}, 3 * H ^ 2 * (9 * p ^ 2 * ‖F.X i (F.δ j r T)‖ ^ 2
            + ‖F.X i (F.δ j r T)‖ ^ 4 + 4 * p ^ 6)) := by
  have hH0 := C.H0; have hh := C.h0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, L = fderiv ℝ (ψ i) (F.X i (F.θ {j} T)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ (ψ i)) (F.X i (F.θ {j} T))
    (F.X i (F.ξ ∅ j T)) := ⟨_, rfl⟩
  have hn := taylor_norms' (ψ i) (Q.der i) (F.X i (F.θ {j} T))
  have hLle : ∀ v, ‖L v‖ ≤ H * ‖v‖ := fun v => by
    rw [hL]; exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn.2.1 (norm_nonneg _))
  have hBle : ∀ v, ‖B v‖ ≤ H * p * ‖v‖ := fun v => by
    rw [hB]
    refine (le_opNorm₂ _ _ _).trans ?_
    have h1 : ‖F.X i (F.ξ ∅ j T)‖ ≤ p := by
      rw [hp]; exact C.heldOut_read_le Q (D := ∅) (by simp) hi (by simpa using hj)
    have h2 := hn.2.2
    gcongr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ι → ℝ, ρ = fun r => F.eval2 T ψ i j r - L (F.X i (F.δ j r T))
    - B (F.X i (F.ξ {j} r T)) := ⟨_, rfl⟩
  have hsum : ∑ r ∈ F.J \ {j}, c r * F.eval2 T ψ i j r
      = L (F.X i (∑ r ∈ F.J \ {j}, c r • F.δ j r T)) + B (F.X i (∑ r ∈ F.J \ {j}, c r • F.ξ {j} r T))
        + ∑ r ∈ F.J \ {j}, c r • ρ r := by
    rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hρ]
    simp only [map_smul, smul_eq_mul]
    ring
  rw [hsum, ← sq_abs, ← Real.norm_eq_abs]
  refine (norm_three_sq_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLle _) 2
  · rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hBle _) 2
  · refine (norm_sum_smul_sq_le _ c ρ).trans ?_
    refine mul_le_mul (sum_sq_mono Finset.sdiff_subset c) (Finset.sum_le_sum fun r hr => ?_)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hrJ := (Finset.mem_sdiff.1 hr).1
    have hrj : r ≠ j := by simpa using (Finset.mem_sdiff.1 hr).2
    have h1 := C.eval2_expand Q hi hj hrJ hrj hp hp1
    rw [← hB, ← hL] at h1
    rw [hρ]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    have h2 := three_sq_le (3 * p * ‖F.X i (F.δ j r T)‖) (‖F.X i (F.δ j r T)‖ ^ 2) (2 * p ^ 3)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg H)
    nlinarith [h3]

/-- the table of second-order deletion differences has bounded operator norm -/
theorem eval_second (c : ι → ℝ)
    (hW : ∑ j ∈ F.J, ‖∑ r ∈ F.J \ {j}, c r • F.δ j r T‖ ^ 2
      ≤ (16200000 * H ^ 28 * Λ ^ 11 * τ ^ 6 / h) ^ 2 * ∑ r ∈ F.J, c r ^ 2) :
    ∑ i ∈ I, ∑ j ∈ F.J, (∑ r ∈ F.J \ {j}, c r * F.eval2 T ψ i j r) ^ 2
      ≤ (30000000 * H ^ 30 * Λ ^ 11 * τ ^ 6) ^ 2 * ∑ r ∈ F.J, c r ^ 2 := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ r ∈ F.J, c r ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 3 * H ^ 2 * Λ * τ / h := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hh]
    have := mono_le hH hΛ hτ (c := 3) (c' := 40800) (by norm_num) (by norm_num)
      (show 2 ≤ 16 by norm_num) (show 1 ≤ 6 by norm_num) (show 1 ≤ 2 by norm_num)
    rw [pow_one, pow_one] at this
    exact this.trans C.small
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = 16200000 * H ^ 28 * Λ ^ 11 * τ ^ 6 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 3400 * H ^ 16 * Λ ^ 7 * τ ^ 4 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1632 * H ^ 13 * Λ ^ 5 * τ ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  rw [← hom, ← hS] at hW
  have hδ : ∀ j ∈ F.J, ∀ r ∈ F.J \ {j}, H * h * ‖F.δ j r T‖ ≤ G / h := by
    intro j hj r hr
    have hrJ := (Finset.mem_sdiff.1 hr).1
    have hrj : r ≠ j := by simpa using (Finset.mem_sdiff.1 hr).2
    refine (mul_le_mul_of_nonneg_left (C.pair_deletion hj hrJ hrj.symm T le_rfl) (by positivity)).trans
      (le_of_eq ?_)
    rw [hG]; field_simp
  have hZ : ∀ j ∈ F.J, (H * h * ‖∑ r ∈ F.J \ {j}, c r • F.ξ {j} r T‖) ^ 2 ≤ H ^ 2 * z ^ 2 * S := by
    intro j _
    have h1 := C.grouped_deletion (D := {j}) (by simp) c (le_refl T)
    rw [← hz] at h1
    have h2 : ∑ r ∈ F.J \ {j}, c r ^ 2 ≤ S := hS ▸ sum_sq_mono Finset.sdiff_subset c
    calc (H * h * ‖∑ r ∈ F.J \ {j}, c r • F.ξ {j} r T‖) ^ 2
        = (H * h) ^ 2 * ‖∑ r ∈ F.J \ {j}, c r • F.ξ {j} r T‖ ^ 2 := by ring
      _ ≤ (H * h) ^ 2 * ((z / h) ^ 2 * S) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = H ^ 2 * z ^ 2 * S := by field_simp
  -- one deleted point, all held-out points
  have hone : ∀ j ∈ F.J, ∑ i ∈ I, (∑ r ∈ F.J \ {j}, c r * F.eval2 T ψ i j r) ^ 2
      ≤ 3 * (H ^ 2 * (H * h * ‖∑ r ∈ F.J \ {j}, c r • F.δ j r T‖) ^ 2
        + H ^ 2 * p ^ 2 * (H ^ 2 * z ^ 2 * S)
        + S * (h ^ 2 * (3 * H ^ 2 * (9 * p ^ 2 * (G / h) ^ 2 + (G / h) ^ 4 + 4 * (h ^ 2 * p ^ 6))))) := by
    intro j hj
    refine (Finset.sum_le_sum fun i hi => C.eval2_row Q c hi hj hp hp1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hS]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul_of_nonneg_left (C.sum_sq_le I _) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left ((C.sum_sq_le I _).trans (hZ j hj)) (by positivity)
    · refine mul_le_mul_of_nonneg_left ?_ hS0
      rw [Finset.sum_comm]
      have h2 : ∀ r ∈ F.J \ {j}, ∑ i ∈ I, 3 * H ^ 2 * (9 * p ^ 2 * ‖F.X i (F.δ j r T)‖ ^ 2
          + ‖F.X i (F.δ j r T)‖ ^ 4 + 4 * p ^ 6)
          ≤ 3 * H ^ 2 * (9 * p ^ 2 * (G / h) ^ 2 + (G / h) ^ 4 + 4 * (h ^ 2 * p ^ 6)) := by
        intro r hr
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 := hδ j hj r hr
        have h4 : 0 ≤ H * h * ‖F.δ j r T‖ := by positivity
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left ((C.sum_sq_le I _).trans (pow_le_pow_left₀ h4 h3 2))
            (by positivity)
        · exact (C.sum_four_le I _).trans (pow_le_pow_left₀ h4 h3 4)
        · calc (I.card : ℝ) * (4 * p ^ 6) ≤ h ^ 2 * (4 * p ^ 6) :=
                mul_le_mul_of_nonneg_right Q.card (by positivity)
            _ = 4 * (h ^ 2 * p ^ 6) := by ring
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (C.card_le _ Finset.sdiff_subset) (by positivity)
  rw [Finset.sum_comm, ← hS]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
  have k1 : ∑ j ∈ F.J, (H * h * ‖∑ r ∈ F.J \ {j}, c r • F.δ j r T‖) ^ 2 ≤ H ^ 2 * om ^ 2 * S := by
    have e1 : ∑ j ∈ F.J, (H * h * ‖∑ r ∈ F.J \ {j}, c r • F.δ j r T‖) ^ 2
        = (H * h) ^ 2 * ∑ j ∈ F.J, ‖∑ r ∈ F.J \ {j}, c r • F.δ j r T‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left hW (sq_nonneg _)).trans (le_of_eq ?_)
    field_simp
  have k2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg H)
  have k3 : (F.J.card : ℝ) * (H ^ 2 * p ^ 2 * (H ^ 2 * z ^ 2 * S)) ≤ h ^ 2 * (H ^ 2 * p ^ 2 * (H ^ 2 * z ^ 2 * S)) :=
    mul_le_mul_of_nonneg_right C.card (by positivity)
  have k4 : (F.J.card : ℝ) * (S * (h ^ 2 * (3 * H ^ 2 * (9 * p ^ 2 * (G / h) ^ 2 + (G / h) ^ 4
      + 4 * (h ^ 2 * p ^ 6)))))
      ≤ h ^ 2 * (S * (h ^ 2 * (3 * H ^ 2 * (9 * p ^ 2 * (G / h) ^ 2 + (G / h) ^ 4
      + 4 * (h ^ 2 * p ^ 6))))) := mul_le_mul_of_nonneg_right C.card (by positivity)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = h * p := ⟨_, rfl⟩
  have hP' : P = 3 * H ^ 2 * Λ * τ := by rw [hP, hp]; field_simp
  have k5 := mul_le_mul_of_nonneg_right (second_numeric hH hΛ hτ hom hz hP' hG) hS0
  refine le_trans ?_ k5
  calc _ ≤ 3 * (H ^ 2 * (H ^ 2 * om ^ 2 * S) + h ^ 2 * (H ^ 2 * p ^ 2 * (H ^ 2 * z ^ 2 * S))
        + h ^ 2 * (S * (h ^ 2 * (3 * H ^ 2 * (9 * p ^ 2 * (G / h) ^ 2 + (G / h) ^ 4
          + 4 * (h ^ 2 * p ^ 6)))))) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ = _ := by rw [hP]; field_simp

end Ctl
end RunFam
end CVNet.StableTraining
