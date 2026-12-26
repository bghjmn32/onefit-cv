import CVNet.StableTraining.GroupedDeletion
/-! # First-order deletion differences of the held-out losses

`HeldOut` says that a held-out point reads the effect of one deletion at the level of an
independent sample. Then every deletion moves every held-out loss by `O(Λ τ / √n)`, and the table
of these differences has bounded operator norm. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RunFam
variable (F : RunFam ι Θ E)

/-- held-out points `I` with evaluation losses `ψ`, after `T` steps -/
structure HeldOut (T : ℕ) (H h τ : ℝ) (I : Finset ι) (ψ : ι → E → ℝ) : Prop where
  card : (I.card : ℝ) ≤ h ^ 2
  smooth : ∀ i, ContDiff ℝ 3 (ψ i)
  der : ∀ i e, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (ψ i) e‖ ≤ H
  read : ∀ i ∈ I, ∀ D : Finset ι, D.card ≤ 1 → ∀ j ∈ F.J \ D,
    ‖F.X i (F.ξ D j T)‖ ≤ τ * ‖F.ξ D j T‖

/-- evaluation loss at the point `i` of the run without `D` -/
def eval (T : ℕ) (ψ : ι → E → ℝ) (D : Finset ι) (i : ι) : ℝ := ψ i (F.X i (F.θ D T))

variable {F} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ} {I : Finset ι} {ψ : ι → E → ℝ}

namespace Ctl
variable (C : F.Ctl T H h Λ τ w) (Q : F.HeldOut T H h τ I ψ)
include C Q

/-- a held-out point reads the effect of one deletion on the final parameters at size
`O(Λ τ / √n)` -/
theorem heldOut_read_le {D : Finset ι} (hD : D.card ≤ 1) {i j : ι} (hi : i ∈ I) (hj : j ∈ F.J \ D) :
    ‖F.X i (F.ξ D j T)‖ ≤ 3 * H ^ 2 * Λ * τ / h := by
  have := C.τ0
  refine (Q.read i hi D hD j hj).trans ((mul_le_mul_of_nonneg_left
    (C.one_deletion hD hj T le_rfl).1 this.le).trans (le_of_eq ?_))
  ring

/-- each deletion moves each held-out loss by `O(Λ τ / √n)` -/
theorem eval_entry {D : Finset ι} (hD : D.card ≤ 1) {i j : ι} (hi : i ∈ I) (hj : j ∈ F.J \ D) :
    |F.eval T ψ D i - F.eval T ψ (insert j D) i| ≤ 3 * H ^ 3 * Λ * τ / h := by
  have hH0 := C.H0
  have h1 := (taylor_first (ψ i) (Q.smooth i) (Q.der i) (F.X i (F.θ D T))
    (F.X i (F.θ (insert j D) T))).1
  have e1 : F.X i (F.θ D T) - F.X i (F.θ (insert j D) T) = F.X i (F.ξ D j T) := by
    unfold ξ; rw [map_sub]
  rw [e1, Real.norm_eq_abs] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (C.heldOut_read_le Q hD hi hj) hH0.le).trans
    (le_of_eq ?_))
  ring

/-- the table of first-order deletion differences has bounded operator norm -/
theorem eval_first (c : ι → ℝ) :
    ∑ i ∈ I, (∑ j ∈ F.J, c j * (F.eval T ψ ∅ i - F.eval T ψ {j} i)) ^ 2
      ≤ (5000 * H ^ 18 * Λ ^ 7 * τ ^ 4) ^ 2 * ∑ j ∈ F.J, c j ^ 2 := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j ∈ F.J, c j ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 3 * H ^ 2 * Λ * τ / h := ⟨_, rfl⟩
  have hph : h * p = 3 * H ^ 2 * Λ * τ := by rw [hp]; field_simp
  obtain ⟨Zt, hZ⟩ : ∃ Zt : Θ, Zt = ∑ j ∈ F.J, c j • F.ξ ∅ j T := ⟨_, rfl⟩
  have hZle : ‖Zt‖ ^ 2 ≤ (3400 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h) ^ 2 * S := by
    have := C.grouped_deletion (D := ∅) (by simp) c (le_refl T)
    rw [Finset.sdiff_empty] at this
    rw [hZ, hS]; exact this
  have h1 : ∀ i ∈ I, (∑ j ∈ F.J, c j * (F.eval T ψ ∅ i - F.eval T ψ {j} i)) ^ 2
      ≤ 2 * H ^ 2 * ‖F.X i Zt‖ ^ 2 + 2 * (S * (h ^ 2 * (H * p ^ 2) ^ 2)) := by
    intro i hi
    obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, L = fderiv ℝ (ψ i) (F.X i (F.θ ∅ T)) := ⟨_, rfl⟩
    have hLle : ‖L‖ ≤ H := hL ▸ (taylor_norms' (ψ i) (Q.der i) _).2.1
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ι → ℝ, ρ = fun j =>
      F.eval T ψ ∅ i - F.eval T ψ {j} i - L (F.X i (F.ξ ∅ j T)) := ⟨_, rfl⟩
    have hρle : ∀ j ∈ F.J, ‖ρ j‖ ≤ H * p ^ 2 := by
      intro j hj
      have hj' : j ∈ F.J \ ∅ := by simpa using hj
      have h2 := (taylor_first (ψ i) (Q.smooth i) (Q.der i) (F.X i (F.θ ∅ T))
        (F.X i (F.θ {j} T))).2
      have e1 : F.X i (F.θ ∅ T) - F.X i (F.θ {j} T) = F.X i (F.ξ ∅ j T) := by
        unfold ξ; rw [map_sub, insert_empty_eq]
      rw [e1, ← hL] at h2
      rw [hρ]
      refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hH0.le)
      rw [hp]; exact C.heldOut_read_le Q (D := ∅) (by simp) hi hj'
    have h3 : ∑ j ∈ F.J, c j * (F.eval T ψ ∅ i - F.eval T ψ {j} i)
        = L (F.X i Zt) + ∑ j ∈ F.J, c j • ρ j := by
      rw [hZ, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hρ, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    rw [h3, ← sq_abs, ← Real.norm_eq_abs]
    refine (norm_add_sq_le_two _ _).trans (add_le_add ?_ ?_)
    · have h4 := pow_le_pow_left₀ (norm_nonneg _)
        ((le_opNorm L (F.X i Zt)).trans (mul_le_mul_of_nonneg_right hLle (norm_nonneg _))) 2
      nlinarith [h4]
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [hS]
      exact norm_sum_smul_sq_le_card F.J c ρ C.card hρle
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hS]
  have h5 : (I.card : ℝ) * (2 * (S * (h ^ 2 * (H * p ^ 2) ^ 2)))
      ≤ h ^ 2 * (2 * (S * (h ^ 2 * (H * p ^ 2) ^ 2))) :=
    mul_le_mul_of_nonneg_right Q.card (by positivity)
  have h6 : h ^ 2 * (2 * (S * (h ^ 2 * (H * p ^ 2) ^ 2))) ≤ S * (162 * H ^ 36 * Λ ^ 14 * τ ^ 8) := by
    calc _ = S * (2 * H ^ 2 * (h * p) ^ 4) := by ring
      _ = S * (162 * H ^ 10 * Λ ^ 4 * τ ^ 4) := by rw [hph]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono_le hH hΛ hτ le_rfl (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)) hS0
  have h7 : 2 * H ^ 2 * ∑ i ∈ I, ‖F.X i Zt‖ ^ 2 ≤ S * (23120000 * H ^ 36 * Λ ^ 14 * τ ^ 8) := by
    calc 2 * H ^ 2 * ∑ i ∈ I, ‖F.X i Zt‖ ^ 2 ≤ 2 * H ^ 2 * (H * h * ‖Zt‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (C.sum_sq_le I Zt) (by positivity)
      _ = 2 * H ^ 2 * (H * h) ^ 2 * ‖Zt‖ ^ 2 := by ring
      _ ≤ 2 * H ^ 2 * (H * h) ^ 2 * ((3400 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h) ^ 2 * S) :=
          mul_le_mul_of_nonneg_left hZle (by positivity)
      _ = _ := by field_simp; ring
  have h8 : 0 ≤ S * (H ^ 36 * Λ ^ 14 * τ ^ 8) := by positivity
  nlinarith [h5, h6, h7, h8]

end Ctl
end RunFam
end CVNet.StableTraining
