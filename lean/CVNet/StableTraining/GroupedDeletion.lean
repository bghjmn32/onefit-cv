import CVNet.StableTraining.OneDeletion
/-! # Weighted sums of deletion effects

For arbitrary coefficients `c`, the combination `∑_j c_j (θ - θ^{(j)})` of the effects of all
single deletions has size `O(|c|₂ / √n)`: the effects of different points add up like orthogonal
vectors. This gives the operator norm of the table of first-order deletion differences of the
held-out losses. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

section Sums
variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cauchy–Schwarz for weighted sums of vectors -/
theorem norm_sum_smul_sq_le (A : Finset ι) (c : ι → ℝ) (v : ι → V) :
    ‖∑ j ∈ A, c j • v j‖ ^ 2 ≤ (∑ j ∈ A, c j ^ 2) * ∑ j ∈ A, ‖v j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ A, c j • v j‖ ≤ ∑ j ∈ A, |c j| * ‖v j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]))
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq A (fun j => |c j|) (fun j => ‖v j‖)
  simpa only [sq_abs] using h2

theorem norm_sum_smul_sq_le_card (A : Finset ι) (c : ι → ℝ) (v : ι → V) {B N : ℝ}
    (hN : (A.card : ℝ) ≤ N) (hv : ∀ j ∈ A, ‖v j‖ ≤ B) :
    ‖∑ j ∈ A, c j • v j‖ ^ 2 ≤ (∑ j ∈ A, c j ^ 2) * (N * B ^ 2) := by
  refine (norm_sum_smul_sq_le A c v).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ j ∈ A, ‖v j‖ ^ 2 ≤ ∑ _j ∈ A, B ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hv j hj) 2
    _ = A.card * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * B ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)

omit [NormedSpace ℝ V] in
theorem norm_add_sq_le_two (a b : V) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem sum_sq_mono {A B : Finset ι} (h : A ⊆ B) (c : ι → ℝ) : ∑ j ∈ A, c j ^ 2 ≤ ∑ j ∈ B, c j ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

end Sums

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RunFam
variable {F : RunFam ι Θ E} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ}

namespace Ctl
variable (C : F.Ctl T H h Λ τ w)
include C

theorem card_le (A : Finset ι) (hA : A ⊆ F.J) : (A.card : ℝ) ≤ h ^ 2 :=
  (Nat.cast_le.2 (Finset.card_le_card hA)).trans C.card

theorem fderiv_le (t : ℕ) (s : ι) (e v : E) : ‖fderiv ℝ (F.g t s) e v‖ ≤ H * ‖v‖ :=
  (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (taylor_norms' (F.g t s) (C.der t s) e).2.1 (norm_nonneg _))

/-- the deleted point itself reads the move of the parameters at size `O(Λ)` only -/
theorem read_self_le {D : Finset ι} (hD : D.card ≤ 1) {j : ι} (hj : j ∈ F.J \ D) {t : ℕ} (ht : t ≤ T)
    (s : ι) : ‖F.X s (F.ξ D j t)‖ ≤ 3 * H ^ 3 * Λ := by
  have := C.H0; have hh := C.h0; have := C.Λ0
  refine (C.read_le s _).trans ((mul_le_mul_of_nonneg_left (C.one_deletion hD hj t ht).1
    (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- residual of the linearisation along the run `θ D`, for a training point present in both -/
theorem resid_base_le {D : Finset ι} {j s : ι} (hs : s ∉ insert j D) (t : ℕ) :
    ‖F.gv D t s - F.gv (insert j D) t s - F.mv D t s (F.ξ D j t)‖ ≤ H * ‖F.X s (F.ξ D j t)‖ ^ 2 := by
  have hsD : s ∉ D := fun h => hs (Finset.mem_insert_of_mem h)
  unfold gv mv
  rw [ite_eq_right hsD, ite_eq_right hs, ite_eq_right hsD]
  have h1 := (taylor_first (F.g t s) (C.smooth t s) (C.der t s) (F.X s (F.θ D t))
    (F.X s (F.θ (insert j D) t))).2
  have e1 : F.X s (F.θ D t) - F.X s (F.θ (insert j D) t) = F.X s (F.ξ D j t) := by
    unfold ξ; rw [map_sub]
  rwa [e1] at h1

/-- the same for the deleted point -/
theorem resid_base_self_le {D : Finset ι} (hD : D.card ≤ 1) {j : ι} (hj : j ∈ F.J \ D) {t : ℕ}
    (ht : t ≤ T) :
    ‖F.gv D t j - F.gv (insert j D) t j - F.mv D t j (F.ξ D j t)‖ ≤ 4 * H ^ 4 * Λ := by
  have hH := C.H1; have hΛ := C.Λ1; have hH0 := C.H0; have hΛ0 := C.Λ0
  have hjD := (Finset.mem_sdiff.1 hj).2
  unfold gv mv
  rw [ite_eq_right hjD, ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right hjD, sub_zero]
  have h1 := C.grad_le t j (F.X j (F.θ D t))
  have h2 := (C.fderiv_le t j (F.X j (F.θ D t)) (F.X j (F.ξ D j t))).trans
    (mul_le_mul_of_nonneg_left (C.read_self_le hD hj ht j) hH0.le)
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 := mono_le hH hΛ le_rfl (c := 1) (c' := 1) le_rfl (by norm_num) (show 1 ≤ 4 by norm_num)
    (show 0 ≤ 1 by norm_num) (le_refl 0)
  norm_num at h3
  nlinarith [h3]

/-- Weighted sums of the effects of single deletions, with arbitrary coefficients: the norm is
`O(Λ⁷ τ⁴ |c|₂ / √n)` at every time. -/
theorem grouped_deletion {D : Finset ι} (hD : D.card ≤ 1) (c : ι → ℝ) {t : ℕ} (ht : t ≤ T) :
    ‖∑ j ∈ F.J \ D, c j • F.ξ D j t‖ ^ 2
      ≤ (3400 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h) ^ 2 * ∑ j ∈ F.J \ D, c j ^ 2 := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  obtain ⟨A, hA⟩ : ∃ A, A = F.J \ D := ⟨_, rfl⟩
  have hAJ : A ⊆ F.J := hA ▸ Finset.sdiff_subset
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j ∈ A, c j ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨R, hR⟩ : ∃ R : ι → ℕ → ι → E, R = fun j e s =>
    F.gv D e s - F.gv (insert j D) e s - F.mv D e s (F.ξ D j e) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h := ⟨_, rfl⟩
  have hqh : h * q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 := by rw [hq]; field_simp
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hA, ← hS]
  -- the recursion of the weighted sum
  have hstep : ∀ t, (∑ j ∈ A, c j • F.ξ D j (t + 1)) = F.M D t (∑ j ∈ A, c j • F.ξ D j t)
      + F.η t • -(F.a • ∑ s ∈ F.J, (adjoint (F.X s)) (∑ j ∈ A, c j • R j t s)) := by
    intro t
    have h1 : ∑ s ∈ F.J, (adjoint (F.X s)) (∑ j ∈ A, c j • R j t s)
        = ∑ j ∈ A, c j • ∑ s ∈ F.J, (adjoint (F.X s)) (R j t s) := by
      simp only [map_sum, map_smul, Finset.smul_sum]
      exact Finset.sum_comm
    rw [h1, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F.ξ_succ D D j t, map_smul, hR]
    module
  have hduh := F.duhamel D (fun t => ∑ j ∈ A, c j • F.ξ D j t)
    (fun e => -(F.a • ∑ s ∈ F.J, (adjoint (F.X s)) (∑ j ∈ A, c j • R j e s)))
    (by simp [F.ξ_zero]) hstep t
  -- size of the source
  have hsrc : ∀ e ≤ T, ∑ s ∈ F.J, ‖∑ j ∈ A, c j • R j e s‖ ^ 2
      ≤ (1700 * H ^ 15 * Λ ^ 6 * τ ^ 4 * √S) ^ 2 := by
    intro e he
    have h1 : ∀ s ∈ F.J, ‖∑ j ∈ A, c j • R j e s‖ ^ 2
        ≤ 2 * (4 * H ^ 4 * Λ) ^ 2 * (if s ∈ A then c s ^ 2 else 0)
          + 2 * (S * (h ^ 2 * (H * q ^ 2) ^ 2)) := by
      intro s hs
      by_cases hsD : s ∈ D
      · have h2 : ∑ j ∈ A, c j • R j e s = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hR]
          show c j • (F.gv D e s - F.gv (insert j D) e s - F.mv D e s (F.ξ D j e)) = 0
          have h3 : F.gv D e s - F.gv (insert j D) e s - F.mv D e s (F.ξ D j e) = 0 := by
            unfold gv mv; simp [hsD]
          rw [h3, smul_zero]
        rw [h2, norm_zero, zero_pow two_ne_zero]
        have : 0 ≤ (if s ∈ A then c s ^ 2 else 0) := by split_ifs; exacts [sq_nonneg _, le_rfl]
        positivity
      · have hsA : s ∈ A := hA ▸ Finset.mem_sdiff.2 ⟨hs, hsD⟩
        rw [ite_eq_left hsA, ← Finset.add_sum_erase A _ hsA]
        refine (norm_add_sq_le_two _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          have h3 : ‖R s e s‖ ≤ 4 * H ^ 4 * Λ := by
            rw [hR]; exact C.resid_base_self_le hD (hA ▸ hsA) he
          have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
          nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (c s))]
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (norm_sum_smul_sq_le_card (A.erase s) c (fun j => R j e s) (B := H * q ^ 2)
            (N := h ^ 2) (C.card_le _ ((Finset.erase_subset _ _).trans hAJ))
            (fun j hj => ?_)).trans ?_
          · obtain ⟨hjs, hjA⟩ := Finset.mem_erase.1 hj
            have hjA' : j ∈ F.J \ D := hA ▸ hjA
            have hsj : s ∉ insert j D := by
              rw [Finset.mem_insert]; push Not; exact ⟨fun h => hjs h.symm, hsD⟩
            rw [hR]
            refine (C.resid_base_le hsj e).trans (mul_le_mul_of_nonneg_left ?_ hH0.le)
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [hq]
            exact (C.one_deletion hD hjA' e he).2 s (Finset.mem_sdiff.2 ⟨hs, hsj⟩)
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hS]; exact sum_sq_mono (Finset.erase_subset _ _) c
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
    have h5 : ∑ s ∈ F.J with s ∈ A, c s ^ 2 = S := by
      rw [hS]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAJ h, h⟩⟩
    rw [h5]
    have h6 : (F.J.card : ℝ) * (2 * (S * (h ^ 2 * (H * q ^ 2) ^ 2)))
        ≤ h ^ 2 * (2 * (S * (h ^ 2 * (H * q ^ 2) ^ 2))) :=
      mul_le_mul_of_nonneg_right C.card (by positivity)
    have h7 : h ^ 2 * (2 * (S * (h ^ 2 * (H * q ^ 2) ^ 2)))
        = S * (2672672 * H ^ 30 * Λ ^ 12 * τ ^ 8) := by
      calc _ = 2 * S * H ^ 2 * (h * q) ^ 4 := by ring
        _ = _ := by rw [hqh]; ring
    have h8 : 2 * (4 * H ^ 4 * Λ) ^ 2 * S ≤ S * (32 * H ^ 30 * Λ ^ 12 * τ ^ 8) := by
      have h9 := mono_le hH hΛ hτ (c := 32) (c' := 32) le_rfl (by norm_num)
        (show 8 ≤ 30 by norm_num) (show 2 ≤ 12 by norm_num) (show 0 ≤ 8 by norm_num)
      calc 2 * (4 * H ^ 4 * Λ) ^ 2 * S = S * (32 * H ^ 8 * Λ ^ 2 * τ ^ 0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 hS0
    have h10 : (1700 * H ^ 15 * Λ ^ 6 * τ ^ 4 * √S) ^ 2 = S * (2890000 * H ^ 30 * Λ ^ 12 * τ ^ 8) := by
      rw [mul_pow, Real.sq_sqrt hS0]; ring
    rw [h10]
    have h11 : 0 ≤ S * (H ^ 30 * Λ ^ 12 * τ ^ 8) := by positivity
    nlinarith [h6, h7, h8, h11]
  have hfin := C.sum_le (hD.trans (by norm_num)) ht
    (fun e => -(F.a • ∑ s ∈ F.J, (adjoint (F.X s)) (∑ j ∈ A, c j • R j e s)))
    (W := 2 * H / h * (1700 * H ^ 15 * Λ ^ 6 * τ ^ 4 * √S)) (by positivity)
    (fun e he => C.src_le F.J _ (by positivity) (hsrc e (by omega)))
  rw [← hduh] at hfin
  calc ‖∑ j ∈ A, c j • F.ξ D j t‖ ^ 2
      ≤ (Λ * (2 * H / h * (1700 * H ^ 15 * Λ ^ 6 * τ ^ 4 * √S))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hfin 2
    _ = (3400 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h) ^ 2 * (√S) ^ 2 := by ring
    _ = (3400 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h) ^ 2 * S := by rw [Real.sq_sqrt hS0]

end Ctl
end RunFam
end CVNet.StableTraining
