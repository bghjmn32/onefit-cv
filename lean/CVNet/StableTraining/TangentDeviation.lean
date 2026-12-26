import CVNet.StableTraining.HeldOutFirst
/-! # The effect of one deletion, read off the run on all training points

`tanDev j` propagates the gradient of the sample `j` through the training steps, linearised along the
run that uses all training points; the term of `j` itself is left out of the linearisation. It needs the
stored run only, no second training run. Its distance to the true effect of deleting `j` is
`O(Λ⁷ τ⁴ / n)`, smaller than the effect itself by a factor of order `√n`, for any number of steps. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RunFam
variable (F : RunFam ι Θ E)

/-- first-order effect of deleting `j`, propagated along the run on all training points -/
noncomputable def tanDev (j : ι) : ℕ → Θ
  | 0 => 0
  | t + 1 => F.κ t • tanDev j t - (F.η t * F.a) • (∑ s ∈ F.J \ {j}, (adjoint (F.X s))
      (fderiv ℝ (F.g t s) (F.X s (F.θ ∅ t)) (F.X s (tanDev j t)))
        + (adjoint (F.X j)) (F.g t j (F.X j (F.θ ∅ t))))

/-- true effect minus first-order effect -/
noncomputable def gap (j : ι) (t : ℕ) : Θ := F.ξ ∅ j t - F.tanDev j t

/-- residual of the training point `s` in the recursion of `gap` -/
noncomputable def gapRes (j : ι) (t : ℕ) (s : ι) : E :=
  (F.g t s (F.X s (F.θ ∅ t)) - F.g t s (F.X s (F.θ {j} t))
      - fderiv ℝ (F.g t s) (F.X s (F.θ {j} t)) (F.X s (F.ξ ∅ j t)))
    - (fderiv ℝ (F.g t s) (F.X s (F.θ ∅ t)) (F.X s (F.tanDev j t))
      - fderiv ℝ (F.g t s) (F.X s (F.θ {j} t)) (F.X s (F.tanDev j t)))

theorem gap_zero (j : ι) : F.gap j 0 = 0 := by
  unfold gap; rw [F.ξ_zero]; simp [tanDev]

/-- one training step for `gap`, linearised along the run without `j` -/
theorem gap_succ {j : ι} (hj : j ∈ F.J) (t : ℕ) : F.gap j (t + 1) = F.M {j} t (F.gap j t)
    + F.η t • -(F.a • ∑ s ∈ F.J \ {j}, (adjoint (F.X s)) (F.gapRes j t s)) := by
  have h0 : F.θ ∅ (t + 1) = F.κ t • F.θ ∅ t - (F.η t * F.a) • ((adjoint (F.X j)) (F.g t j (F.X j (F.θ ∅ t)))
      + ∑ s ∈ F.J \ {j}, (adjoint (F.X s)) (F.g t s (F.X s (F.θ ∅ t)))) := by
    rw [F.θ_succ, Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase,
      Finset.add_sum_erase F.J (fun s => (adjoint (F.X s)) (F.g t s (F.X s (F.θ ∅ t)))) hj]
  have h1 := F.θ_succ {j} t
  have h2 : ∀ v, F.M {j} t v = F.κ t • v - (F.η t * F.a) • ∑ s ∈ F.J \ {j}, (adjoint (F.X s))
      (fderiv ℝ (F.g t s) (F.X s (F.θ {j} t)) (F.X s v)) := by
    intro v; simp [M, _root_.sum_apply]
  rw [h2]
  show (F.θ ∅ (t + 1) - F.θ (insert j ∅) (t + 1)) - F.tanDev j (t + 1) = _
  rw [insert_empty_eq, h0, h1]
  simp only [gap, gapRes, ξ, insert_empty_eq, tanDev, map_sub, Finset.sum_sub_distrib]
  module

variable {F} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ} {I : Finset ι} {ψ : ι → E → ℝ}

namespace Ctl
variable (C : F.Ctl T H h Λ τ w)
include C

theorem gapRes_le (j s : ι) (t : ℕ) : ‖F.gapRes j t s‖
    ≤ H * ‖F.X s (F.ξ ∅ j t)‖ ^ 2 + H * ‖F.X s (F.ξ ∅ j t)‖ * ‖F.X s (F.tanDev j t)‖ := by
  have e1 : F.X s (F.θ {j} t) - F.X s (F.θ ∅ t) = -F.X s (F.ξ ∅ j t) := by
    unfold ξ; rw [insert_empty_eq, map_sub]; abel
  have h1 := (taylor_first (F.g t s) (C.smooth t s) (C.der t s) (F.X s (F.θ {j} t)) (F.X s (F.θ ∅ t))).2
  rw [e1, norm_neg, map_neg, ← norm_neg] at h1
  have h2 : ‖fderiv ℝ (F.g t s) (F.X s (F.θ {j} t)) - fderiv ℝ (F.g t s) (F.X s (F.θ ∅ t))‖
      ≤ H * ‖F.X s (F.θ {j} t) - F.X s (F.θ ∅ t)‖ :=
    grp_lipD (F.g t s) ((C.smooth t s).of_le (by norm_num)) (r := max ‖F.X s (F.θ {j} t)‖ ‖F.X s (F.θ ∅ t)‖)
      (fun e _ => C.der t s e 2 (by norm_num)) (le_max_right _ _) (le_max_left _ _)
  rw [e1, norm_neg, norm_sub_rev] at h2
  have h3 := (le_opNorm (fderiv ℝ (F.g t s) (F.X s (F.θ ∅ t)) - fderiv ℝ (F.g t s) (F.X s (F.θ {j} t)))
    (F.X s (F.tanDev j t))).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  rw [_root_.sub_apply] at h3
  unfold gapRes
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq_of_le ?_ h1) h3)
  congr 1
  abel

/-- **The first-order effect of a deletion is accurate to order `1 / n`**, for any number of steps. -/
theorem gap_le {j : ι} (hj : j ∈ F.J) : ∀ t ≤ T, ‖F.gap j t‖ ≤ 6936 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h ^ 2 := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqh : q * h = 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 := by rw [hq]; field_simp
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 6 * H ^ 2 * Λ * q ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRe : R = 6936 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h ^ 2 := by rw [hR, hq]; field_simp; ring
  rw [← hRe]
  have hj' : j ∈ F.J \ ∅ := by rwa [Finset.sdiff_empty]
  have hc : ({j} : Finset ι).card ≤ 2 := by simp
  have hread : ∀ t ≤ T, ∀ s ∈ F.J \ {j}, ‖F.X s (F.ξ ∅ j t)‖ ≤ q := by
    intro t ht s hs
    rw [hq]
    exact (C.one_deletion (D := ∅) (by simp) hj' t ht).2 s (by rwa [insert_empty_eq])
  -- the feedback of the gap is smaller than the main residual
  have hsm : 9 * H ^ 3 * Λ * q ≤ 1 := by
    have h1 : 306 * H ^ 10 * Λ ^ 4 * τ ^ 2 ≤ h :=
      (mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans C.small
    have h2 : 9 * H ^ 3 * Λ * q = 306 * H ^ 10 * Λ ^ 4 * τ ^ 2 / h := by rw [hq]; field_simp; ring
    rw [h2]; exact (div_le_one hh).2 h1
  have hHR : 2 * (H * h * R) ^ 2 ≤ q ^ 2 * h ^ 2 := by
    have h1 : 2 * (H * h * R) ^ 2 = 72 * (H ^ 3 * Λ * q) ^ 2 * (q ^ 2 * h ^ 2) := by rw [hR]; ring
    have h2 : (9 * H ^ 3 * Λ * q) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hsm
    have h3 : 72 * (H ^ 3 * Λ * q) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (H ^ 3 * Λ * q)]
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) h3
  have hduh := F.duhamel {j} (F.gap j) (fun t => -(F.a • ∑ s ∈ F.J \ {j}, (adjoint (F.X s)) (F.gapRes j t s)))
    (F.gap_zero j) (F.gap_succ hj)
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hsrc : ∀ e < t, ‖-(F.a • ∑ s ∈ F.J \ {j}, (adjoint (F.X s)) (F.gapRes j e s))‖ ≤ 6 * H ^ 2 * q ^ 2 := by
      intro e he
      have hge := ih e he (by omega)
      have h1 : ∑ s ∈ F.J \ {j}, ‖F.gapRes j e s‖ ^ 2 ≤ (3 * H * q ^ 2 * h) ^ 2 := by
        have h2 : ∀ s ∈ F.J \ {j}, ‖F.gapRes j e s‖ ^ 2
            ≤ 8 * H ^ 2 * q ^ 4 + 2 * H ^ 2 * q ^ 2 * ‖F.X s (F.gap j e)‖ ^ 2 := by
          intro s hs
          have h3 := hread e (by omega) s hs
          have h4 : ‖F.X s (F.tanDev j e)‖ ≤ q + ‖F.X s (F.gap j e)‖ := by
            have e2 : F.tanDev j e = F.ξ ∅ j e - F.gap j e := by unfold gap; abel
            rw [e2, map_sub]
            exact (norm_sub_le _ _).trans (add_le_add h3 le_rfl)
          have h5 : ‖F.gapRes j e s‖ ≤ 2 * H * q ^ 2 + H * q * ‖F.X s (F.gap j e)‖ := by
            refine (C.gapRes_le j s e).trans ?_
            calc H * ‖F.X s (F.ξ ∅ j e)‖ ^ 2 + H * ‖F.X s (F.ξ ∅ j e)‖ * ‖F.X s (F.tanDev j e)‖
                ≤ H * q ^ 2 + H * q * (q + ‖F.X s (F.gap j e)‖) := by gcongr
              _ = _ := by ring
          refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
          nlinarith [sq_nonneg (2 * H * q ^ 2 - H * q * ‖F.X s (F.gap j e)‖)]
        refine (Finset.sum_le_sum h2).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have h6 : ((F.J \ {j}).card : ℝ) ≤ h ^ 2 :=
          (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)).trans C.card
        have h7 : ∑ s ∈ F.J \ {j}, ‖F.X s (F.gap j e)‖ ^ 2 ≤ (H * h * R) ^ 2 :=
          (C.sum_sq_le _ _).trans (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
        have h8 : 0 ≤ H ^ 2 * q ^ 2 := by positivity
        calc ((F.J \ {j}).card : ℝ) * (8 * H ^ 2 * q ^ 4) + 2 * H ^ 2 * q ^ 2 * ∑ s ∈ F.J \ {j}, ‖F.X s (F.gap j e)‖ ^ 2
            ≤ h ^ 2 * (8 * H ^ 2 * q ^ 4) + 2 * H ^ 2 * q ^ 2 * (H * h * R) ^ 2 := by gcongr
          _ = h ^ 2 * (8 * H ^ 2 * q ^ 4) + H ^ 2 * q ^ 2 * (2 * (H * h * R) ^ 2) := by ring
          _ ≤ h ^ 2 * (8 * H ^ 2 * q ^ 4) + H ^ 2 * q ^ 2 * (q ^ 2 * h ^ 2) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hHR h8)
          _ = (3 * H * q ^ 2 * h) ^ 2 := by ring
      refine (C.src_le (F.J \ {j}) (F.gapRes j e) (W := 3 * H * q ^ 2 * h) (by positivity) h1).trans (le_of_eq ?_)
      field_simp
      ring
    rw [hduh t]
    refine (C.sum_le hc ht _ (by positivity) hsrc).trans (le_of_eq ?_)
    rw [hR]; ring

/-- **One entry of the table of deletion differences, without retraining**: if the held-out point `i`
reads `gap j T` at the level of an independent sample, the first-order reading is accurate to order `1 / n`. -/
theorem eval_tangent_le (Q : F.HeldOut T H h τ I ψ) {i j : ι} (hi : i ∈ I) (hj : j ∈ F.J)
    (hg : ‖F.X i (F.gap j T)‖ ≤ τ * ‖F.gap j T‖) :
    |F.eval T ψ ∅ i - F.eval T ψ {j} i - fderiv ℝ (ψ i) (F.X i (F.θ ∅ T)) (F.X i (F.tanDev j T))|
      ≤ 7000 * H ^ 17 * Λ ^ 7 * τ ^ 5 / h ^ 2 := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  have hj' : j ∈ F.J \ ∅ := by rwa [Finset.sdiff_empty]
  have h1 := (taylor_first (ψ i) (Q.smooth i) (Q.der i) (F.X i (F.θ ∅ T)) (F.X i (F.θ {j} T))).2
  have e1 : F.X i (F.θ ∅ T) - F.X i (F.θ {j} T) = F.X i (F.ξ ∅ j T) := by
    unfold ξ; rw [insert_empty_eq, map_sub]
  rw [e1] at h1
  have h2 := C.heldOut_read_le Q (D := ∅) (by simp) hi hj'
  have h3 : ‖F.X i (F.gap j T)‖ ≤ τ * (6936 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h ^ 2) :=
    hg.trans (mul_le_mul_of_nonneg_left (C.gap_le hj T le_rfl) hτ0.le)
  have h4 : ‖fderiv ℝ (ψ i) (F.X i (F.θ ∅ T)) (F.X i (F.gap j T))‖ ≤ H * (τ * (6936 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h ^ 2)) :=
    (le_opNorm _ _).trans (mul_le_mul (taylor_norms' (ψ i) (Q.der i) _).2.1 h3 (norm_nonneg _) hH0.le)
  have e2 : F.eval T ψ ∅ i - F.eval T ψ {j} i - fderiv ℝ (ψ i) (F.X i (F.θ ∅ T)) (F.X i (F.tanDev j T))
      = (ψ i (F.X i (F.θ ∅ T)) - ψ i (F.X i (F.θ {j} T)) - fderiv ℝ (ψ i) (F.X i (F.θ ∅ T)) (F.X i (F.ξ ∅ j T)))
        + fderiv ℝ (ψ i) (F.X i (F.θ ∅ T)) (F.X i (F.gap j T)) := by
    have e3 : F.tanDev j T = F.ξ ∅ j T - F.gap j T := by unfold gap; abel
    unfold eval
    rw [e3, map_sub, map_sub]; ring
  rw [e2, ← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ?_
  have h5 : H * ‖F.X i (F.ξ ∅ j T)‖ ^ 2 ≤ 9 * H ^ 5 * Λ ^ 2 * τ ^ 2 / h ^ 2 := by
    calc H * ‖F.X i (F.ξ ∅ j T)‖ ^ 2 ≤ H * (3 * H ^ 2 * Λ * τ / h) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have h6 : 9 * H ^ 5 * Λ ^ 2 * τ ^ 2 ≤ 9 * H ^ 17 * Λ ^ 7 * τ ^ 5 :=
    mono_le hH hΛ hτ le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 9 * H ^ 5 * Λ ^ 2 * τ ^ 2 / h ^ 2 ≤ 9 * H ^ 17 * Λ ^ 7 * τ ^ 5 / h ^ 2 :=
    div_le_div_of_nonneg_right h6 (by positivity)
  have h8 : 0 ≤ H ^ 17 * Λ ^ 7 * τ ^ 5 / h ^ 2 := by positivity
  calc _ ≤ 9 * H ^ 17 * Λ ^ 7 * τ ^ 5 / h ^ 2 + H * (τ * (6936 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h ^ 2)) :=
        add_le_add (h1.trans (h5.trans h7)) h4
    _ = 6945 * (H ^ 17 * Λ ^ 7 * τ ^ 5 / h ^ 2) := by ring
    _ ≤ 7000 * (H ^ 17 * Λ ^ 7 * τ ^ 5 / h ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) h8
    _ = _ := by ring

end Ctl
end RunFam
end CVNet.StableTraining
