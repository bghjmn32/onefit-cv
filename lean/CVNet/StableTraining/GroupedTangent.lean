import CVNet.StableTraining.BoundedTime
import CVNet.StableTraining.SignedReading
/-! # Leaving all sources out of the linearisation at once

One pass through a stored run can read many sources at the same time only if they share one linearisation. Here the points of a
whole group `G` are left out of it. When every linearised step is under control for every group of removed points, the
first-order effect of deleting `j ∈ G` changes by at most `O(√|G| / n)`. Convex losses with weight decay, and training for a
bounded learning time, satisfy this condition for every number of steps. -/

open MeasureTheory Finset

namespace CVNet

namespace StableTraining
variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : RunFam ι Θ E} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ}

/-- The other training points read the first-order effect of deleting `j` at the level `1 / √n`. -/
theorem RunFam.Ctl.read_tanDev_le (C : F.Ctl T H h Λ τ w) {j : ι} (hj : j ∈ F.J) {t : ℕ} (ht : t ≤ T) {s : ι} (hs : s ∈ F.J \ {j}) :
    ‖F.X s (F.tanDev j t)‖ ≤ 7000 * H ^ 17 * Λ ^ 7 * τ ^ 4 / h := by
  have hH := C.H1; have hh := C.h0; have hΛ := C.Λ1; have hτ := C.τ1
  have hH0 := C.H0; have hΛ0 := C.Λ0; have hτ0 := C.τ0
  have hj' : j ∈ F.J \ ∅ := by rwa [Finset.sdiff_empty]
  have h1 : ‖F.X s (F.ξ ∅ j t)‖ ≤ 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 / h :=
    (C.one_deletion (D := ∅) (by simp) hj' t ht).2 s (by rwa [insert_empty_eq])
  have h2 : ‖F.X s (F.gap j t)‖ ≤ H * h * (6936 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h ^ 2) :=
    (C.read_le s _).trans (mul_le_mul_of_nonneg_left (C.gap_le hj t ht) (by positivity))
  have e1 : F.tanDev j t = F.ξ ∅ j t - F.gap j t := by unfold RunFam.gap; abel
  rw [e1, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : 34 * H ^ 7 * Λ ^ 3 * τ ^ 2 ≤ 34 * H ^ 17 * Λ ^ 7 * τ ^ 4 :=
    mono_le hH hΛ hτ le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : H * h * (6936 * H ^ 16 * Λ ^ 7 * τ ^ 4 / h ^ 2) = 6936 * H ^ 17 * Λ ^ 7 * τ ^ 4 / h := by field_simp
  rw [h4, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hh.le
  have h5 : 0 ≤ H ^ 17 * Λ ^ 7 * τ ^ 4 := by positivity
  linarith

end StableTraining

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

open StableTraining

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- Derivative of training step `t` at the parameters `ϑ`, with the points of `G` left out of the batch gradient. -/
noncomputable def linAt (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) : Θ →L[ℝ] Θ :=
  S.keep t • ContinuousLinearMap.id ℝ Θ - (S.lr t * (((K : ℝ) - 1) * b)⁻¹) •
    ∑ s ∈ trainPts k G, S.wt k t s • ((ContinuousLinearMap.adjoint (S.read (x s))) ∘L
      (fderiv ℝ (S.grad (x s)) (S.read (x s) ϑ)) ∘L (S.read (x s)))

/-- **Linearised steps are under control for every group of removed points**: `D t` bounds the amplification accumulated up to
time `t` along the stored run, and `D` stays below `Λ` for all `T` steps. -/
def StableSteps (T : ℕ) (Λ : ℝ) (x : Pt K b → Z) (k : Fin K) : Prop :=
  ∃ D : ℕ → ℝ, (∀ t ≤ T, 0 ≤ D t ∧ D t ≤ Λ) ∧
    ∀ G : Finset (Pt K b), ∀ t < T, ‖S.linAt x k G t (S.par x k ∅ t)‖ * D t + S.lr t ≤ D (t + 1)

/-- With convex losses and weight decay a linearised step contracts by the decay factor, whatever the group and the parameters. -/
theorem norm_linAt_le {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ lam : ℝ} (hS : S.PlainGD A) (hc : S.ConvexDecay T A ϱ lam)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t < T) (ϑ : Θ) :
    ‖S.linAt x k B t ϑ‖ ≤ 1 - S.lr t * lam := by
  have hη := hS.lr_nonneg t
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL0 : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) hb0
  have hR : 0 ≤ ϱ ^ 2 * ((K : ℝ) * b) := by positivity
  -- `n / L ≤ 2`
  have hnL : (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b))) ≤ 2 * A ^ 2 * ϱ ^ 2 := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, inv_zero, zero_mul]; positivity
    · rw [inv_mul_le_iff₀ h0]
      have h1 : (K : ℝ) * b ≤ 2 * (((K : ℝ) - 1) * b) := by nlinarith
      have h2 : 0 ≤ A ^ 2 * ϱ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hstep : S.lr t * (lam + (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b)))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) hη).trans (hc.step t ht)
  have h := norm_decay_step_le (trainPts k B) (fun s => S.read (x s))
    (fun s => S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) ϑ)) (A := A ^ 2) (R := ϱ ^ 2 * ((K : ℝ) * b))
    (lam := lam) (η := S.lr t) (c := (((K : ℝ) - 1) * b)⁻¹) (sq_nonneg A) hη (inv_nonneg.2 hL0) hR
    (fun s _ u v => by
      simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, hc.symm])
    (fun s _ u => by
      simp only [smul_apply, real_inner_smul_left]
      exact mul_nonneg (hc.wt_nonneg k t s) (hc.psd _ _ u))
    (fun s _ u => by
      have hA := hS.nonneg (x s)
      have h1 : (inner ℝ (fderiv ℝ (S.grad (x s)) (S.read (x s) ϑ) u) u : ℝ) ≤ A * ‖u‖ ^ 2 := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [sq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hS.norm_fderiv_grad_le _ _) (norm_nonneg _))
      have h2 : S.wt k t s ≤ A := (le_abs_self _).trans (hS.wt_le k t s)
      simp only [smul_apply, real_inner_smul_left]
      calc _ ≤ A * (A * ‖u‖ ^ 2) := mul_le_mul h2 h1 (hc.psd _ _ u) hA
        _ = _ := by ring)
    (fun v => by
      refine le_trans ?_ (hx v)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    hstep
  refine le_trans (le_of_eq ?_) h
  unfold linAt
  rw [hc.keep_eq t ht]
  congr 3
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- Without convexity a linearised step expands by at most `exp (2 A² ϱ² lr_t)`, whatever the group and the parameters. -/
theorem norm_linAt_le_exp {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ H : ℝ} (hS : S.PlainGD A) (hT : S.BoundedTime T H)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t < T) (ϑ : Θ) :
    ‖S.linAt x k B t ϑ‖ ≤ Real.exp (2 * A ^ 2 * ϱ ^ 2 * S.lr t) := by
  have hη := hS.lr_nonneg t
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL0 : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) hb0
  have hR : 0 ≤ ϱ ^ 2 * ((K : ℝ) * b) := by positivity
  have hnL : (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b))) ≤ 2 * A ^ 2 * ϱ ^ 2 := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, inv_zero, zero_mul]; positivity
    · rw [inv_mul_le_iff₀ h0]
      have h1 : (K : ℝ) * b ≤ 2 * (((K : ℝ) - 1) * b) := by nlinarith
      have h2 : 0 ≤ A ^ 2 * ϱ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have h := norm_sum_sandwich_le (trainPts k B) (fun s => S.read (x s))
    (fun s => S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) ϑ)) (sq_nonneg A) hR
    (fun s _ => by
      rw [norm_smul, Real.norm_eq_abs, sq]
      exact mul_le_mul (hS.wt_le k t s) (hS.norm_fderiv_grad_le _ _) (norm_nonneg _) (hS.nonneg (x s)))
    (fun v => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans (hx v))
  have e : S.linAt x k B t ϑ = S.keep t • ContinuousLinearMap.id ℝ Θ - (S.lr t * (((K : ℝ) - 1) * b)⁻¹) •
      ∑ s ∈ trainPts k B, (ContinuousLinearMap.adjoint (S.read (x s))) ∘L
        (S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) ϑ)) ∘L (S.read (x s)) := by
    unfold linAt
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖S.keep t • ContinuousLinearMap.id ℝ Θ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hT.keep_le t ht)).trans ContinuousLinearMap.norm_id_le
  have h2 : 0 ≤ S.lr t * (((K : ℝ) - 1) * b)⁻¹ := mul_nonneg hη (inv_nonneg.2 hL0)
  have h3 : S.lr t * (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b))) ≤ S.lr t * (2 * A ^ 2 * ϱ ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnL hη
  have h4 := (norm_smul_le (S.lr t * (((K : ℝ) - 1) * b)⁻¹) (∑ s ∈ trainPts k B, (ContinuousLinearMap.adjoint (S.read (x s))) ∘L
        (S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) ϑ)) ∘L (S.read (x s))))
  rw [Real.norm_of_nonneg h2] at h4
  refine (add_le_add h1 (h4.trans ((mul_le_mul_of_nonneg_left h h2).trans h3))).trans ?_
  have := Real.add_one_le_exp (2 * A ^ 2 * ϱ ^ 2 * S.lr t)
  linarith

/-- **Convex losses with weight decay control the linearised steps of every group.** -/
theorem ConvexDecay.stableSteps {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ lam : ℝ} (hc : S.ConvexDecay T A ϱ lam) (hS : S.PlainGD A)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) : S.StableSteps T (max 1 (1 / lam)) x k := by
  have hlam := hc.lam_pos
  refine ⟨fun _ => 1 / lam, fun t _ => ⟨by positivity, le_max_right _ _⟩, fun G t ht => ?_⟩
  have h1 := norm_linAt_le hS hc hK hx k G ht (S.par x k ∅ t)
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) le_rfl).trans (le_of_eq ?_)
  field_simp; ring

/-- **Training for a bounded learning time controls the linearised steps of every group.** -/
theorem BoundedTime.stableSteps {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ H : ℝ} (hT : S.BoundedTime T H) (hS : S.PlainGD A)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) :
    S.StableSteps T (max 1 (H * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H))) x k := by
  have hc : 0 ≤ 2 * A ^ 2 * ϱ ^ 2 := by positivity
  set c := 2 * A ^ 2 * ϱ ^ 2 with hcd
  have h0 : ∀ t, 0 ≤ ∑ u ∈ range t, S.lr u := fun t => Finset.sum_nonneg fun u _ => hS.lr_nonneg u
  have hsum : ∀ t ≤ T, ∑ u ∈ range t, S.lr u ≤ H := fun t ht =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht) fun u _ _ => hS.lr_nonneg u).trans hT.sum_lr
  refine ⟨fun t => (∑ u ∈ range t, S.lr u) * Real.exp (c * ∑ u ∈ range t, S.lr u), fun t ht => ⟨?_, ?_⟩, fun G t ht => ?_⟩
  · exact mul_nonneg (h0 t) (Real.exp_pos _).le
  · refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (hsum t ht) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hsum t ht) hc)) (Real.exp_pos _).le
      ((h0 t).trans (hsum t ht))
  · have h1 := norm_linAt_le_exp hS hT hK hx k G ht (S.par x k ∅ t)
    have hη := hS.lr_nonneg t
    beta_reduce
    rw [Finset.sum_range_succ]
    set s := ∑ u ∈ range t, S.lr u with hs
    have hs0 : 0 ≤ s := h0 t
    have e1 : Real.exp (c * (s + S.lr t)) = Real.exp (c * S.lr t) * Real.exp (c * s) := by rw [← Real.exp_add]; ring_nf
    have h2 : 1 ≤ Real.exp (c * (s + S.lr t)) := Real.one_le_exp (by positivity)
    calc ‖S.linAt x k G t (S.par x k ∅ t)‖ * (s * Real.exp (c * s)) + S.lr t
        ≤ Real.exp (c * S.lr t) * (s * Real.exp (c * s)) + S.lr t * Real.exp (c * (s + S.lr t)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (mul_nonneg hs0 (Real.exp_pos _).le)) (le_mul_of_one_le_right hη h2)
      _ = _ := by rw [e1]; ring

/-- First-order effect of deleting `j` with `j` alone left out of the linearisation, minus the one with all points of `G` left
out. -/
noncomputable def groupGap (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) : Θ :=
  (S.tan 1 x k {j} j t).1 - (S.tan 1 x k G j t).1

variable {S}

theorem tan_succ_fst {A : ℝ} (hS : S.PlainGD A) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    (S.tan 1 x k G j (t + 1)).1
      = S.keep t • (S.tan 1 x k G j t).1 - S.lr t • (S.curv x k G t (S.tan 1 x k G j t).1 + S.force x k t j) := by
  show S.keep t • (S.tan 1 x k G j t).1 - S.lr t • (S.mom t • (S.tan 1 x k G j t).2
        + ((1 : ℝ) • S.curv x k G t (S.tan 1 x k G j t).1 + S.force x k t j))
      - S.ext t • ((1 : ℝ) • S.curv x k G t (S.tan 1 x k G j t).1 + S.force x k t j) = _
  rw [hS.mom_zero, hS.ext_zero, zero_smul, zero_smul, zero_add, sub_zero, one_smul]

theorem linAt_apply (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (v : Θ) :
    S.linAt x k G t (S.par x k ∅ t) v = S.keep t • v - S.lr t • S.curv x k G t v := by
  unfold linAt curv
  simp [_root_.sum_apply, smul_smul]

/-- One training step for `groupGap`. -/
theorem groupGap_succ {A : ℝ} (hS : S.PlainGD A) (x : Pt K b → Z) (k : Fin K) {G : Finset (Pt K b)} {j : Pt K b} (hj : j ∈ G) (t : ℕ) :
    S.groupGap x k G j (t + 1) = S.linAt x k G t (S.par x k ∅ t) (S.groupGap x k G j t)
      + S.lr t • -((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts k {j} \ trainPts k G, (ContinuousLinearMap.adjoint (S.read (x s)))
          (S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k ∅ t)) (S.read (x s) (S.tan 1 x k {j} j t).1))) := by
  have hsub : trainPts k G ⊆ trainPts k {j} := by
    intro p hp
    simp only [trainPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1, fun e => hp.2 (e ▸ hj)⟩
  have h1 : ∀ v, S.curv x k {j} t v = S.curv x k G t v + (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts k {j} \ trainPts k G,
      (ContinuousLinearMap.adjoint (S.read (x s)))
        (S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k ∅ t)) (S.read (x s) v)) := by
    intro v
    unfold curv
    rw [← smul_add, ← Finset.sum_sdiff hsub, add_comm]
    simp only [map_smul]
  unfold groupGap
  rw [tan_succ_fst hS, tan_succ_fst hS, map_sub, linAt_apply, linAt_apply, h1]
  module

/-- **Leaving a whole group out of the linearisation** changes the first-order effect of a deletion by `O(√|G| / n)`, for any number of
steps. -/
theorem norm_groupGap_le {A : ℝ} (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 1 ≤ b) {T : ℕ} {ϱ Λ τ : ℝ} {x : Pt K b → Z}
    (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b)) {k : Fin K}
    (hx : S.StableAt T ϱ Λ τ x k) (hst : S.StableSteps T Λ x k) {G : Finset (Pt K b)} {j : Pt K b} (hj : j ∈ G) (hjk : j.1 ≠ k) :
    ‖S.groupGap x k G j T‖ ≤ 14000 * hbd A ϱ ^ 19 * Λ ^ 8 * τ ^ 4 * √(G.card : ℝ) / √((K : ℝ) * b) ^ 2 := by
  obtain ⟨w, C⟩ := foldRuns_ctl hS x k hK hb hΛ hτ hsm hx
  obtain ⟨D, hD, hstep⟩ := hst
  have hH0 := C.H0; have hs0 := C.h0
  have hA2 : A ^ 2 ≤ hbd A ϱ := (le_hbd A ϱ).2.1
  set H := hbd A ϱ with hHd
  set s := √((K : ℝ) * b) with hs
  have hΛ0 : 0 < Λ := by linarith
  have hτ0 : 0 < τ := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 7000 * H ^ 17 * Λ ^ 7 * τ ^ 4 / s := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * H / s * (√(G.card : ℝ) * (H * q)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrest : ∀ t ≤ T, ‖-((((K : ℝ) - 1) * b)⁻¹ • ∑ p ∈ trainPts k {j} \ trainPts k G, (ContinuousLinearMap.adjoint (S.read (x p)))
      (S.wt k t p • fderiv ℝ (S.grad (x p)) (S.read (x p) (S.par x k ∅ t)) (S.read (x p) (S.tan 1 x k {j} j t).1)))‖ ≤ r := by
    intro t ht
    rw [hr]
    refine C.src_le (trainPts k {j} \ trainPts k G) (fun p => S.wt k t p • fderiv ℝ (S.grad (x p)) (S.read (x p) (S.par x k ∅ t))
      (S.read (x p) (S.tan 1 x k {j} j t).1)) (W := √(G.card : ℝ) * (H * q)) (by positivity) ?_
    have h1 : ∀ p ∈ trainPts k {j} \ trainPts k G, ‖S.wt k t p • fderiv ℝ (S.grad (x p)) (S.read (x p) (S.par x k ∅ t))
        (S.read (x p) (S.tan 1 x k {j} j t).1)‖ ^ 2 ≤ (H * q) ^ 2 := by
      intro p hp
      have hp' : p ∈ (foldRuns hS x k).J \ {j} := by
        show p ∈ trainPts k ∅ \ {j}
        rw [← trainPts_eq_sdiff]; exact (Finset.mem_sdiff.1 hp).1
      have hj' : j ∈ (foldRuns hS x k).J := by
        show j ∈ trainPts k ∅
        simp [trainPts, hjk]
      have h2 := C.read_tanDev_le hj' ht hp'
      rw [← tan_eq_tanDev hS, ← hq] at h2
      have h3 : ‖S.wt k t p • fderiv ℝ (S.grad (x p)) (S.read (x p) (S.par x k ∅ t))‖ ≤ H := by
        rw [norm_smul, Real.norm_eq_abs]
        refine le_trans ?_ hA2
        rw [sq]
        exact mul_le_mul (hS.wt_le k t p) (hS.norm_fderiv_grad_le _ _) (norm_nonneg _) (hS.nonneg (x p))
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact ((S.wt k t p • fderiv ℝ (S.grad (x p)) (S.read (x p) (S.par x k ∅ t))).le_opNorm _).trans
        (mul_le_mul h3 h2 (norm_nonneg _) hH0.le)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow (√(G.card : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hU : trainPts k {j} \ trainPts k G ⊆ G := by
      intro p hp
      simp only [trainPts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hp
      exact hp.2 hp.1.1
    exact_mod_cast Finset.card_le_card hU
  have key : ∀ t ≤ T, ‖S.groupGap x k G j t‖ ≤ D t * r := by
    intro t
    induction t with
    | zero =>
      intro _
      have h1 : S.groupGap x k G j 0 = 0 := by
        show (0 : Θ) - 0 = 0
        rw [sub_zero]
      rw [h1, norm_zero]
      exact mul_nonneg (hD 0 (Nat.zero_le _)).1 hr0
    | succ t ih =>
      intro ht
      rw [groupGap_succ hS x k hj]
      have h1 := ih (by omega)
      have h2 := hrest t (by omega)
      have hη := hS.lr_nonneg t
      refine (norm_add_le _ _).trans ?_
      have h3 := ((S.linAt x k G t (S.par x k ∅ t)).le_opNorm (S.groupGap x k G j t)).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      have h4 : ‖S.lr t • -((((K : ℝ) - 1) * b)⁻¹ • ∑ p ∈ trainPts k {j} \ trainPts k G, (ContinuousLinearMap.adjoint (S.read (x p)))
          (S.wt k t p • fderiv ℝ (S.grad (x p)) (S.read (x p) (S.par x k ∅ t)) (S.read (x p) (S.tan 1 x k {j} j t).1)))‖ ≤ S.lr t * r := by
        rw [norm_smul, Real.norm_of_nonneg hη]
        exact mul_le_mul_of_nonneg_left h2 hη
      refine (add_le_add h3 h4).trans ?_
      calc ‖S.linAt x k G t (S.par x k ∅ t)‖ * (D t * r) + S.lr t * r
          = (‖S.linAt x k G t (S.par x k ∅ t)‖ * D t + S.lr t) * r := by ring
        _ ≤ D (t + 1) * r := mul_le_mul_of_nonneg_right (hstep G t (by omega)) hr0
  refine (key T le_rfl).trans ((mul_le_mul_of_nonneg_right (hD T le_rfl).2 hr0).trans (le_of_eq ?_))
  rw [hr, hq]; field_simp; ring

end GDSpec
end
end CVNet
