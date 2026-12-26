import CVNet.Group.Taylor
/-! # Runs with deleted points: abstract form, linearisation and variation of constants

`RunFam` keeps only what the deterministic argument uses about one fold and one data set: a finite
family of linear readouts `X s`, gradient maps `g t s`, and for every deleted set `D` the run
`θ D`. `Ctl` lists the quantitative conditions, with `h² = n`. -/

open Finset ContinuousLinearMap

namespace CVNet.StableTraining

section Taylor
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (f : E → F) (hf : ContDiff ℝ 3 f) {Q : ℝ} (hQ : ∀ e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f e‖ ≤ Q)
include hf hQ

theorem taylor_first (p q : E) :
    ‖f p - f q‖ ≤ Q * ‖p - q‖ ∧ ‖f p - f q - fderiv ℝ f p (p - q)‖ ≤ Q * ‖p - q‖ ^ 2 :=
  grp_taylor_one f hf (ρ := max ‖p‖ ‖q‖) (fun e _ i hi => hQ e i hi) (le_max_left _ _) (le_max_right _ _)

theorem taylor_second (p pa pb pab : E) :
    ‖f p - f pa - f pb + f pab - fderiv ℝ f p (p - pa - pb + pab)
        - fderiv ℝ (fderiv ℝ f) p (p - pa) (p - pb)‖
      ≤ Q * (‖p - pa‖ + ‖p - pb‖ + ‖p - pa - pb + pab‖)
          * (‖p - pa - pb + pab‖ + ‖p - pa‖ * ‖p - pb‖) :=
  (grp_taylor_two f hf (ρ := max (max ‖p‖ ‖pa‖) (max ‖pb‖ ‖pab‖)) (fun e _ i hi => hQ e i hi)
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).2

omit hf in
theorem taylor_norms' (p : E) :
    ‖f p‖ ≤ Q ∧ ‖fderiv ℝ f p‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ Q := grp_norms f (hQ p)
end Taylor

/-- All runs of one fold on one data set. `J` is the training set, `X s` the readout of the sample
`s`, `g t s` its (weighted) training gradient at step `t`, `a = 1/L`, and `θ D` the run that leaves
out the points of `D`. -/
structure RunFam (ι Θ E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  J : Finset ι
  X : ι → Θ →L[ℝ] E
  g : ℕ → ι → E → E
  κ : ℕ → ℝ
  η : ℕ → ℝ
  a : ℝ
  θ : Finset ι → ℕ → Θ
  θ_zero : ∀ D, θ D 0 = θ ∅ 0
  θ_succ : ∀ D t, θ D (t + 1) = κ t • θ D t - (η t * a) • ∑ s ∈ J \ D,
    (adjoint (X s)) (g t s (X s (θ D t)))

variable {ι Θ E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RunFam
variable (F : RunFam ι Θ E)

/-- derivative of one training step along the run `θ D` -/
noncomputable def M (D : Finset ι) (t : ℕ) : Θ →L[ℝ] Θ :=
  F.κ t • ContinuousLinearMap.id ℝ Θ - (F.η t * F.a) • ∑ s ∈ F.J \ D,
    (adjoint (F.X s)) ∘L (fderiv ℝ (F.g t s) (F.X s (F.θ D t))) ∘L F.X s

/-- transition operator from time `e` to time `t` -/
noncomputable def Φ (D : Finset ι) (e : ℕ) : ℕ → Θ →L[ℝ] Θ
  | 0 => ContinuousLinearMap.id ℝ Θ
  | t + 1 => if e ≤ t then (F.M D t) ∘L (Φ D e t) else ContinuousLinearMap.id ℝ Θ

/-- effect of deleting `j` after `D` has been deleted -/
def ξ (D : Finset ι) (j : ι) (t : ℕ) : Θ := F.θ D t - F.θ (insert j D) t

/-- second-order effect of deleting `j` and `r` -/
def δ (j r : ι) (t : ℕ) : Θ := F.ξ ∅ r t - F.ξ {j} r t

/-- gradient of the sample `s` in the run `θ D`, zero when `s` is deleted -/
def gv (D : Finset ι) (t : ℕ) (s : ι) : E := if s ∈ D then 0 else F.g t s (F.X s (F.θ D t))

/-- linearised gradient of the sample `s` along the run `θ D`, zero when `s` is deleted -/
noncomputable def mv (D : Finset ι) (t : ℕ) (s : ι) (v : Θ) : E :=
  if s ∈ D then 0 else fderiv ℝ (F.g t s) (F.X s (F.θ D t)) (F.X s v)

omit [Fintype ι] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] in
theorem sum_sdiff_ite (A D : Finset ι) (f : ι → Θ) :
    ∑ s ∈ A \ D, f s = ∑ s ∈ A, if s ∈ D then 0 else f s := by
  rw [← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by by_cases h : s ∈ D <;> simp [h]

theorem θ_succ' (D : Finset ι) (t : ℕ) : F.θ D (t + 1) = F.κ t • F.θ D t
    - (F.η t * F.a) • ∑ s ∈ F.J, (adjoint (F.X s)) (F.gv D t s) := by
  rw [F.θ_succ, sum_sdiff_ite]
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold gv
  split_ifs <;> simp

theorem M_apply (D : Finset ι) (t : ℕ) (v : Θ) : F.M D t v = F.κ t • v
    - (F.η t * F.a) • ∑ s ∈ F.J, (adjoint (F.X s)) (F.mv D t s v) := by
  have h : ∑ s ∈ F.J, (adjoint (F.X s)) (F.mv D t s v)
      = ∑ s ∈ F.J \ D, (adjoint (F.X s)) (fderiv ℝ (F.g t s) (F.X s (F.θ D t)) (F.X s v)) := by
    rw [sum_sdiff_ite]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold mv
    split_ifs <;> simp
  rw [h]
  simp [M, _root_.sum_apply]

/-- one training step for the effect of a deletion, linearised along the run `θ D₀` -/
theorem ξ_succ (D₀ D : Finset ι) (j : ι) (t : ℕ) : F.ξ D j (t + 1) = F.M D₀ t (F.ξ D j t)
    + F.η t • -(F.a • ∑ s ∈ F.J, (adjoint (F.X s))
        (F.gv D t s - F.gv (insert j D) t s - F.mv D₀ t s (F.ξ D j t))) := by
  rw [M_apply]
  unfold ξ
  rw [θ_succ', θ_succ']
  simp only [map_sub, Finset.sum_sub_distrib]
  module

/-- one training step for the second-order effect, linearised along the run `θ D₀` -/
theorem δ_succ (D₀ : Finset ι) (j r : ι) (t : ℕ) : F.δ j r (t + 1) = F.M D₀ t (F.δ j r t)
    + F.η t • -(F.a • ∑ s ∈ F.J, (adjoint (F.X s))
        ((F.gv ∅ t s - F.gv {r} t s) - (F.gv {j} t s - F.gv {r, j} t s)
          - F.mv D₀ t s (F.δ j r t))) := by
  rw [M_apply]
  unfold δ ξ
  rw [θ_succ', θ_succ', θ_succ', θ_succ']
  simp only [map_sub, Finset.sum_sub_distrib, insert_empty_eq]
  module

theorem ξ_zero (D : Finset ι) (j : ι) : F.ξ D j 0 = 0 := by
  unfold ξ; rw [F.θ_zero D, F.θ_zero (insert j D), sub_self]

theorem δ_zero (j r : ι) : F.δ j r 0 = 0 := by
  unfold δ; rw [ξ_zero, ξ_zero, sub_self]

/-- variation of constants -/
theorem duhamel (D : Finset ι) (v f : ℕ → Θ) (h0 : v 0 = 0)
    (hs : ∀ t, v (t + 1) = F.M D t (v t) + F.η t • f t) (t : ℕ) :
    v t = ∑ e ∈ range t, F.η e • F.Φ D (e + 1) t (f e) := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [hs, Finset.sum_range_succ]
    have h1 : F.Φ D (t + 1) (t + 1) = ContinuousLinearMap.id ℝ Θ := by
      show (if t + 1 ≤ t then _ else _) = _
      rw [ite_eq_right (by omega)]
    rw [h1]
    congr 1
    conv_lhs => rw [ih]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' : e + 1 ≤ t := by have := Finset.mem_range.1 he; omega
    have h2 : F.Φ D (e + 1) (t + 1) = (F.M D t) ∘L (F.Φ D (e + 1) t) := by
      show (if e + 1 ≤ t then _ else _) = _
      rw [ite_eq_left he']
    rw [h2, map_smul]
    rfl

/-- The quantitative conditions; `h² = n`. -/
structure Ctl (T : ℕ) (H h Λ τ : ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  H1 : 1 ≤ H
  h1 : 1 ≤ h
  Λ1 : 1 ≤ Λ
  τ1 : 1 ≤ τ
  card : (F.J.card : ℝ) ≤ h ^ 2
  a0 : 0 ≤ F.a
  ah : F.a * h ^ 2 ≤ 2
  η0 : ∀ t, 0 ≤ F.η t
  smooth : ∀ t s, ContDiff ℝ 3 (F.g t s)
  der : ∀ t s e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (F.g t s) e‖ ≤ H
  stack : ∀ v, ∑ p, ‖F.X p v‖ ^ 2 ≤ H ^ 2 * h ^ 2 * ‖v‖ ^ 2
  w0 : ∀ t e, 0 ≤ w t e
  env : ∀ D : Finset ι, D.card ≤ 2 → ∀ t ≤ T, ∀ e < t, F.η e * ‖F.Φ D (e + 1) t‖ ≤ w t e
  wsum : ∀ t ≤ T, ∑ e ∈ range t, w t e ≤ Λ
  cross : ∀ D : Finset ι, D.card ≤ 2 → ∀ j ∈ D, j ∈ F.J → ∀ s ∈ F.J \ D, ∀ t ≤ T, ∀ e < t,
    ‖(F.X s) ∘L (F.Φ D (e + 1) t) ∘L (adjoint (F.X j))‖ ≤ τ * (H * h) * ‖F.Φ D (e + 1) t‖
  small : 40800 * H ^ 16 * Λ ^ 6 * τ ^ 2 ≤ h

variable {F} {T : ℕ} {H h Λ τ : ℝ} {w : ℕ → ℕ → ℝ}

namespace Ctl
variable (C : F.Ctl T H h Λ τ w)
include C

theorem H0 : 0 < H := lt_of_lt_of_le one_pos C.H1
theorem h0 : 0 < h := lt_of_lt_of_le one_pos C.h1
theorem Λ0 : 0 < Λ := lt_of_lt_of_le one_pos C.Λ1
theorem τ0 : 0 < τ := lt_of_lt_of_le one_pos C.τ1

theorem sum_sq_le (A : Finset ι) (v : Θ) : ∑ s ∈ A, ‖F.X s v‖ ^ 2 ≤ (H * h * ‖v‖) ^ 2 :=
  (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ((C.stack v).trans (le_of_eq (by ring)))

theorem read_le (s : ι) (v : Θ) : ‖F.X s v‖ ≤ H * h * ‖v‖ := by
  have h1 := C.sum_sq_le {s} v
  rw [Finset.sum_singleton] at h1
  have := C.H0; have := C.h0
  exact le_of_sq_le_sq h1 (by positivity)

theorem sum_four_le (A : Finset ι) (v : Θ) : ∑ s ∈ A, ‖F.X s v‖ ^ 4 ≤ (H * h * ‖v‖) ^ 4 := by
  calc ∑ s ∈ A, ‖F.X s v‖ ^ 4 ≤ ∑ s ∈ A, (H * h * ‖v‖) ^ 2 * ‖F.X s v‖ ^ 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (C.read_le s v) 2
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖F.X s v‖)]
    _ = (H * h * ‖v‖) ^ 2 * ∑ s ∈ A, ‖F.X s v‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (H * h * ‖v‖) ^ 2 * (H * h * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left (C.sum_sq_le A v) (sq_nonneg _)
    _ = (H * h * ‖v‖) ^ 4 := by ring

/-- the adjoint of the stacked readouts -/
theorem adj_sq_le (A : Finset ι) (u : ι → E) :
    ‖∑ s ∈ A, (adjoint (F.X s)) (u s)‖ ^ 2 ≤ (H * h) ^ 2 * ∑ s ∈ A, ‖u s‖ ^ 2 := by
  set v := ∑ s ∈ A, (adjoint (F.X s)) (u s) with hv
  rcases eq_or_ne v 0 with h0 | h0
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    have : 0 ≤ ∑ s ∈ A, ‖u s‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hp : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  have h1 : ‖v‖ ^ 2 ≤ ∑ s ∈ A, ‖u s‖ * ‖F.X s v‖ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hv, sum_inner]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact real_inner_le_norm _ _
  have h2 : (∑ s ∈ A, ‖u s‖ * ‖F.X s v‖) ^ 2 ≤ (∑ s ∈ A, ‖u s‖ ^ 2) * ∑ s ∈ A, ‖F.X s v‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : (‖v‖ ^ 2) ^ 2 ≤ (∑ s ∈ A, ‖u s‖ ^ 2) * (H * h * ‖v‖) ^ 2 :=
    (pow_le_pow_left₀ hp.le h1 2).trans (h2.trans (mul_le_mul_of_nonneg_left (C.sum_sq_le A v)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have h4 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ ((H * h) ^ 2 * ∑ s ∈ A, ‖u s‖ ^ 2) * ‖v‖ ^ 2 := by nlinarith [h3]
  exact le_of_mul_le_mul_right h4 hp

theorem a_le : F.a ≤ 2 / h ^ 2 := by
  have := C.h0
  rw [le_div_iff₀ (by positivity)]; exact C.ah

/-- size of a source term, squared -/
theorem src_sq_le (A : Finset ι) (u : ι → E) :
    ‖-(F.a • ∑ s ∈ A, (adjoint (F.X s)) (u s))‖ ^ 2 ≤ (2 * H / h) ^ 2 * ∑ s ∈ A, ‖u s‖ ^ 2 := by
  have hh := C.h0
  have hU : 0 ≤ ∑ s ∈ A, ‖u s‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [norm_neg, norm_smul, mul_pow, Real.norm_of_nonneg C.a0]
  calc F.a ^ 2 * ‖∑ s ∈ A, (adjoint (F.X s)) (u s)‖ ^ 2
      ≤ (2 / h ^ 2) ^ 2 * ((H * h) ^ 2 * ∑ s ∈ A, ‖u s‖ ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ C.a0 C.a_le 2) (C.adj_sq_le A u) (sq_nonneg _) (sq_nonneg _)
    _ = (2 * H / h) ^ 2 * ∑ s ∈ A, ‖u s‖ ^ 2 := by field_simp

/-- size of a source term -/
theorem src_le (A : Finset ι) (u : ι → E) {W : ℝ} (hW : 0 ≤ W) (hu : ∑ s ∈ A, ‖u s‖ ^ 2 ≤ W ^ 2) :
    ‖-(F.a • ∑ s ∈ A, (adjoint (F.X s)) (u s))‖ ≤ 2 * H / h * W := by
  have := C.H0; have := C.h0
  refine le_of_sq_le_sq ((C.src_sq_le A u).trans ?_) (by positivity)
  rw [mul_pow (2 * H / h)]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

omit C in
theorem norm_smul_Φ_le (C : F.Ctl T H h Λ τ w) {D : Finset ι} (hD : D.card ≤ 2) {t e : ℕ} (ht : t ≤ T)
    (he : e < t) (y : Θ) : ‖F.η e • F.Φ D (e + 1) t y‖ ≤ w t e * ‖y‖ := by
  rw [norm_smul, Real.norm_of_nonneg (C.η0 e)]
  calc F.η e * ‖F.Φ D (e + 1) t y‖ ≤ F.η e * (‖F.Φ D (e + 1) t‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm _ _) (C.η0 e)
    _ = F.η e * ‖F.Φ D (e + 1) t‖ * ‖y‖ := by ring
    _ ≤ w t e * ‖y‖ := mul_le_mul_of_nonneg_right (C.env D hD t ht e he) (norm_nonneg _)

/-- a source bounded by `W` at all earlier times produces a deviation of at most `Λ W` -/
theorem sum_le {D : Finset ι} (hD : D.card ≤ 2) {t : ℕ} (ht : t ≤ T) (f : ℕ → Θ) {W : ℝ} (hW : 0 ≤ W)
    (hf : ∀ e < t, ‖f e‖ ≤ W) : ‖∑ e ∈ range t, F.η e • F.Φ D (e + 1) t (f e)‖ ≤ Λ * W := by
  calc ‖∑ e ∈ range t, F.η e • F.Φ D (e + 1) t (f e)‖
      ≤ ∑ e ∈ range t, w t e * W := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
        have he' := Finset.mem_range.1 he
        exact (C.norm_smul_Φ_le hD ht he' (f e)).trans
          (mul_le_mul_of_nonneg_left (hf e he') (C.w0 t e))
    _ = (∑ e ∈ range t, w t e) * W := by rw [Finset.sum_mul]
    _ ≤ Λ * W := mul_le_mul_of_nonneg_right (C.wsum t ht) hW

/-- the same for a family of deviations with different deleted sets: the envelope is common to
all of them, so the squares can be summed before taking the maximum over time -/
theorem sum_sq_family_le (A : Finset ι) (D : ι → Finset ι) (hD : ∀ j, (D j).card ≤ 2) {t : ℕ}
    (ht : t ≤ T) (f : ι → ℕ → Θ) {G : ℝ} (hG : 0 ≤ G) (hf : ∀ e < t, ∑ j ∈ A, ‖f j e‖ ^ 2 ≤ G) :
    ∑ j ∈ A, ‖∑ e ∈ range t, F.η e • F.Φ (D j) (e + 1) t (f j e)‖ ^ 2 ≤ Λ ^ 2 * G := by
  have key : ∀ j, ‖∑ e ∈ range t, F.η e • F.Φ (D j) (e + 1) t (f j e)‖ ^ 2
      ≤ Λ * ∑ e ∈ range t, w t e * ‖f j e‖ ^ 2 := by
    intro j
    have h1 : ‖∑ e ∈ range t, F.η e • F.Φ (D j) (e + 1) t (f j e)‖ ≤ ∑ e ∈ range t, w t e * ‖f j e‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he =>
        C.norm_smul_Φ_le (hD j) ht (Finset.mem_range.1 he) (f j e))
    have h2 : (∑ e ∈ range t, w t e * ‖f j e‖) ^ 2
        ≤ (∑ e ∈ range t, w t e) * ∑ e ∈ range t, w t e * ‖f j e‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun e _ => C.w0 t e)
        (fun e _ => mul_nonneg (C.w0 t e) (sq_nonneg _)) (fun e _ => le_of_eq (by ring))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (C.wsum t ht)
      (Finset.sum_nonneg fun e _ => mul_nonneg (C.w0 t e) (sq_nonneg _))
  calc _ ≤ ∑ j ∈ A, Λ * ∑ e ∈ range t, w t e * ‖f j e‖ ^ 2 := Finset.sum_le_sum fun j _ => key j
    _ = Λ * ∑ e ∈ range t, w t e * ∑ j ∈ A, ‖f j e‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ Λ * ∑ e ∈ range t, w t e * G := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) C.Λ0.le
        exact mul_le_mul_of_nonneg_left (hf e (Finset.mem_range.1 he)) (C.w0 t e)
    _ = Λ * ((∑ e ∈ range t, w t e) * G) := by rw [Finset.sum_mul]
    _ ≤ Λ * (Λ * G) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (C.wsum t ht) hG) C.Λ0.le
    _ = Λ ^ 2 * G := by ring

end Ctl
end RunFam
end CVNet.StableTraining
