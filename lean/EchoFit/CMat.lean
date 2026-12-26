import EchoFit.Facts
/-! # Two matrices applied to the centred indicators

Row and column bounds, the two linear statistics, their change when one point is added, their second moments, and the
removal of the small error `ζ`. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkC

variable [Tuning] {A₁ : ℕ}

/-- The two matrices of `BlockFirst` with their bounds. -/
structure Mats (b : ℕ) (ℓ : ℝ) (X Y : Fin b → Fin b → ℝ) : Prop where
  Xe : ∀ r j, |X r j| ≤ 2 * ℓ / √(b : ℝ)
  Ye : ∀ j r, |Y j r| ≤ ℓ / √(b : ℝ)
  Xc : ∀ c : Fin b → ℝ, ∑ r, (∑ j, c j * X r j) ^ 2 ≤ ℓ ^ 2 * ∑ j, c j ^ 2
  Yc : ∀ c : Fin b → ℝ, ∑ j, (∑ r, c r * Y j r) ^ 2 ≤ ℓ ^ 2 * ∑ r, c r ^ 2

omit [Tuning] in
theorem col_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {M : ι → κ → ℝ} {L : ℝ}
    (h : ∀ c : κ → ℝ, ∑ i, (∑ j, c j * M i j) ^ 2 ≤ L ^ 2 * ∑ j, c j ^ 2) (j : κ) : ∑ i, M i j ^ 2 ≤ L ^ 2 := by
  have h1 := h fun k => if k = j then 1 else 0
  simpa using h1

/-- Linear statistic `Σ_j X r j a_j`. -/
noncomputable def SS {b : ℕ} (X : Fin b → Fin b → ℝ) (t : ℝ) (G : Finset (Fin b)) (r : Fin b) : ℝ :=
  ∑ j, X r j * dev t G j

/-- Linear statistic `Σ_j a_j Y j r`. -/
noncomputable def vv {b : ℕ} (Y : Fin b → Fin b → ℝ) (t : ℝ) (G : Finset (Fin b)) (r : Fin b) : ℝ :=
  ∑ j, dev t G j * Y j r

/-- Squared norm of the vector of centred indicators. -/
noncomputable def aa {b : ℕ} (t : ℝ) (G : Finset (Fin b)) : ℝ := ∑ j, dev t G j ^ 2

omit [Tuning] in
theorem dev_insert {ι : Type*} [DecidableEq ι] (t : ℝ) {G : Finset ι} {j : ι} (hj : j ∉ G) (i : ι) :
    dev t (insert j G) i = dev t G i + if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp only [dev, Finset.mem_insert_self, hj, ite_true, ite_false]; ring
  · simp [dev, h]

section Ins
variable {b : ℕ} (X Y : Fin b → Fin b → ℝ) (t : ℝ) {G : Finset (Fin b)} {j : Fin b}

omit [Tuning] in
theorem SS_insert (hj : j ∉ G) (r : Fin b) : SS X t (insert j G) r = SS X t G r + X r j := by
  unfold SS
  simp only [dev_insert t hj, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

omit [Tuning] in
theorem vv_insert (hj : j ∉ G) (r : Fin b) : vv Y t (insert j G) r = vv Y t G r + Y j r := by
  unfold vv
  simp only [dev_insert t hj, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end Ins

namespace Mats
variable {b : ℕ} {ℓ : ℝ} {X Y : Fin b → Fin b → ℝ} (M : Mats b ℓ X Y)
include M

omit [Tuning] in
theorem XcT (d : Fin b → ℝ) : ∑ j, (∑ r, d r * X r j) ^ 2 ≤ ℓ ^ 2 * ∑ r, d r ^ 2 := transpose_le M.Xc d
omit [Tuning] in
theorem YcT (d : Fin b → ℝ) : ∑ r, (∑ j, d j * Y j r) ^ 2 ≤ ℓ ^ 2 * ∑ j, d j ^ 2 := transpose_le M.Yc d

omit [Tuning] in
theorem colX (j : Fin b) : ∑ r, X r j ^ 2 ≤ ℓ ^ 2 := col_le M.Xc j
omit [Tuning] in
theorem rowX (r : Fin b) : ∑ j, X r j ^ 2 ≤ ℓ ^ 2 := col_le (M := fun j r => X r j) M.XcT r
omit [Tuning] in
theorem rowY (j : Fin b) : ∑ r, Y j r ^ 2 ≤ ℓ ^ 2 := col_le (M := fun r j => Y j r) M.YcT j

omit [Tuning] in
theorem sum_abs_mul_le (j : Fin b) : ∑ r, |X r j| * |Y j r| ≤ ℓ ^ 2 := by
  have h1 : ∀ r ∈ (univ : Finset (Fin b)), |X r j| * |Y j r| ≤ X r j ^ 2 / 2 + Y j r ^ 2 / 2 := fun r _ => by
    nlinarith [sq_nonneg (|X r j| - |Y j r|), sq_abs (X r j), sq_abs (Y j r)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  linarith [M.colX j, M.rowY j]

omit [Tuning] in
theorem sum_SS_sq (t : ℝ) (G : Finset (Fin b)) : ∑ r, SS X t G r ^ 2 ≤ ℓ ^ 2 * aa t G := by
  refine (le_of_eq ?_).trans (M.Xc (dev t G))
  exact Finset.sum_congr rfl fun r _ => by unfold SS; simp only [mul_comm]

omit [Tuning] in
theorem sum_vv_sq (t : ℝ) (G : Finset (Fin b)) : ∑ r, vv Y t G r ^ 2 ≤ ℓ ^ 2 * aa t G := M.YcT (dev t G)

end Mats

/-! ### Second moments -/

section Sizes
variable {b h : ℕ} {ℓ : ℝ} (S : Scale A₁ b h ℓ)
include S

theorem Ex_aa : Ex (fun _ : Fin b => (h : ℝ) / b) (aa ((h : ℝ) / b)) = h * (1 - (h : ℝ) / b) := by
  have h1 := Ex_sum_sq_dev (ι := Fin b) ((h : ℝ) / b)
  rw [Fintype.card_fin] at h1
  refine h1.trans ?_
  have := S.b_pos.ne'
  field_simp

theorem Ex_aa_le : Ex (fun _ : Fin b => (h : ℝ) / b) (aa ((h : ℝ) / b)) ≤ h := by
  rw [Ex_aa S]; nlinarith [S.ratio_nonneg, S.h_pos]

theorem ratio_mul_b : (h : ℝ) / b * b = h := div_mul_cancel₀ _ S.b_pos.ne'

theorem half_le : (h : ℝ) / 2 ≤ h * (1 - (h : ℝ) / b) := by nlinarith [S.ratio_le, S.h_pos]

theorem sqrt_h_pos : 0 < √(h : ℝ) := Real.sqrt_pos.mpr S.h_pos

/-- Division by the size of the group. -/
theorem div_size_le {A B : ℝ} (hB : 0 ≤ B) (hA : A ≤ B * √(h : ℝ)) : A / (h * (1 - (h : ℝ) / b)) ≤ 2 * B / √(h : ℝ) := by
  have h1 := half_le S
  have h2 := S.h_pos
  have h3 := sqrt_h_pos S
  have h4 : √(h : ℝ) ^ 2 = h := Real.sq_sqrt h2.le
  rw [div_le_div_iff₀ (by linarith) h3]
  calc A * √(h : ℝ) ≤ B * √(h : ℝ) * √(h : ℝ) := mul_le_mul_of_nonneg_right hA h3.le
    _ = 2 * B * (h / 2) := by linear_combination B * h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The small error `ζ` changes a sum `Σ_r f(S_r) v_r` with a `1`-Lipschitz `f` by `ℓ² √h` in mean. -/
theorem zeta_le {X Y : Fin b → Fin b → ℝ} (M : Mats b ℓ X Y) {f : ℝ → ℝ} (hf : ∀ u v, |f u - f v| ≤ |u - v|) {Z : ℝ}
    {ζ : Finset (Fin b) → Fin b → ℝ}
    (hζ : Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => ∑ r, ζ G r ^ 2) ≤ Z * ℓ ^ 2 * (h : ℝ) ^ 2 / b) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => |(∑ r, f (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
      - ∑ r, f (SS X ((h : ℝ) / b) G r) * vv Y ((h : ℝ) / b) G r|) ≤ (A₁ * |Z| + 1) * ℓ ^ 2 * √(h : ℝ) := by
  set t := (h : ℝ) / b with ht
  set s := √(h : ℝ) with hs
  have hs0 : 0 < s := sqrt_h_pos S
  have hs2 : s ^ 2 = h := Real.sq_sqrt S.h_pos.le
  have h0 : ∀ _ : Fin b, 0 ≤ t := fun _ => S.ratio_nonneg
  have h1 : ∀ _ : Fin b, t ≤ 1 := fun _ => S.ratio_le_one
  have h2 : ∀ G, |(∑ r, f (SS X t G r + ζ G r) * vv Y t G r) - ∑ r, f (SS X t G r) * vv Y t G r|
      ≤ s * (∑ r, ζ G r ^ 2) + ℓ ^ 2 / s * aa t G := by
    intro G
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∀ r ∈ (univ : Finset (Fin b)), |f (SS X t G r + ζ G r) * vv Y t G r - f (SS X t G r) * vv Y t G r|
        ≤ s * ζ G r ^ 2 + 1 / s * vv Y t G r ^ 2 := by
      intro r _
      have h4 := hf (SS X t G r + ζ G r) (SS X t G r)
      rw [add_sub_cancel_left] at h4
      rw [← sub_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)).trans ?_
      have h5 : 0 ≤ (s * |ζ G r| - |vv Y t G r|) ^ 2 := sq_nonneg _
      have h6 : s * ζ G r ^ 2 + 1 / s * vv Y t G r ^ 2 = (s ^ 2 * ζ G r ^ 2 + vv Y t G r ^ 2) / s := by field_simp
      rw [h6, le_div_iff₀ hs0]
      have h7 : 0 ≤ |ζ G r| * |vv Y t G r| * s := by positivity
      nlinarith [sq_abs (ζ G r), sq_abs (vv Y t G r)]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    calc _ ≤ 1 / s * (ℓ ^ 2 * aa t G) := mul_le_mul_of_nonneg_left (M.sum_vv_sq t G) (by positivity)
      _ = _ := by ring
  refine (Ex_mono h0 h1 h2).trans ?_
  rw [Ex_add, Ex_const_mul, Ex_const_mul]
  have h3 := Ex_aa_le S
  have h4 : Z * ℓ ^ 2 * (h : ℝ) ^ 2 / b ≤ A₁ * |Z| * ℓ ^ 2 := by
    rw [div_le_iff₀ S.b_pos]
    calc Z * ℓ ^ 2 * (h : ℝ) ^ 2 ≤ |Z| * ℓ ^ 2 * (h : ℝ) ^ 2 := by gcongr; exact le_abs_self Z
      _ ≤ |Z| * ℓ ^ 2 * (A₁ * b) := mul_le_mul_of_nonneg_left S.small (by positivity)
      _ = _ := by ring
  calc _ ≤ s * (A₁ * |Z| * ℓ ^ 2) + ℓ ^ 2 / s * h := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hζ.trans h4) hs0.le) (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = _ := by rw [← hs2]; field_simp

end Sizes

end EchoFit.BlkC
