import EchoFit.CMat
/-! # The product form reads the trace form

`Q = Σ_r S_r v_r` is a quadratic form in the centred indicators. Its mean is `t (1-t)` times the trace form, and its
variance is at most `9 h ℓ⁴`. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkC

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ : ℝ} {X Y : Fin b → Fin b → ℝ}

omit [Tuning] in
/-- Efron–Stein with a pointwise bound on the sum of the squared changes. -/
theorem var_le_of_sum {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (F : Finset (Fin b) → ℝ) {H : Finset (Fin b) → ℝ}
    (hH : ∀ G, ∑ j, (F G - F (insert j G)) ^ 2 ≤ H G) :
    Ex (fun _ : Fin b => t) (fun G => (F G - Ex (fun _ : Fin b => t) F) ^ 2) ≤ t * Ex (fun _ : Fin b => t) H := by
  refine (Ex_var_le (fun _ => h0) (fun _ => h1) F).trans ?_
  rw [← Finset.mul_sum, ← Ex_sum]
  exact mul_le_mul_of_nonneg_left (Ex_mono (fun _ => h0) (fun _ => h1) hH) h0

/-- The quadratic statistic. -/
noncomputable def QQ (X Y : Fin b → Fin b → ℝ) (t : ℝ) (G : Finset (Fin b)) : ℝ := ∑ r, SS X t G r * vv Y t G r

omit [Tuning] in
theorem QQ_mean (X Y : Fin b → Fin b → ℝ) (t : ℝ) :
    Ex (fun _ : Fin b => t) (QQ X Y t) = t * (1 - t) * ∑ r, ∑ j, Y j r * X r j := by
  have e : ∀ G, QQ X Y t G = ∑ r, ∑ i, ∑ j, X r i * Y j r * (dev t G i * dev t G j) := fun G => by
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold SS vv
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Ex_congr e]
  simp only [Ex_sum, Ex_const_mul, Ex_dev_mul_dev, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Tuning] in
/-- Sum over the points of the squared changes of `Q`. -/
theorem QQ_change (M : Mats b ℓ X Y) (t : ℝ) (G : Finset (Fin b)) :
    ∑ j, (QQ X Y t G - QQ X Y t (insert j G)) ^ 2 ≤ 6 * ℓ ^ 4 * aa t G + 3 * ℓ ^ 4 * b := by
  have h1 : ∀ j ∈ (univ : Finset (Fin b)), (QQ X Y t G - QQ X Y t (insert j G)) ^ 2
      ≤ 3 * (∑ r, vv Y t G r * X r j) ^ 2 + 3 * (∑ r, SS X t G r * Y j r) ^ 2 + 3 * ℓ ^ 4 := by
    intro j _
    by_cases hj : j ∈ G
    · rw [Finset.insert_eq_of_mem hj, sub_self, zero_pow two_ne_zero]; positivity
    · have e : QQ X Y t G - QQ X Y t (insert j G)
          = -((∑ r, vv Y t G r * X r j) + (∑ r, SS X t G r * Y j r) + ∑ r, X r j * Y j r) := by
        unfold QQ
        simp only [SS_insert X t hj, vv_insert Y t hj]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      have h2 : |∑ r, X r j * Y j r| ≤ ℓ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((le_of_eq ?_).trans (M.sum_abs_mul_le j))
        exact Finset.sum_congr rfl fun r _ => abs_mul _ _
      have h3 : (∑ r, X r j * Y j r) ^ 2 ≤ ℓ ^ 4 := by
        calc _ = |∑ r, X r j * Y j r| ^ 2 := (sq_abs _).symm
          _ ≤ (ℓ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = _ := by ring
      rw [e]
      set a := ∑ r, vv Y t G r * X r j
      set c := ∑ r, SS X t G r * Y j r
      set d := ∑ r, X r j * Y j r
      nlinarith [sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (c - d)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 := (M.XcT (vv Y t G)).trans (mul_le_mul_of_nonneg_left (M.sum_vv_sq t G) (sq_nonneg ℓ))
  have h5 := (M.Yc (SS X t G)).trans (mul_le_mul_of_nonneg_left (M.sum_SS_sq t G) (sq_nonneg ℓ))
  nlinarith [h4, h5]

theorem QQ_var (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => (QQ X Y ((h : ℝ) / b) G
      - Ex (fun _ : Fin b => (h : ℝ) / b) (QQ X Y ((h : ℝ) / b))) ^ 2) ≤ 9 * h * ℓ ^ 4 := by
  refine (var_le_of_sum S.ratio_nonneg S.ratio_le_one _ (QQ_change M _)).trans ?_
  rw [Ex_add, Ex_const_mul, Ex_const]
  have h1 := Ex_aa_le S
  have h2 := ratio_mul_b S
  have h3 := S.ratio_nonneg
  have h4 : 0 ≤ ℓ ^ 4 := by positivity
  calc _ ≤ (h : ℝ) / b * (6 * ℓ ^ 4 * h + 3 * ℓ ^ 4 * b) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) le_rfl) h3
    _ = 6 * ((h : ℝ) / b) * (h * ℓ ^ 4) + 3 * ℓ ^ 4 * ((h : ℝ) / b * b) := by ring
    _ ≤ 6 * 1 * (h * ℓ ^ 4) + 3 * ℓ ^ 4 * h := by
        rw [h2]
        have h5 : 0 ≤ (h : ℝ) * ℓ ^ 4 := by have := S.h_pos; positivity
        have h6 := S.ratio_le_one
        nlinarith
    _ = _ := by ring

theorem QQ_abs (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => |QQ X Y ((h : ℝ) / b) G
      - Ex (fun _ : Fin b => (h : ℝ) / b) (QQ X Y ((h : ℝ) / b))|) ≤ 3 * ℓ ^ 2 * √(h : ℝ) := by
  refine (Ex_abs_le_sqrt (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) _).trans ?_
  refine (Real.sqrt_le_sqrt (QQ_var S M)).trans (le_of_eq ?_)
  have h1 : (9 : ℝ) * h * ℓ ^ 4 = (3 * ℓ ^ 2) ^ 2 * h := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **The product form reads the trace form**, the first statement of `BlockFirst`. -/
theorem first_part (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) {Z : ℝ} {ζ : Finset (Fin b) → Fin b → ℝ}
    (hζ : Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => ∑ r, ζ G r ^ 2) ≤ Z * ℓ ^ 2 * (h : ℝ) ^ 2 / b) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G =>
        |(∑ r, (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
            / ((h : ℝ) * (1 - (h : ℝ) / b)) - (∑ r, ∑ j, Y j r * X r j) / b|)
      ≤ 2 * ((A₁ * |Z| + 4) * ℓ ^ 2) / √(h : ℝ) := by
  have hN : 0 < (h : ℝ) * (1 - (h : ℝ) / b) := by linarith [half_le S, S.h_pos]
  have e : ∀ G, |(∑ r, (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
        / ((h : ℝ) * (1 - (h : ℝ) / b)) - (∑ r, ∑ j, Y j r * X r j) / b|
      = |(∑ r, (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
          - Ex (fun _ : Fin b => (h : ℝ) / b) (QQ X Y ((h : ℝ) / b))| / ((h : ℝ) * (1 - (h : ℝ) / b)) := by
    intro G
    rw [QQ_mean, eq_div_iff hN.ne']
    conv_lhs => rw [← abs_of_pos hN]
    rw [← abs_mul, abs_of_pos hN, sub_mul, div_mul_cancel₀ _ hN.ne']
    congr 1; ring
  rw [Ex_congr e, Ex_div_const]
  refine div_size_le S (by positivity) ?_
  have h1 := zeta_le S M (f := fun u => u) (fun u v => le_rfl) hζ
  have h2 := QQ_abs S M
  have h3 : ∀ G, |(∑ r, (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
          - Ex (fun _ : Fin b => (h : ℝ) / b) (QQ X Y ((h : ℝ) / b))|
      ≤ |(∑ r, (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
          - ∑ r, SS X ((h : ℝ) / b) G r * vv Y ((h : ℝ) / b) G r|
        + |QQ X Y ((h : ℝ) / b) G - Ex (fun _ : Fin b => (h : ℝ) / b) (QQ X Y ((h : ℝ) / b))| := fun G => abs_sub_le _ _ _
  refine (Ex_mono (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) h3).trans ?_
  rw [Ex_add]
  calc _ ≤ (A₁ * |Z| + 1) * ℓ ^ 2 * √(h : ℝ) + 3 * ℓ ^ 2 * √(h : ℝ) := add_le_add h1 h2
    _ = _ := by ring

end EchoFit.BlkC
