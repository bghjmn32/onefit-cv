import EchoFit.DSize
/-! # The second extra fit: its variance

Efron–Stein bounds the variance by the mean of `Σ w_r v_r²`, where `v_r` is the change along `a` when `r` is removed as
well. The operator norm of the first-order table controls `Σ v_r²`, its entries control `max |v_r|`. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkD

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ A₀ : ℝ} {χ : Finset (Fin b) → Fin b → ℝ}

/-- Change of the losses along `a` when `r` is removed as well. -/
noncomputable def incr (χ : Finset (Fin b) → Fin b → ℝ) (a : Fin b → ℝ) (H : Finset (Fin b)) (r : Fin b) : ℝ :=
  ∑ j, a j * d1 χ H r j

omit [Tuning] in
/-- Efron–Stein for the scaled response along `a`. -/
theorem var_le (χ : Finset (Fin b) → Fin b → ℝ) (a w : Fin b → ℝ) {c : ℝ} (hc : 0 < c) (h0 : ∀ r, 0 ≤ c * w r)
    (h1 : ∀ r, c * w r ≤ 1) :
    Ex (fun r => c * w r) (fun H => ((∑ j, a j * (χ ∅ j - χ H j)) / c
        - Ex (fun r => c * w r) (fun H' => ∑ j, a j * (χ ∅ j - χ H' j)) / c) ^ 2)
      ≤ 1 / c * Ex (fun r => c * w r) (fun H => ∑ r, w r * incr χ a H r ^ 2) := by
  set F : Finset (Fin b) → ℝ := fun H => ∑ j, a j * (χ ∅ j - χ H j) with hF
  have e1 : ∀ H, (F H / c - Ex (fun r => c * w r) F / c) ^ 2 = (F H - Ex (fun r => c * w r) F) ^ 2 / c ^ 2 := fun H => by
    rw [← sub_div, div_pow]
  have e2 : ∀ H r, (F H - F (insert r H)) ^ 2 = incr χ a H r ^ 2 := fun H r => by
    have : F H - F (insert r H) = - incr χ a H r := by
      simp only [hF, incr, d1]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, neg_sq]
  have h2 := Ex_var_le h0 h1 F
  simp only [e2] at h2
  have h3 : ∑ r, c * w r * Ex (fun r => c * w r) (fun H => incr χ a H r ^ 2)
      = c * Ex (fun r => c * w r) (fun H => ∑ r, w r * incr χ a H r ^ 2) := by
    rw [Ex_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Ex_const_mul]; ring
  rw [h3] at h2
  rw [Ex_congr e1, Ex_div_const, div_le_iff₀ (pow_pos hc 2)]
  refine h2.trans (le_of_eq ?_)
  field_simp

/-! ### The increments for one removed group -/

omit [Tuning] in
/-- Their squared norm, from the operator norm of the first-order table. -/
theorem sum_incr_sq_le {m : ℕ} (hT : Tame χ A₀ ℓ m) {H : Finset (Fin b)} (hH : H.card ≤ m) (a : Fin b → ℝ) :
    ∑ r, incr χ a H r ^ 2 ≤ ℓ ^ 2 * ∑ j, a j ^ 2 :=
  transpose_le (M := fun i j => d1 χ H j i) (hT.first H hH) a

omit [Tuning] in
/-- Each of them, from the entries of the first-order table. -/
theorem abs_incr_le {m : ℕ} (hT : Tame χ A₀ ℓ m) {H : Finset (Fin b)} (hH : H.card ≤ m) (a : Fin b → ℝ) (r : Fin b) :
    |incr χ a H r| ≤ (∑ j, |a j|) * (ℓ / √(b : ℝ)) := by
  unfold incr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT.entry H hH r j) (abs_nonneg _)

omit [Tuning] in
/-- Each of them, for any removed group. -/
theorem abs_incr_le_bdd {m : ℕ} (hT : Tame χ A₀ ℓ m) (H : Finset (Fin b)) (a : Fin b → ℝ) (r : Fin b) :
    |incr χ a H r| ≤ (∑ j, |a j|) * (2 * A₀) := by
  unfold incr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := hT.bdd H j
  have h2 := hT.bdd (insert r H) j
  unfold d1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- While at most `2h` points have been removed. -/
theorem small_bound (S : Scale A₁ b h ℓ) (hT : Tame χ A₀ ℓ (2 * h)) {H : Finset (Fin b)} (hH : H.card ≤ 2 * h)
    {a w ζ : Fin b → ℝ} {D : ℝ} (hD : 0 ≤ D) (hw : ∀ r, w r ≤ D * √((h : ℝ) / b) + |ζ r|)
    (ha : ∑ j, a j ^ 2 ≤ 3 * h) (ha1 : ∑ j, |a j| ≤ 3 * h) :
    ∑ r, w r * incr χ a H r ^ 2
      ≤ 3 * D * ℓ ^ 2 * h * √((h : ℝ) / b) + 6 * ℓ ^ 2 * h * √((h : ℝ) / b) * √(∑ r, ζ r ^ 2) := by
  have hs := ratio_sqrt_pos S
  have hℓ := S.ℓ_pos
  have hsb : 0 < √(b : ℝ) := Real.sqrt_pos.mpr S.b_pos
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : ∑ r, incr χ a H r ^ 2 ≤ 3 * ℓ ^ 2 * h :=
    (sum_incr_sq_le hT hH a).trans ((mul_le_mul_of_nonneg_left ha (sq_nonneg ℓ)).trans (le_of_eq (by ring)))
  have h2 : ∀ r, |incr χ a H r| ≤ 3 * h * (ℓ / √(b : ℝ)) := fun r =>
    (abs_incr_le hT hH a r).trans (mul_le_mul_of_nonneg_right ha1 (by positivity))
  have h3 : ∑ r, |ζ r| * |incr χ a H r| ≤ √(∑ r, ζ r ^ 2) * (2 * ℓ * √(h : ℝ)) := by
    have hz : 0 ≤ ∑ r, ζ r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun r => |ζ r|) (fun r => |incr χ a H r|)
    simp only [sq_abs] at h4
    refine h4.trans ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hz, Real.sq_sqrt h0]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hz
    nlinarith [mul_nonneg (sq_nonneg ℓ) h0]
  have h5 : ∀ r ∈ (univ : Finset (Fin b)), w r * incr χ a H r ^ 2
      ≤ D * √((h : ℝ) / b) * incr χ a H r ^ 2 + 3 * h * (ℓ / √(b : ℝ)) * (|ζ r| * |incr χ a H r|) := fun r _ => by
    have h6 := mul_le_mul_of_nonneg_right (hw r) (sq_nonneg (incr χ a H r))
    have h7 : |ζ r| * incr χ a H r ^ 2 ≤ 3 * h * (ℓ / √(b : ℝ)) * (|ζ r| * |incr χ a H r|) := by
      calc |ζ r| * incr χ a H r ^ 2 = |incr χ a H r| * (|ζ r| * |incr χ a H r|) := by rw [← sq_abs (incr χ a H r)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h2 r) (by positivity)
    linarith [add_mul (D * √((h : ℝ) / b)) |ζ r| (incr χ a H r ^ 2)]
  refine (Finset.sum_le_sum h5).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))
  · refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    rw [← ratio_sqrt_mul S]
    field_simp
    ring

omit [Tuning] in
/-- For any removed group. -/
theorem large_bound {m : ℕ} (hT : Tame χ A₀ ℓ m) (H : Finset (Fin b)) {a w : Fin b → ℝ} (hw0 : ∀ r, 0 ≤ w r)
    (ha1 : ∑ j, |a j| ≤ 3 * h) : ∑ r, w r * incr χ a H r ^ 2 ≤ 36 * A₀ ^ 2 * (h : ℝ) ^ 2 * ∑ r, w r := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hA : 0 ≤ A₀ := (abs_nonneg _).trans (hT.bdd ∅ r)
  have h1 : |incr χ a H r| ≤ 3 * h * (2 * A₀) :=
    (abs_incr_le_bdd hT H a r).trans (mul_le_mul_of_nonneg_right ha1 (by positivity))
  have h2 : incr χ a H r ^ 2 ≤ 36 * A₀ ^ 2 * (h : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq (by ring))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (hw0 r)

/-- The mean of `Σ w_r v_r²`; groups with more than `2h` points have probability at most `b^{-9}`. -/
theorem mean_incr_le (hB : BlockTail A₁) (S : Scale A₁ b h ℓ) (hT : Tame χ A₀ ℓ (2 * h)) {p : Fin b → ℝ} (hp0 : ∀ r, 0 ≤ p r)
    (hp1 : ∀ r, p r ≤ 1) (hps : ∑ r, p r ≤ h) {a w ζ : Fin b → ℝ} {D : ℝ} (hD : 0 ≤ D) (hw0 : ∀ r, 0 ≤ w r)
    (hw : ∀ r, w r ≤ D * √((h : ℝ) / b) + |ζ r|) (ha : ∑ j, a j ^ 2 ≤ 3 * h) (ha1 : ∑ j, |a j| ≤ 3 * h) :
    Ex p (fun H => ∑ r, w r * incr χ a H r ^ 2)
      ≤ 3 * D * ℓ ^ 2 * h * √((h : ℝ) / b) + 6 * ℓ ^ 2 * h * √((h : ℝ) / b) * √(∑ r, ζ r ^ 2)
        + 36 * A₀ ^ 2 * (h : ℝ) ^ 2 * (∑ r, w r) * (1 / (b : ℝ) ^ 9) := by
  have hB0 : 0 ≤ 36 * A₀ ^ 2 * (h : ℝ) ^ 2 * ∑ r, w r := by
    have := Finset.sum_nonneg fun r (_ : r ∈ (univ : Finset (Fin b))) => hw0 r
    positivity
  have hs := ratio_sqrt_pos S
  have hsm : 0 ≤ 3 * D * ℓ ^ 2 * h * √((h : ℝ) / b) + 6 * ℓ ^ 2 * h * √((h : ℝ) / b) * √(∑ r, ζ r ^ 2) := by positivity
  have h1 : ∀ H : Finset (Fin b), ∑ r, w r * incr χ a H r ^ 2
      ≤ (3 * D * ℓ ^ 2 * h * √((h : ℝ) / b) + 6 * ℓ ^ 2 * h * √((h : ℝ) / b) * √(∑ r, ζ r ^ 2))
        + 36 * A₀ ^ 2 * (h : ℝ) ^ 2 * (∑ r, w r) * (if 2 * h < H.card then 1 else 0) := fun H => by
    by_cases hH : 2 * h < H.card
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hH), mul_one]
      exact (large_bound hT H hw0 ha1).trans (le_add_of_nonneg_left hsm)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hH), mul_zero, add_zero]
      exact small_bound S hT (not_lt.mp hH) hD hw ha ha1
  refine (Ex_mono hp0 hp1 h1).trans ?_
  rw [Ex_add, Ex_const, Ex_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hB b h ℓ S).1 p hp0 hp1 hps) hB0)

/-- **Second half.** The variance of the second fit, with `R = W ℓ` and `D = W ℓ²`. -/
theorem var_bound (hB : BlockTail A₁) (S : Scale A₁ b h ℓ) (hT : Tame χ A₀ ℓ (2 * h)) {W : ℝ} (hW : 1 ≤ W) {a w ζ : Fin b → ℝ}
    {c : ℝ} (hc : 0 < c) (hc2 : 1 / c ≤ 3 * (W * ℓ) / √((h : ℝ) / b)) (hw0 : ∀ r, 0 ≤ w r) (hp1 : ∀ r, c * w r ≤ 1)
    (hps : ∑ r, c * w r ≤ h) (hw2 : ∑ r, w r ^ 2 ≤ (W * ℓ) ^ 2 * h)
    (hw : ∀ r, w r ≤ W * ℓ ^ 2 * √((h : ℝ) / b) + |ζ r|) (ha : ∑ j, a j ^ 2 ≤ 3 * h) (ha1 : ∑ j, |a j| ≤ 3 * h) :
    Ex (fun r => c * w r) (fun H => ((∑ j, a j * (χ ∅ j - χ H j)) / c
        - Ex (fun r => c * w r) (fun H' => ∑ j, a j * (χ ∅ j - χ H' j)) / c) ^ 2)
      ≤ (18 * W ^ 2 + 108 * W ^ 2 * A₀ ^ 2) * ℓ ^ 8 * (h + h * √(∑ r, ζ r ^ 2)) := by
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hs := ratio_sqrt_pos S
  have hℓ := S.ℓ_pos
  have hℓ1 := S.one_le
  have hb := S.b_pos
  have hh := S.h_pos
  have hz : 0 ≤ √(∑ r, ζ r ^ 2) := Real.sqrt_nonneg _
  have hp0 : ∀ r, 0 ≤ c * w r := fun r => mul_nonneg hc.le (hw0 r)
  have hE0 : 0 ≤ Ex (fun r => c * w r) (fun H => ∑ r, w r * incr χ a H r ^ 2) :=
    Ex_nonneg hp0 hp1 fun H => Finset.sum_nonneg fun r _ => mul_nonneg (hw0 r) (sq_nonneg _)
  have h1 := mean_incr_le hB S hT hp0 hp1 hps (by positivity : 0 ≤ W * ℓ ^ 2) hw0 hw ha ha1
  have h2 : ∑ r, w r ≤ √(b : ℝ) * (W * ℓ * √(h : ℝ)) := sum_le_of_sq (by positivity) hw2
  refine (var_le χ a w hc hp0 hp1).trans ?_
  -- the three parts, each after division by `c`
  have p1 : 3 * (W * ℓ) / √((h : ℝ) / b) * (3 * (W * ℓ ^ 2) * ℓ ^ 2 * h * √((h : ℝ) / b)) = 9 * W ^ 2 * ℓ ^ 5 * h := by
    field_simp; ring
  have p2 : 3 * (W * ℓ) / √((h : ℝ) / b) * (6 * ℓ ^ 2 * h * √((h : ℝ) / b) * √(∑ r, ζ r ^ 2))
      = 18 * W * ℓ ^ 3 * (h * √(∑ r, ζ r ^ 2)) := by
    field_simp; ring
  have p3 : 3 * (W * ℓ) / √((h : ℝ) / b) * (36 * A₀ ^ 2 * (h : ℝ) ^ 2 * (√(b : ℝ) * (W * ℓ * √(h : ℝ))) * (1 / (b : ℝ) ^ 9))
      = 108 * W ^ 2 * A₀ ^ 2 * ℓ ^ 2 * ((h : ℝ) ^ 2 / (b : ℝ) ^ 8) := by
    have e : √(b : ℝ) * √(h : ℝ) = √((h : ℝ) / b) * b := by
      rw [← ratio_sqrt_mul S]
      calc _ = √((h : ℝ) / b) * (√(b : ℝ) * √(b : ℝ)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hb.le]
    calc _ = 108 * W ^ 2 * A₀ ^ 2 * ℓ ^ 2 * (h : ℝ) ^ 2 * (√(b : ℝ) * √(h : ℝ)) / (√((h : ℝ) / b) * (b : ℝ) ^ 9) := by
          field_simp; ring
      _ = _ := by rw [e]; field_simp
  have p4 : (h : ℝ) ^ 2 / (b : ℝ) ^ 8 ≤ h := by
    have hb1 : (1 : ℝ) ≤ b := by linarith [S.b_ge]
    have h3 : (b : ℝ) ≤ (b : ℝ) ^ 8 := le_self_pow₀ hb1 (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have h4 : (1 : ℝ) ≤ h := by linarith [S.h_ge]
    have h5 : (h : ℝ) ^ 2 ≤ (b : ℝ) ^ 8 :=
      (pow_le_pow_left₀ hh.le (by linarith [S.few] : (h : ℝ) ≤ b) 2).trans (pow_le_pow_right₀ hb1 (by norm_num))
    calc (h : ℝ) ^ 2 ≤ 1 * (b : ℝ) ^ 8 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  have q1 : ℓ ^ 5 ≤ ℓ ^ 8 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have q2 : ℓ ^ 3 ≤ ℓ ^ 8 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have q3 : ℓ ^ 2 ≤ ℓ ^ 8 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have q4 : W ≤ W ^ 2 := le_self_pow₀ hW (by norm_num)
  calc _ ≤ 3 * (W * ℓ) / √((h : ℝ) / b) * (3 * (W * ℓ ^ 2) * ℓ ^ 2 * h * √((h : ℝ) / b)
          + 6 * ℓ ^ 2 * h * √((h : ℝ) / b) * √(∑ r, ζ r ^ 2)
          + 36 * A₀ ^ 2 * (h : ℝ) ^ 2 * (√(b : ℝ) * (W * ℓ * √(h : ℝ))) * (1 / (b : ℝ) ^ 9)) := by
        refine mul_le_mul hc2 (h1.trans ?_) hE0 (by positivity)
        gcongr
    _ = 9 * W ^ 2 * ℓ ^ 5 * h + 18 * W * ℓ ^ 3 * (h * √(∑ r, ζ r ^ 2))
          + 108 * W ^ 2 * A₀ ^ 2 * ℓ ^ 2 * ((h : ℝ) ^ 2 / (b : ℝ) ^ 8) := by rw [mul_add, mul_add, p1, p2, p3]
    _ ≤ 9 * W ^ 2 * ℓ ^ 8 * h + 18 * W ^ 2 * ℓ ^ 8 * (h * √(∑ r, ζ r ^ 2)) + 108 * W ^ 2 * A₀ ^ 2 * ℓ ^ 8 * h := by gcongr
    _ ≤ (18 * W ^ 2 + 108 * W ^ 2 * A₀ ^ 2) * ℓ ^ 8 * (h + h * √(∑ r, ζ r ^ 2)) := by
        have r1 : 0 ≤ 9 * W ^ 2 * ℓ ^ 8 * h := by positivity
        have r2 : 0 ≤ 108 * W ^ 2 * A₀ ^ 2 * ℓ ^ 8 * (h * √(∑ r, ζ r ^ 2)) := by positivity
        linarith

end EchoFit.BlkD
