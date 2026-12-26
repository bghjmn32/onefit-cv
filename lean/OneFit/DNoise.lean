import OneFit.DScale
/-! # The average over the fold varies little with the random group

Efron–Stein for the random group reduces the variance to the mean squared effect of one more deletion on the average over the fold.
The sum of these effects over the deleted points is bounded by the operator norm of the first-order table. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1)

namespace OneFit.BlkD

variable {b h m : ℕ} {ℓ A₀ : ℝ} {p : Fin b → ℝ} {Φ : Finset (Fin b) → Fin b → ℝ}

/-- Effects of one more deletion on the sum over the fold: the square sum is at most `ℓ² b` for the groups with at most `m`
points. -/
theorem rowsum_sq_le (T : Tame Φ A₀ ℓ m) (G : Finset (Fin b)) (hG : G.card ≤ m) :
    ∑ r, (∑ j, d1 Φ G r j) ^ 2 ≤ ℓ ^ 2 * b := by
  have h1 := EchoFit.transpose_le (M := fun (i j : Fin b) => d1 Φ G j i) (T.first G hG) (fun _ => 1)
  simpa using h1

/-- The same square sum without a restriction on the group. -/
theorem rowsum_sq_crude (T : Tame Φ A₀ ℓ m) (G : Finset (Fin b)) :
    ∑ r, (∑ j, d1 Φ G r j) ^ 2 ≤ 4 * A₀ ^ 2 * (b : ℝ) ^ 3 := by
  have h1 : ∀ r ∈ (univ : Finset (Fin b)), (∑ j, d1 Φ G r j) ^ 2 ≤ b * (b * (4 * A₀ ^ 2)) := fun r _ => by
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin b))) (f := fun j => d1 Φ G r j)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b))
    refine (Finset.sum_le_sum fun j _ => d1_sq_le T G r j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The square sum of the effects in mean over the random group. -/
theorem Ex_rowsum (W : Wide b h ℓ) (T : Tame Φ A₀ ℓ (2 * h)) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ (h : ℝ) / b) :
    Ex p (fun G => ∑ r, (∑ j, d1 Φ G r j) ^ 2) ≤ (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * b := by
  have hb := b_pos W
  have h6 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ W.one_le
  have h7 : 0 ≤ 4 * A₀ ^ 2 * (b : ℝ) := by positivity
  have h5 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 9 := pow_le_pow_right₀ (one_le_b W) (by norm_num)
  refine (Ex_le_of_small W h0 h1 (B := ℓ ^ 2 * b) (Q := 4 * A₀ ^ 2 * b) (by positivity) h7
    (fun G hG => rowsum_sq_le T G hG) fun G => (rowsum_sq_crude T G).trans ?_).trans ?_
  · calc _ = 4 * A₀ ^ 2 * (b : ℝ) * (b : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 h7
  · have h8 := le_mul_of_one_le_left h7 h6
    linarith [show (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * (b : ℝ) = ℓ ^ 2 * b + ℓ ^ 2 * (4 * A₀ ^ 2 * b) by ring]

end OneFit.BlkD

open OneFit.BlkD in
/-- **The average over the fold varies little with the random group**: its variance is at most `(1 + 4 A₀²) ℓ² h / b²`. -/
theorem OneFit.blockNoise (A₀ : ℝ) : OneFit.BlockNoise A₀ := by
  refine ⟨1 + 4 * A₀ ^ 2, by positivity, ?_⟩
  intro b h ℓ W Φ T p hp0 hp1
  have hb := b_pos W
  have hb' : (b : ℝ) ≠ 0 := hb.ne'
  have hr : 0 ≤ (h : ℝ) / b := by positivity
  refine (EchoFit.Ex_var_le hp0 (le_one W hp1) fun D => (∑ j, Φ D j) / b).trans ?_
  have e1 : ∀ (r : Fin b) (G : Finset (Fin b)), ((∑ j, Φ G j) / b - (∑ j, Φ (insert r G) j) / b) ^ 2
      = 1 / (b : ℝ) ^ 2 * (∑ j, d1 Φ G r j) ^ 2 := fun r G => by
    have : ∑ j, d1 Φ G r j = ∑ j, Φ G j - ∑ j, Φ (insert r G) j := by unfold d1; rw [Finset.sum_sub_distrib]
    rw [this, ← sub_div, div_pow]; ring
  have e2 : ∀ r, 0 ≤ Ex p (fun G => 1 / (b : ℝ) ^ 2 * (∑ j, d1 Φ G r j) ^ 2) := fun r =>
    EchoFit.Ex_nonneg hp0 (le_one W hp1) fun G => by positivity
  calc _ = ∑ r, p r * Ex p (fun G => 1 / (b : ℝ) ^ 2 * (∑ j, d1 Φ G r j) ^ 2) :=
        Finset.sum_congr rfl fun r _ => by rw [EchoFit.Ex_congr (e1 r)]
    _ ≤ ∑ r, (h : ℝ) / b * Ex p (fun G => 1 / (b : ℝ) ^ 2 * (∑ j, d1 Φ G r j) ^ 2) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hp1 r) (e2 r)
    _ = (h : ℝ) / b * (1 / (b : ℝ) ^ 2 * Ex p (fun G => ∑ r, (∑ j, d1 Φ G r j) ^ 2)) := by
        rw [EchoFit.Ex_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [EchoFit.Ex_const_mul]
    _ ≤ (h : ℝ) / b * (1 / (b : ℝ) ^ 2 * ((1 + 4 * A₀ ^ 2) * ℓ ^ 2 * b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ex_rowsum W T hp0 hp1) (by positivity)) hr
    _ = _ := by field_simp
