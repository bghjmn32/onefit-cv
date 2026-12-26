import OneFit.Base
/-! # Random groups with selection probabilities at most `h / b`

The sizes in `Wide` satisfy `EchoFit.Scale`, so the tail bound `EchoFit.BlkB.tail_upper` for the size of a random group applies: more
than `2h` points have probability at most `b⁻⁹`. The average over a random group is therefore at most the bound on the groups with at
most `2h` points plus a constant that pays for the rare larger groups. All constants are explicit and depend on the bound `A₀` of the
losses only, through `A₀²`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 d2)

namespace OneFit.BlkD

variable {b h m : ℕ} {ℓ A₀ : ℝ} {p : Fin b → ℝ} {Φ : Finset (Fin b) → Fin b → ℝ}

/-- The sizes satisfy `EchoFit.Scale` with the default tuning constants. The first parameter `2h² + 1` does not enter any constant
below. -/
theorem scale (W : Wide b h ℓ) : EchoFit.Scale (2 * h ^ 2 + 1) b h ℓ where
  pos := W.pos
  one_le := W.one_le
  log_le := W.log_le
  big := W.big
  range := Nat.le_add_left 1 _
  small_theta := by
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast W.pos
    show (h : ℝ) ^ 2 ≤ ((2 * h ^ 2 + 1 : ℕ) : ℝ) * ((9 / 10 : ℝ) ^ 2 * b)
    push_cast
    nlinarith [sq_nonneg (h : ℝ)]
  few_theta := by
    show 30 * (h : ℝ) ≤ (9 / 10 : ℝ) * b
    linarith [W.few, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

/-- There is at least one point in each fold. -/
theorem b_pos (W : Wide b h ℓ) : (0 : ℝ) < b := by exact_mod_cast W.pos

/-- The number of points in each fold is at least one. -/
theorem one_le_b (W : Wide b h ℓ) : (1 : ℝ) ≤ b := by exact_mod_cast W.pos

/-- The largest selection probability is at most `1/40`. -/
theorem ratio_le (W : Wide b h ℓ) : (h : ℝ) / b ≤ 1 / 40 := by
  rw [div_le_div_iff₀ (b_pos W) (by norm_num)]; linarith [W.few]

/-- The selection probabilities are at most one. -/
theorem le_one (W : Wide b h ℓ) (h1 : ∀ i, p i ≤ (h : ℝ) / b) (i : Fin b) : p i ≤ 1 :=
  (h1 i).trans ((ratio_le W).trans (by norm_num))

/-- The expected size of the random group is at most `h`. -/
theorem sum_le (W : Wide b h ℓ) (h1 : ∀ i, p i ≤ (h : ℝ) / b) : ∑ i, p i ≤ h := by
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (b_pos W).ne']

/-- **Average over a random group**: a bound `B` on the groups with at most `2h` points and a crude bound `Q b⁹` on all groups
give the bound `B + Q` for the average. -/
theorem Ex_le_of_small (W : Wide b h ℓ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ (h : ℝ) / b) {F : Finset (Fin b) → ℝ} {B Q : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hs : ∀ G : Finset (Fin b), G.card ≤ 2 * h → F G ≤ B) (hc : ∀ G, F G ≤ Q * (b : ℝ) ^ 9) :
    Ex p F ≤ B + Q := by
  have h2 : ∀ G : Finset (Fin b), F G ≤ B + (if 2 * h < G.card then 1 else 0) * (Q * (b : ℝ) ^ 9) := fun G => by
    by_cases hG : 2 * h < G.card
    · simp only [hG, ite_true, one_mul]; linarith [hc G]
    · simp only [hG, ite_false, zero_mul, add_zero]; exact hs G (not_lt.mp hG)
  refine (EchoFit.Ex_mono h0 (le_one W h1) h2).trans ?_
  rw [EchoFit.Ex_add, EchoFit.Ex_const, EchoFit.Ex_mul_const]
  have hb : (0 : ℝ) < (b : ℝ) ^ 9 := pow_pos (b_pos W) 9
  have h4 := mul_le_mul_of_nonneg_right (EchoFit.BlkB.tail_upper (scale W) h0 (le_one W h1) (sum_le W h1))
    (mul_nonneg hQ hb.le)
  have h5 : 1 / (b : ℝ) ^ 9 * (Q * (b : ℝ) ^ 9) = Q := by
    rw [mul_comm Q, ← mul_assoc, one_div_mul_cancel hb.ne', one_mul]
  linarith

/-! ### The first-order table without a restriction on the removed set -/

/-- Crude bound on one entry of the first-order table, valid after any set of points has been removed. -/
theorem d1_sq_le (T : Tame Φ A₀ ℓ m) (B : Finset (Fin b)) (j i : Fin b) : d1 Φ B j i ^ 2 ≤ 4 * A₀ ^ 2 := by
  have h1 := abs_le.mp (T.bdd B i)
  have h2 := abs_le.mp (T.bdd (insert j B) i)
  have h3 : |d1 Φ B j i| ≤ 2 * A₀ := by unfold d1; rw [abs_le]; constructor <;> linarith
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4; linarith

/-- Crude bound on the first-order table, valid after any set of points has been removed. -/
theorem first_crude (T : Tame Φ A₀ ℓ m) (B : Finset (Fin b)) (c : Fin b → ℝ) :
    ∑ i, (∑ r, c r * d1 Φ B r i) ^ 2 ≤ 4 * A₀ ^ 2 * (b : ℝ) ^ 2 * ∑ r, c r ^ 2 := by
  have h4 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i, (∑ r, c r * d1 Φ B r i) ^ 2 ≤ (∑ r, c r ^ 2) * (b * (4 * A₀ ^ 2)) := fun i => by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ h4)
    refine (Finset.sum_le_sum fun r _ => d1_sq_le T B r i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **First-order table in mean square** for a random group: the rare large groups cost only a constant. -/
theorem Ex_first (W : Wide b h ℓ) (T : Tame Φ A₀ ℓ (2 * h)) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ (h : ℝ) / b)
    (c : Fin b → ℝ) :
    Ex p (fun G => ∑ i, (∑ r, c r * d1 Φ G r i) ^ 2) ≤ (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, c r ^ 2 := by
  have h4 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 9 := pow_le_pow_right₀ (one_le_b W) (by norm_num)
  have h6 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ W.one_le
  have h7 : 0 ≤ 4 * A₀ ^ 2 * ∑ r, c r ^ 2 := by positivity
  refine (Ex_le_of_small W h0 h1 (B := ℓ ^ 2 * ∑ r, c r ^ 2) (Q := 4 * A₀ ^ 2 * ∑ r, c r ^ 2) (by positivity) h7
    (fun G hG => T.first G hG c) fun G => (first_crude T G c).trans ?_).trans ?_
  · calc _ = 4 * A₀ ^ 2 * (∑ r, c r ^ 2) * (b : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 h7
  · have h8 := le_mul_of_one_le_left h7 h6
    linarith [show (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, c r ^ 2
      = ℓ ^ 2 * ∑ r, c r ^ 2 + ℓ ^ 2 * (4 * A₀ ^ 2 * ∑ r, c r ^ 2) by ring]

end OneFit.BlkD
