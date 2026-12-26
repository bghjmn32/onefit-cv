import EchoFit.Facts
/-! # The centred response and its change when one more point is removed -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkE

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {A₀ ℓ : ℝ} {φ : Finset (Fin b) → Fin b → ℝ}

omit [Tuning] in
/-- Centring does not increase the sum of squares. -/
theorem sum_sub_mean_sq_le (hb : 0 < b) (x : Fin b → ℝ) : ∑ r, (x r - (∑ s, x s) / b) ^ 2 ≤ ∑ r, x r ^ 2 := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  set m : ℝ := (∑ s, x s) / b with hm
  have h1 : ∑ s, x s = b * m := by rw [hm]; field_simp
  have e : ∑ r, (x r - m) ^ 2 = ∑ r, x r ^ 2 - 2 * m * ∑ r, x r + b * m ^ 2 := by
    have e1 : ∀ r, (x r - m) ^ 2 = x r ^ 2 - 2 * m * x r + m ^ 2 := fun r => by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e, h1]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg m)]

omit [Tuning] in
theorem abs_sub_mean_le (hb : 0 < b) {x : Fin b → ℝ} {M : ℝ} (hx : ∀ r, |x r| ≤ M) (r : Fin b) :
    |x r - (∑ s, x s) / b| ≤ 2 * M := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : |(∑ s, x s) / b| ≤ M := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hb']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => hx s).trans (le_of_eq ?_))
    simp [mul_comm]
  have h2 := abs_sub (x r) ((∑ s, x s) / b)
  linarith [hx r]

omit [Tuning] in
/-- One row of the first-order table has norm at most `ℓ`. -/
theorem sum_d1_sq_le {m : ℕ} (hφ : Tame φ A₀ ℓ m) {G : Finset (Fin b)} (hG : G.card ≤ m) (v : Fin b) :
    ∑ r, d1 φ G v r ^ 2 ≤ ℓ ^ 2 := by
  have h1 := hφ.first G hG fun j => if j = v then 1 else 0
  simpa using h1

omit [Tuning] in
theorem resp_insert_sub (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) (v r : Fin b) :
    resp φ (insert v G) r - resp φ G r = d1 φ G v r - (∑ s, d1 φ G v s) / b := by
  unfold resp d1
  simp only [Finset.sum_sub_distrib]; ring

omit [Tuning] in
/-- One more point moves the centred response by at most `ℓ` in norm. -/
theorem resp_step_sq_le (hb : 0 < b) {m : ℕ} (hφ : Tame φ A₀ ℓ m) {G : Finset (Fin b)} (hG : G.card ≤ m) (v : Fin b) :
    ∑ r, (resp φ (insert v G) r - resp φ G r) ^ 2 ≤ ℓ ^ 2 := by
  simp only [resp_insert_sub]
  exact (sum_sub_mean_sq_le hb _).trans (sum_d1_sq_le hφ hG v)

omit [Tuning] in
theorem resp_step_le (hb : 0 < b) {m : ℕ} (hφ : Tame φ A₀ ℓ m) {G : Finset (Fin b)} (hG : G.card ≤ m) (v r : Fin b) :
    |resp φ (insert v G) r - resp φ G r| ≤ 2 * (ℓ / √(b : ℝ)) := by
  rw [resp_insert_sub]
  exact abs_sub_mean_le hb (fun s => hφ.entry G hG v s) r

/-- Size of the centred response. -/
theorem resp_sq_le (hV : BlockMove) (S : Scale A₁ b h ℓ) (hφ : Tame φ A₀ ℓ (2 * h)) {G : Finset (Fin b)}
    (hG : G.card ≤ 2 * h) : ∑ r, resp φ G r ^ 2 ≤ 8 * ℓ ^ 2 * h := by
  have h1 := hV b (2 * h) A₀ ℓ S.ℓ_pos.le φ hφ G hG
  have h2 : (G.card : ℝ) ≤ 2 * h := by exact_mod_cast hG
  refine (sum_sub_mean_sq_le S.pos fun r => φ ∅ r - φ G r).trans (h1.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * ℓ ^ 2)]

end EchoFit.BlkE
