import Mathlib
/-! # Two neighbouring zeros and a growing difference

If `G r = G (r + 1) = 0` and, for some `a > 0`, the difference `G (s + 1) - a G s` does not decrease in `s`, then `G` is nowhere negative
(`nonneg_of_two_zeros`). Applied to two exponentials minus a line, this gives the dual certificate behind every closed form in this folder:
a combination `l a^s + m b^s` that lies above `s q^(s-1)` at every order `s` and meets it at `r` and `r + 1` (`exists_two_powers`). The rest of
the file adds up such bounds over shares (`target_le`) and computes the sums of a pair of shares (`hasSum_pair`). -/

namespace WorstCase

/-- Two neighbouring zeros and a difference `G (s + 1) - a G s` that does not decrease force `G ≥ 0`. -/
theorem nonneg_of_two_zeros {G : ℕ → ℝ} {a : ℝ} (ha : 0 < a) {r : ℕ} (h₀ : G r = 0) (h₁ : G (r + 1) = 0)
    (hW : Monotone fun s => G (s + 1) - a * G s) (s : ℕ) : 0 ≤ G s := by
  have hr : G (r + 1) - a * G r = 0 := by rw [h₀, h₁]; ring
  rcases le_total r s with h | h
  · induction s, h using Nat.le_induction with
    | base => exact h₀.ge
    | succ n hn ih =>
      have h2 : G (r + 1) - a * G r ≤ G (n + 1) - a * G n := hW hn
      have h3 := mul_nonneg ha.le ih
      linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h h₁
    induction k generalizing s with
    | zero => exact h₀.ge
    | succ k ih =>
      have e : s + 1 + k = s + (k + 1) := by ring
      have h1 : 0 ≤ G (s + 1) := ih (s + 1) (by rw [e]; exact h₀) (by rw [e]; exact hr)
      have h2 : G (s + 1) - a * G s ≤ G (s + (k + 1) + 1) - a * G (s + (k + 1)) := hW (Nat.le_add_right s (k + 1))
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a * G s) ha

/-- Two exponentials whose sum meets the line `s` at `r` and `r + 1` lie above the line at every integer. The sign of the coefficient of the
slower one does not matter. -/
theorem le_two_exponentials {a c A C : ℝ} (ha : 1 ≤ a) (hac : a ≤ c) (hC : 0 ≤ C) {r : ℕ}
    (h₀ : A * a ^ r + C * c ^ r = r) (h₁ : A * a ^ (r + 1) + C * c ^ (r + 1) = r + 1) (s : ℕ) :
    s ≤ A * a ^ s + C * c ^ s := by
  have key := nonneg_of_two_zeros (G := fun s : ℕ => A * a ^ s + C * c ^ s - s) (a := a) (r := r) (by linarith)
    (by simp only [h₀, sub_self]) (by simp only [h₁]; push_cast; ring) (fun m n hmn => ?_) s
  · exact sub_nonneg.1 key
  · have e (k : ℕ) : A * a ^ (k + 1) + C * c ^ (k + 1) - ((k + 1 : ℕ) : ℝ) - a * (A * a ^ k + C * c ^ k - k)
        = C * (c - a) * c ^ k + (a - 1) * k - 1 := by push_cast; ring
    beta_reduce
    rw [e, e]
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ha.trans hac) hmn) (mul_nonneg hC (sub_nonneg.2 hac))
    have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hmn) (sub_nonneg.2 ha)
    linarith

/-- The target of order `s`, times `q`. At `s = 0` both sides vanish. -/
theorem q_mul_target (q : ℝ) (s : ℕ) : q * (s * q ^ (s - 1)) = s * q ^ s := by
  cases s with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring

/-- **The dual certificate.** For `q < a < b` and `r (a - q) ≤ q` there are `l` and `m ≥ 0` such that `l a^s + m b^s` is at least `s q^(s-1)`
at every order `s`, with equality at `r` and `r + 1`. If moreover `r (b - q) ≤ q`, then `l ≤ 0`. -/
theorem exists_two_powers {q a b : ℝ} (hq : 0 < q) (hqa : q < a) (hab : a < b) {r : ℕ} (hr : r * (a - q) ≤ q) :
    ∃ l m : ℝ, 0 ≤ m ∧ (r * (b - q) ≤ q → l ≤ 0) ∧ (∀ s : ℕ, s * q ^ (s - 1) ≤ l * a ^ s + m * b ^ s) ∧
      l * a ^ r + m * b ^ r = r * q ^ (r - 1) ∧ l * a ^ (r + 1) + m * b ^ (r + 1) = (r + 1) * q ^ r := by
  have ha : 0 < a := hq.trans hqa
  have hb : 0 < b := ha.trans hab
  have hd : 0 < b - a := sub_pos.2 hab
  have hφ := q_mul_target q r
  set P : ℝ := r * q ^ (r - 1)
  have hP (c : ℝ) : q * ((r + 1) * q ^ r - c * P) = q ^ r * (q - r * (c - q)) := by linear_combination (-c) * hφ
  have hm : 0 ≤ (r + 1) * q ^ r - a * P :=
    nonneg_of_mul_nonneg_right (by rw [hP]; exact mul_nonneg (by positivity) (sub_nonneg.2 hr)) hq
  have e₀ : (b * P - (r + 1) * q ^ r) / (a ^ r * (b - a)) * a ^ r + ((r + 1) * q ^ r - a * P) / (b ^ r * (b - a)) * b ^ r = P := by
    field_simp; ring
  have e₁ : (b * P - (r + 1) * q ^ r) / (a ^ r * (b - a)) * a ^ (r + 1) + ((r + 1) * q ^ r - a * P) / (b ^ r * (b - a)) * b ^ (r + 1)
      = (r + 1) * q ^ r := by
    field_simp; ring
  refine ⟨_, _, div_nonneg hm (by positivity), fun h => ?_, fun s => ?_, e₀, e₁⟩
  · have h1 : 0 ≤ (r + 1) * q ^ r - b * P :=
      nonneg_of_mul_nonneg_right (by rw [hP]; exact mul_nonneg (by positivity) (sub_nonneg.2 h)) hq
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · set l := (b * P - (r + 1) * q ^ r) / (a ^ r * (b - a))
    set m := ((r + 1) * q ^ r - a * P) / (b ^ r * (b - a))
    have hq' (k : ℕ) (u : ℝ) : (u / q) ^ k * q ^ k = u ^ k := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    have hk (k : ℕ) : (q * l * (a / q) ^ k + q * m * (b / q) ^ k) * q ^ k = q * (l * a ^ k + m * b ^ k) := by
      rw [← hq' k a, ← hq' k b]; ring
    have hqk (k : ℕ) : q ^ k ≠ 0 := by positivity
    have key := le_two_exponentials (a := a / q) (c := b / q) (A := q * l) (C := q * m) (r := r)
      ((one_le_div hq).2 hqa.le) (div_le_div_of_nonneg_right hab.le hq.le) (mul_nonneg hq.le (div_nonneg hm (by positivity)))
      (mul_right_cancel₀ (hqk r) (by rw [hk, e₀, hφ]))
      (mul_right_cancel₀ (hqk (r + 1)) (by rw [hk, e₁]; ring)) s
    have h2 := mul_le_mul_of_nonneg_right key (pow_nonneg hq.le s)
    rw [hk, ← q_mul_target] at h2
    exact le_of_mul_le_mul_left h2 hq

/-- Adding up a bound that holds at every order. -/
theorem target_le {p f : ℕ → ℝ} {a b l m v w y : ℝ} (hp : ∀ s, 0 ≤ p s) (hf : ∀ s, f s ≤ l * a ^ s + m * b ^ s)
    (hv : HasSum (fun s => p s * a ^ s) v) (hw : HasSum (fun s => p s * b ^ s) w) (hy : HasSum (fun s => p s * f s) y) :
    y ≤ l * v + m * w :=
  hasSum_le (fun s => (mul_le_mul_of_nonneg_left (hf s) (hp s)).trans_eq (by ring)) hy ((hv.mul_left l).add (hw.mul_left m))

/-- Shares that put `A` on order `r` and `B` on order `r + 1`; the rest is the jump. -/
def pair (r : ℕ) (A B : ℝ) (s : ℕ) : ℝ := if s = r then A else if s = r + 1 then B else 0

theorem pair_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (r s : ℕ) : 0 ≤ pair r A B s := by
  unfold pair; split_ifs <;> first | assumption | exact le_rfl

theorem hasSum_pair (r : ℕ) (A B : ℝ) (f : ℕ → ℝ) : HasSum (fun s => pair r A B s * f s) (A * f r + B * f (r + 1)) := by
  have h : HasSum (fun s => pair r A B s * f s) (∑ s ∈ {r, r + 1}, pair r A B s * f s) :=
    hasSum_sum_of_ne_finset_zero fun s hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp [pair, hs.1, hs.2]
  rw [Finset.sum_pair (Nat.lt_succ_self r).ne] at h
  simpa [pair] using h

theorem hasSum_pair_total (r : ℕ) (A B : ℝ) : HasSum (pair r A B) (A + B) := by
  simpa using hasSum_pair r A B fun _ => 1

end WorstCase
