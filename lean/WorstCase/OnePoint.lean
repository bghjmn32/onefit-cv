import WorstCase.Crossing
/-! # One reading

Order `s` contributes `x^s` to the reading and `s q^(s-1)` to the target. When the reading is high, the largest target is attained by two
neighbouring orders (`one_two_orders`); when it is low, by one order and the jump (`one_one_order`). The order that is used in the second case
is the one with the largest ratio of target to reading (`target_ratio_le`). The two cases cover every reading in `[0, 1]` (`one_cases`). -/

namespace WorstCase

/-- The targets that shares with reading `v` at `x` can give. The shares may add up to less than one; the rest is the jump, which counts for
nothing in the reading and in the target. -/
def One (q x v : ℝ) : Set ℝ :=
  {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
    HasSum (fun s => p s * (s * q ^ (s - 1))) y}

variable {q x v : ℝ}

/-- A pair of shares gives its own target. -/
theorem pair_mem_One {r : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ 1) (hv : A * x ^ r + B * x ^ (r + 1) = v) :
    A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r) ∈ One q x v :=
  ⟨pair r A B, pair_nonneg hA hB r, ⟨_, hAB, hasSum_pair_total r A B⟩, hv ▸ hasSum_pair r A B fun s => x ^ s, by
    simpa using hasSum_pair r A B fun s => (s * q ^ (s - 1) : ℝ)⟩

theorem one_two_orders {r : ℕ} (hq : 0 < q) (hqx : q < x) (hx : x < 1)
    (hr : r * (x - q) ≤ q) (hlo : x ^ (r + 1) ≤ v) (hhi : v ≤ x ^ r) :
    IsGreatest (One q x v) ((v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1)) * (r * q ^ (r - 1))
      + (x ^ r - v) / (x ^ r - x ^ (r + 1)) * ((r + 1) * q ^ r)) := by
  have hx₀ : 0 < x := hq.trans hqx
  have hd : 0 < x ^ r - x ^ (r + 1) := sub_pos.2 (pow_lt_pow_right_of_lt_one₀ hx₀ hx r.lt_succ_self)
  have h1 : (v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1)) + (x ^ r - v) / (x ^ r - x ^ (r + 1)) = 1 := by field_simp; ring
  have h2 : (v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1)) * x ^ r + (x ^ r - v) / (x ^ r - x ^ (r + 1)) * x ^ (r + 1) = v := by
    field_simp; ring
  refine ⟨pair_mem_One (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) h1.le h2, ?_⟩
  rintro y ⟨p, hp, ⟨t, ht, hpt⟩, hpv, hy⟩
  obtain ⟨l, m, hm, -, hs, e₀, e₁⟩ := exists_two_powers hq hqx hx hr
  have h3 := target_le hp hs hpv (by simpa using hpt) hy
  have h4 := mul_le_mul_of_nonneg_left ht hm
  set A := (v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1))
  set B := (x ^ r - v) / (x ^ r - x ^ (r + 1))
  rw [one_pow, mul_one] at e₀ e₁
  rw [← e₀, ← e₁]
  linear_combination h3 + h4 - l * h2 - m * h1

/-- The ratio of target to reading grows up to the order `j` with `(j - 1)(x - q) ≤ q ≤ j (x - q)`, and falls from there. -/
theorem target_ratio_le {j : ℕ} (hq : 0 < q) (hqx : q < x) (hj₁ : (j - 1) * (x - q) ≤ q) (hj₂ : q ≤ j * (x - q)) (s : ℕ) :
    s * q ^ (s - 1) / x ^ s ≤ j * q ^ (j - 1) / x ^ j := by
  have hx₀ : 0 < x := hq.trans hqx
  have hd : 0 < x - q := sub_pos.2 hqx
  have step (n : ℕ) : (n + 1 : ℕ) * q ^ (n + 1 - 1) / x ^ (n + 1) - n * q ^ (n - 1) / x ^ n
      = q ^ n / (q * x ^ (n + 1)) * (q - n * (x - q)) := by
    have h := q_mul_target q n
    rw [Nat.add_sub_cancel]
    field_simp
    push_cast
    linear_combination (-x ^ (n + 1)) * h
  have up (n : ℕ) (hn : n < j) : n * q ^ (n - 1) / x ^ n ≤ (n + 1 : ℕ) * q ^ (n + 1 - 1) / x ^ (n + 1) := by
    refine sub_nonneg.1 ?_
    rw [step]
    have h1 : (n : ℝ) ≤ j - 1 := by rw [le_sub_iff_add_le]; exact_mod_cast hn
    exact mul_nonneg (by positivity) (sub_nonneg.2 ((mul_le_mul_of_nonneg_right h1 hd.le).trans hj₁))
  have down (n : ℕ) (hn : j ≤ n) : (n + 1 : ℕ) * q ^ (n + 1 - 1) / x ^ (n + 1) ≤ n * q ^ (n - 1) / x ^ n := by
    refine sub_nonpos.1 ?_
    rw [step]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.2 (hj₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hd.le)))
  rcases le_total s j with h | h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ n hn ih => exact (up n hn).trans ih
  · induction s, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (down n hn).trans ih

theorem one_one_order {j : ℕ} (hq : 0 < q) (hqx : q < x)
    (hj₁ : (j - 1) * (x - q) ≤ q) (hj₂ : q ≤ j * (x - q)) (hv₀ : 0 ≤ v) (hv : v ≤ x ^ j) :
    IsGreatest (One q x v) (v * (j * q ^ (j - 1)) / x ^ j) := by
  have hx₀ : 0 < x := hq.trans hqx
  have hxj : 0 < x ^ j := pow_pos hx₀ j
  constructor
  · have h := pair_mem_One (q := q) (x := x) (v := v) (r := j) (A := v / x ^ j) (B := 0) (by positivity) le_rfl
      (by rw [add_zero]; exact (div_le_one hxj).2 hv) (by field_simp; ring)
    convert h using 1; ring
  · rintro y ⟨p, hp, -, hpv, hy⟩
    refine (hasSum_le (fun s => ?_) hy (hpv.mul_left (j * q ^ (j - 1) / x ^ j))).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hx₀ s)).1 (target_ratio_le hq hqx hj₁ hj₂ s)) (hp s)).trans_eq ?_
    ring

/-- Some order `j ≥ 1` satisfies `(j - 1)(x - q) ≤ q ≤ j (x - q)`. -/
theorem exists_order (hq : 0 < q) (hqx : q < x) : ∃ j : ℕ, 1 ≤ j ∧ (j - 1) * (x - q) ≤ q ∧ q ≤ j * (x - q) := by
  have hd : 0 < x - q := sub_pos.2 hqx
  have h1 : 0 < q / (x - q) := div_pos hq hd
  refine ⟨⌈q / (x - q)⌉₊, Nat.one_le_ceil_iff.2 h1, ?_, (div_le_iff₀ hd).1 (Nat.le_ceil _)⟩
  exact (le_div_iff₀ hd).1 (by linarith [Nat.ceil_lt_add_one h1.le])

/-- Between the powers `x^0 = 1` and `x^j`, every reading lies between two neighbouring powers. -/
theorem exists_between {j : ℕ} (hlo : x ^ j ≤ v) (hhi : v ≤ 1) (hj : 1 ≤ j) : ∃ r < j, x ^ (r + 1) ≤ v ∧ v ≤ x ^ r := by
  classical
  have h : ∃ n, x ^ (n + 1) ≤ v := ⟨j - 1, by rwa [Nat.sub_add_cancel hj]⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h, ?_⟩
  · have := Nat.find_min' h (show x ^ (j - 1 + 1) ≤ v by rwa [Nat.sub_add_cancel hj])
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0, pow_zero]; exact hhi
    · have := Nat.find_min h (Nat.sub_lt h0 one_pos)
      rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at this
      exact (not_le.1 this).le

theorem mul_le_of_lt {j r : ℕ} (hqx : q < x) (hj : (j - 1) * (x - q) ≤ q) (hr : r < j) : r * (x - q) ≤ q := by
  have h1 : (r : ℝ) ≤ j - 1 := by rw [le_sub_iff_add_le]; exact_mod_cast hr
  exact (mul_le_mul_of_nonneg_right h1 (sub_pos.2 hqx).le).trans hj

theorem one_cases (hq : 0 < q) (hqx : q < x) (hv : v ≤ 1) :
    (∃ r : ℕ, r * (x - q) ≤ q ∧ x ^ (r + 1) ≤ v ∧ v ≤ x ^ r) ∨
      ∃ j : ℕ, 1 ≤ j ∧ (j - 1) * (x - q) ≤ q ∧ q ≤ j * (x - q) ∧ v ≤ x ^ j := by
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_order hq hqx
  rcases le_total v (x ^ j) with h | h
  · exact Or.inr ⟨j, hj, hj₁, hj₂, h⟩
  · obtain ⟨r, hr, h1, h2⟩ := exists_between h hv hj
    exact Or.inl ⟨r, mul_le_of_lt hqx hj₁ hr, h1, h2⟩

/-! ## Two bounds that do not depend on the case -/

/-- The chord through the orders `0` and `1`. -/
theorem one_le_chord (hq : 0 < q) (hqx : q < x) (hx : x < 1) {y : ℝ} (hy : y ∈ One q x v) : y ≤ (1 - v) / (1 - x) := by
  obtain ⟨p, hp, ⟨t, ht, hpt⟩, hpv, hy⟩ := hy
  obtain ⟨l, m, hm, -, hs, e₀, e₁⟩ := exists_two_powers (r := 0) hq hqx hx (by simpa using hq.le)
  have h3 := target_le hp hs hpv (by simpa using hpt) hy
  have h4 := mul_le_mul_of_nonneg_left ht hm
  simp only [pow_zero, mul_one, zero_add, pow_one, CharP.cast_eq_zero, zero_mul] at e₀ e₁
  have hd : 0 < 1 - x := sub_pos.2 hx
  rw [le_div_iff₀ hd]
  have e₂ : m * (1 - x) = 1 := by linear_combination e₁ - x * e₀
  have h5 : y ≤ m * (1 - v) := by linear_combination h3 + h4 + v * e₀
  calc y * (1 - x) ≤ m * (1 - v) * (1 - x) := mul_le_mul_of_nonneg_right h5 hd.le
    _ = 1 - v := by linear_combination (1 - v) * e₂

theorem one_chord (hq : 0 < q) (hqx : q < x) (hx : x < 1) (hlo : x ≤ v) (hhi : v ≤ 1) :
    IsGreatest (One q x v) ((1 - v) / (1 - x)) := by
  have h := one_two_orders (r := 0) (v := v) hq hqx hx (by simpa using hq.le) (by simpa using hlo) (by simpa using hhi)
  simpa using h

/-- With `q = (K - 2) / (K - 1)` no order has a larger target than the order `K - 1`. -/
theorem target_le_cap {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) (s : ℕ) :
    s * q ^ (s - 1) ≤ (K - 1) * q ^ (K - 2) := by
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (0 : ℝ) < K - 1 := by linarith
  have h2 : 1 - q = 1 / (K - 1) := by rw [hq]; field_simp; ring
  have h3 : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h := target_ratio_le (q := q) (x := 1) (j := K - 1) (by rw [hq]; exact div_pos (by linarith) h1)
    (by rw [hq, div_lt_one h1]; linarith) (by rw [h3, h2, hq]; refine le_of_eq ?_; ring)
    (by rw [h3, h2, hq, mul_one_div_cancel h1.ne', div_le_one h1]; linarith) s
  rw [one_pow, one_pow, div_one, div_one, h3, show K - 1 - 1 = K - 2 by omega] at h
  exact h

theorem one_le_cap {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) {y : ℝ} (hy : y ∈ One q x v) :
    y ≤ (K - 1) * q ^ (K - 2) := by
  obtain ⟨p, hp, ⟨t, ht, hpt⟩, -, hy⟩ := hy
  have h := hasSum_le (fun s => mul_le_mul_of_nonneg_left (target_le_cap hK hq s) (hp s)) hy (hpt.mul_right _)
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : 0 ≤ (K - 1) * q ^ (K - 2) :=
    mul_nonneg (by linarith) (pow_nonneg (by rw [hq]; exact div_nonneg (by linarith) (by linarith)) _)
  nlinarith

theorem one_cap {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) :
    IsGreatest (One q x (x ^ (K - 1))) ((K - 1) * q ^ (K - 2)) := by
  refine ⟨?_, fun y hy => one_le_cap hK hq hy⟩
  have h := pair_mem_One (q := q) (x := x) (v := x ^ (K - 1)) (r := K - 1) (A := 1) (B := 0) one_pos.le le_rfl (by simp) (by simp)
  rwa [one_mul, zero_mul, add_zero, Nat.cast_sub (by omega), Nat.cast_one, show K - 1 - 1 = K - 2 by omega] at h

end WorstCase
