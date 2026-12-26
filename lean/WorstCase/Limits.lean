import WorstCase.TwoPoints
/-! # A lower limit and an upper limit: all cases

`limits_worst` needs the pair of limits to be a possible pair of readings. Here the largest target under a lower limit `v₁` at `x₁` and an upper
limit `v₂` at `x₂` is found for every pair of limits that some shares respect. It is always attained by two neighbouring orders and the jump.
Either both limits bind (`le_both`), or one of them does not matter and the answer is that of a single reading (`le_lower`, `le_upper`,
`le_upper_jump`), or neither matters and the answer is the cap (`le_neither`). `exists_optimal` finds the case. -/

namespace WorstCase

variable {q x₁ x₂ v₁ v₂ A B y : ℝ} {r : ℕ}

/-! ## Shares that respect the limits -/

theorem pair_mem_Limits (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ 1) (h₁ : v₁ ≤ A * x₁ ^ r + B * x₁ ^ (r + 1))
    (h₂ : A * x₂ ^ r + B * x₂ ^ (r + 1) ≤ v₂) : A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r) ∈ Limits q x₁ x₂ v₁ v₂ :=
  ⟨pair r A B, pair_nonneg hA hB r, ⟨_, hAB, hasSum_pair_total r A B⟩, ⟨_, h₁, hasSum_pair r A B fun s => x₁ ^ s⟩,
    ⟨_, h₂, hasSum_pair r A B fun s => x₂ ^ s⟩, by simpa using hasSum_pair r A B fun s => (s * q ^ (s - 1) : ℝ)⟩

/-! ## Upper bounds, one for each case -/

/-- Both limits bind. -/
theorem le_both (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hr : r * (x₂ - q) ≤ q) (h₁ : A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁)
    (h₂ : A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂) (hy : y ∈ Limits q x₁ x₂ v₁ v₂) : y ≤ A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r) := by
  obtain ⟨p, hp, -, ⟨w₁, hw₁, hp₁⟩, ⟨w₂, hw₂, hp₂⟩, hy⟩ := hy
  obtain ⟨l, m, hm, hl, hs, e₀, e₁⟩ :=
    exists_two_powers hq hqx hx ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)).trans hr)
  rw [← e₀, ← e₁]
  linear_combination target_le hp hs hp₁ hp₂ hy + mul_le_mul_of_nonpos_left hw₁ (hl hr) + mul_le_mul_of_nonneg_left hw₂ hm
    - l * h₁ - m * h₂

/-- Only the lower limit binds. The target grows from order `r` to order `r + 1`. -/
theorem le_lower (hq : 0 < q) (hqx : q < x₁) (hx₁ : x₁ < 1) (hr : r * (1 - q) ≤ q) (h₁ : A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁)
    (hAB : A + B = 1) (hy : y ∈ Limits q x₁ x₂ v₁ v₂) : y ≤ A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r) := by
  obtain ⟨p, hp, ⟨t, ht, hpt⟩, ⟨w₁, hw₁, hp₁⟩, -, hy⟩ := hy
  obtain ⟨l, m, hm, hl, hs, e₀, e₁⟩ :=
    exists_two_powers hq hqx hx₁ ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)).trans hr)
  have h3 := target_le hp hs hp₁ (by simpa using hpt) hy
  rw [one_pow, mul_one] at e₀ e₁
  rw [← e₀, ← e₁]
  linear_combination h3 + mul_le_mul_of_nonpos_left hw₁ (hl hr) + mul_le_mul_of_nonneg_left ht hm - l * h₁ - m * hAB

/-- Only the upper limit binds, and there is no jump. The target falls from order `r` to order `r + 1`. -/
theorem le_upper (hq : 0 < q) (hqx : q < x₂) (hx₂ : x₂ < 1) (hr : r * (x₂ - q) ≤ q) (hr' : q ≤ r * (1 - q))
    (h₂ : A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂) (hAB : A + B = 1) (hy : y ∈ Limits q x₁ x₂ v₁ v₂) :
    y ≤ A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r) := by
  obtain ⟨p, hp, ⟨t, ht, hpt⟩, -, ⟨w₂, hw₂, hp₂⟩, hy⟩ := hy
  obtain ⟨l, m, hm, -, hs, e₀, e₁⟩ := exists_two_powers hq hqx hx₂ hr
  have h3 := target_le hp hs hp₂ (by simpa using hpt) hy
  rw [one_pow, mul_one] at e₀ e₁
  have hφ := q_mul_target q r
  have hl : 0 ≤ l := by
    have h4 : 0 ≤ q ^ r * (r * (1 - q) - q) := mul_nonneg (by positivity) (by linarith)
    have h5 : l * (q * x₂ ^ r * (1 - x₂)) = q ^ r * (r * (1 - q) - q) := by linear_combination q * e₀ - q * e₁ + hφ
    have h6 : 0 < q * x₂ ^ r * (1 - x₂) := mul_pos (mul_pos hq (pow_pos (hq.trans hqx) r)) (by linarith)
    exact nonneg_of_mul_nonneg_left (h5 ▸ h4) h6
  rw [← e₀, ← e₁]
  linear_combination h3 + mul_le_mul_of_nonneg_left hw₂ hl + mul_le_mul_of_nonneg_left ht hm - l * h₂ - m * hAB

/-- Only the upper limit binds, and the rest is the jump. -/
theorem le_upper_jump (hq : 0 < q) (hqx : q < x₂) (hr₁ : (r - 1) * (x₂ - q) ≤ q) (hr₂ : q ≤ r * (x₂ - q)) (h₂ : A * x₂ ^ r = v₂)
    (hy : y ∈ Limits q x₁ x₂ v₁ v₂) : y ≤ A * (r * q ^ (r - 1)) := by
  obtain ⟨p, hp, -, -, ⟨w₂, hw₂, hp₂⟩, hy⟩ := hy
  have hx : 0 < x₂ := hq.trans hqx
  have h3 : y ≤ r * q ^ (r - 1) / x₂ ^ r * w₂ := hasSum_le (fun s => by
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hx s)).1 (target_ratio_le hq hqx hr₁ hr₂ s)) (hp s)
    linarith) hy (hp₂.mul_left _)
  have h4 := mul_le_mul_of_nonneg_left hw₂ (show 0 ≤ r * q ^ (r - 1) / x₂ ^ r by positivity)
  refine (h3.trans h4).trans_eq ?_
  rw [← h₂]; field_simp

/-- Neither limit binds. -/
theorem le_neither {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) (hy : y ∈ Limits q x₁ x₂ v₁ v₂) : y ≤ (K - 1) * q ^ (K - 2) := by
  obtain ⟨p, hp, ht, ⟨w₁, -, hp₁⟩, -, hy⟩ := hy
  exact one_le_cap hK hq ⟨p, hp, ht, hp₁, hy⟩

/-! ## Mixtures of possible readings are possible -/

theorem possible_pair (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ 1) :
    Possible x₁ x₂ (A * x₁ ^ r + B * x₁ ^ (r + 1)) (A * x₂ ^ r + B * x₂ ^ (r + 1)) :=
  ⟨pair r A B, pair_nonneg hA hB r, ⟨_, hAB, hasSum_pair_total r A B⟩, hasSum_pair r A B fun s => x₁ ^ s, hasSum_pair r A B fun s => x₂ ^ s⟩

theorem Possible.mix {a₁ a₂ u θ : ℝ} (h : Possible x₁ x₂ a₁ a₂) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    Possible x₁ x₂ (θ * a₁ + (1 - θ) * u) (θ * a₂ + (1 - θ) * u) := by
  obtain ⟨p, hp, ⟨t, ht, hpt⟩, hp₁, hp₂⟩ := h
  have e (x : ℝ) := (hasSum_pair 0 u 0 fun s => x ^ s).mul_left (1 - θ)
  simp only [pow_zero, mul_one, zero_mul, add_zero] at e
  refine ⟨fun s => θ * p s + (1 - θ) * pair 0 u 0 s, fun s => add_nonneg (mul_nonneg h₀ (hp s))
    (mul_nonneg (sub_nonneg.2 h₁) (pair_nonneg hu₀ le_rfl 0 s)), ⟨θ * t + (1 - θ) * (u + 0), ?_,
    (hpt.mul_left θ).add ((hasSum_pair_total 0 u 0).mul_left (1 - θ))⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left ht h₀, mul_le_mul_of_nonneg_left hu₁ (sub_nonneg.2 h₁)]
  · convert (hp₁.mul_left θ).add (e x₁) using 2; ring
  · convert (hp₂.mul_left θ).add (e x₂) using 2; ring

/-- If the readings `(c, v₂)` are possible, so are `(v₁, v₂)` for `v₁` between `c` and `v₂`: mix with the order `0`. -/
theorem Possible.raise {c : ℝ} (h : Possible x₁ x₂ c v₂) (hc : c < v₁) (hv : v₁ ≤ v₂) (h₀ : 0 ≤ v₂) (h₁ : v₂ ≤ 1) :
    Possible x₁ x₂ v₁ v₂ := by
  have hd : 0 < v₂ - c := by linarith
  have h := h.mix h₀ h₁ (div_nonneg (sub_nonneg.2 hv) hd.le) ((div_le_one hd).2 (by linarith))
  have e₁ : (v₂ - v₁) / (v₂ - c) * c + (1 - (v₂ - v₁) / (v₂ - c)) * v₂ = v₁ := by field_simp; ring
  have e₂ : (v₂ - v₁) / (v₂ - c) * v₂ + (1 - (v₂ - v₁) / (v₂ - c)) * v₂ = v₂ := by ring
  rwa [e₁, e₂] at h

/-- If the readings `(v₁, c)` are possible, so are `(v₁, v₂)` for `v₂` between `v₁` and `c`. -/
theorem Possible.lower {c : ℝ} (h : Possible x₁ x₂ v₁ c) (hv : v₁ ≤ v₂) (hc : v₂ < c) (h₀ : 0 ≤ v₁) (h₁ : v₁ ≤ 1) :
    Possible x₁ x₂ v₁ v₂ := by
  have hd : 0 < c - v₁ := by linarith
  have h := h.mix h₀ h₁ (div_nonneg (sub_nonneg.2 hv) hd.le) ((div_le_one hd).2 (by linarith))
  have e₁ : (v₂ - v₁) / (c - v₁) * v₁ + (1 - (v₂ - v₁) / (c - v₁)) * v₁ = v₁ := by ring
  have e₂ : (v₂ - v₁) / (c - v₁) * c + (1 - (v₂ - v₁) / (c - v₁)) * v₁ = v₂ := by field_simp; ring
  rwa [e₁, e₂] at h

/-! ## Finding the case -/

theorem exists_sector {ρ w : ℝ} (hw : 1 ≤ w) (h : w ≤ ρ ^ (r + 1)) : ∃ n ≤ r, ρ ^ n ≤ w ∧ w ≤ ρ ^ (n + 1) := by
  induction r with
  | zero => exact ⟨0, le_rfl, by simpa using hw, h⟩
  | succ r ih =>
    rcases le_total w (ρ ^ (r + 1)) with h' | h'
    · obtain ⟨n, hn, h1, h2⟩ := ih h'
      exact ⟨n, hn.trans r.le_succ, h1, h2⟩
    · exact ⟨r + 1, le_rfl, h', h⟩

/-- The orders up to `r + 1` keep the ratio of the readings below `(x₂ / x₁)^(r+1)`. -/
theorem pair_ratio (h₁ : 0 < x₁) (hx : x₁ < x₂) (hA : 0 ≤ A) :
    A * x₂ ^ r + B * x₂ ^ (r + 1) ≤ (A * x₁ ^ r + B * x₁ ^ (r + 1)) * (x₂ / x₁) ^ (r + 1) := by
  have e₁ : x₁ ^ (r + 1) * (x₂ / x₁) ^ (r + 1) = x₂ ^ (r + 1) := by rw [← mul_pow, mul_div_cancel₀ _ h₁.ne']
  have e₀ : x₁ ^ r * (x₂ / x₁) ^ (r + 1) = x₂ ^ r * (x₂ / x₁) := by rw [pow_succ, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ h₁.ne']
  have h2 : x₂ ^ r ≤ x₂ ^ r * (x₂ / x₁) := le_mul_of_one_le_right (pow_nonneg (h₁.trans hx).le r) ((one_le_div h₁).2 hx.le)
  calc A * x₂ ^ r + B * x₂ ^ (r + 1) ≤ A * (x₂ ^ r * (x₂ / x₁)) + B * x₂ ^ (r + 1) := by linarith [mul_le_mul_of_nonneg_left h2 hA]
    _ = _ := by rw [← e₀, ← e₁]; ring

/-- Possible readings whose ratio is at most `(x₂ / x₁)^(r+1)`, with `r (x₂ - q) ≤ q`, come from two neighbouring orders `n ≤ r`, `n + 1`. -/
theorem exists_both (hq₂ : q ≤ x₂) (h₁ : 0 < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁) (h : Possible x₁ x₂ v₁ v₂)
    (hr : r * (x₂ - q) ≤ q) (hw : v₂ ≤ v₁ * (x₂ / x₁) ^ (r + 1)) :
    ∃ (n : ℕ) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧ A * x₁ ^ n + B * x₁ ^ (n + 1) = v₁ ∧ A * x₂ ^ n + B * x₂ ^ (n + 1) = v₂ ∧
      n * (x₂ - q) ≤ q := by
  obtain ⟨n, hn, h2, h3⟩ := exists_sector (r := r) ((one_le_div hv₁).2 (h.le h₁ hx)) ((div_le_iff₀' hv₁).2 hw)
  exact ⟨n, _, _, low_nonneg h₁ hx hv₁ h3, high_nonneg h₁ hx hv₁ h2, low_add_high_le h₁ hx hx₂ n h, (low_high h₁ hx n).1, (low_high h₁ hx n).2,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (sub_nonneg.2 hq₂)).trans hr⟩

theorem exists_interpolation {x v : ℝ} (hx₀ : 0 < x) (hx : x < 1) (hlo : x ^ (r + 1) ≤ v) (hhi : v ≤ x ^ r) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A + B = 1 ∧ A * x ^ r + B * x ^ (r + 1) = v := by
  have hd : 0 < x ^ r - x ^ (r + 1) := sub_pos.2 (pow_lt_pow_right_of_lt_one₀ hx₀ hx r.lt_succ_self)
  exact ⟨(v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1)), (x ^ r - v) / (x ^ r - x ^ (r + 1)), div_nonneg (by linarith) hd.le,
    div_nonneg (by linarith) hd.le, by field_simp; ring, by field_simp; ring⟩

/-- `(r, A, B)` respects the limits and falls into one of the five cases in which it is optimal. -/
def Optimal (K : ℕ) (q x₁ x₂ v₁ v₂ : ℝ) (r : ℕ) (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧ v₁ ≤ A * x₁ ^ r + B * x₁ ^ (r + 1) ∧ A * x₂ ^ r + B * x₂ ^ (r + 1) ≤ v₂ ∧
    (A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁ ∧ A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂ ∧ r * (x₂ - q) ≤ q ∨
      A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁ ∧ A + B = 1 ∧ r + 2 ≤ K ∨
      A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂ ∧ A + B = 1 ∧ K ≤ r + 2 ∧ r * (x₂ - q) ≤ q ∨
      A * x₂ ^ r = v₂ ∧ B = 0 ∧ (r - 1) * (x₂ - q) ≤ q ∧ q ≤ r * (x₂ - q) ∨
      A = 0 ∧ B = 1 ∧ r + 2 = K)

/-- For `q = (K - 2) / (K - 1)`: `0 < q`, and `r (1 - q)` compares with `q` as `r` with `K - 2`. -/
theorem q_facts {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) : 0 < q ∧ q < 1 ∧ (K - 2) * (1 - q) = q := by
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hK₁ : (0 : ℝ) < K - 1 := by linarith
  exact ⟨by rw [hq]; exact div_pos (by linarith) hK₁, by rw [hq, div_lt_one hK₁]; linarith, by rw [hq]; field_simp; ring⟩

theorem Optimal.isGreatest {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1)
    (h : Optimal K q x₁ x₂ v₁ v₂ r A B) : IsGreatest (Limits q x₁ x₂ v₁ v₂) (A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r)) := by
  obtain ⟨hq₀, hq₁, hqK⟩ := q_facts hK hq
  obtain ⟨hA, hB, hAB, h₁, h₂, h⟩ := h
  refine ⟨pair_mem_Limits hA hB hAB h₁ h₂, fun y hy => ?_⟩
  rcases h with ⟨e₁, e₂, hr⟩ | ⟨e₁, e, hr⟩ | ⟨e₂, e, hr, hr'⟩ | ⟨e₂, rfl, hr₁, hr₂⟩ | ⟨rfl, rfl, hr⟩
  · exact le_both hq₀ hqx hx hr e₁ e₂ hy
  · have h3 : (r : ℝ) + 2 ≤ K := by exact_mod_cast hr
    exact le_lower hq₀ hqx (hx.trans hx₂) ((mul_le_mul_of_nonneg_right (by linarith) (sub_pos.2 hq₁).le).trans hqK.le) e₁ e hy
  · have h3 : (K : ℝ) ≤ r + 2 := by exact_mod_cast hr
    exact le_upper hq₀ (hqx.trans hx) hx₂ hr' (hqK.ge.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.2 hq₁).le)) e₂ e hy
  · rw [zero_mul, add_zero]
    exact le_upper_jump hq₀ (hqx.trans hx) hr₁ hr₂ e₂ hy
  · have h3 : (r : ℝ) + 2 = K := by exact_mod_cast hr
    refine (le_neither hK hq hy).trans_eq ?_
    rw [← hr, Nat.add_sub_cancel]; push_cast; ring

theorem exists_optimal {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1)
    (hv₁ : v₁ ≤ 1) (hv₂ : 0 ≤ v₂) (hv : v₁ ≤ v₂) : ∃ r A B, Optimal K q x₁ x₂ v₁ v₂ r A B := by
  obtain ⟨hq₀, hq₁, hqK⟩ := q_facts hK hq
  have h₁ : 0 < x₁ := hq₀.trans hqx
  have h₂ : 0 < x₂ := h₁.trans hx
  have both (r : ℕ) (hv₀ : 0 < v₁) (hp : Possible x₁ x₂ v₁ v₂) (hr : r * (x₂ - q) ≤ q) (hw : v₂ ≤ v₁ * (x₂ / x₁) ^ (r + 1)) :
      ∃ r A B, Optimal K q x₁ x₂ v₁ v₂ r A B := by
    obtain ⟨n, A, B, hA, hB, hAB, e₁, e₂, hn⟩ := exists_both (hqx.trans hx).le h₁ hx hx₂ hv₀ hp hr hw
    exact ⟨n, A, B, hA, hB, hAB, e₁.ge, e₂.le, Or.inl ⟨e₁, e₂, hn⟩⟩
  rcases le_or_gt (x₁ ^ (K - 1)) v₁ with h | h
  · -- The lower limit alone; if its solution breaks the upper limit, both bind.
    obtain ⟨r, hr, h3, h4⟩ := exists_between h hv₁ (by omega)
    obtain ⟨A, B, hA, hB, hAB, e₁⟩ := exists_interpolation h₁ (hx.trans hx₂) h3 h4
    rcases le_or_gt (A * x₂ ^ r + B * x₂ ^ (r + 1)) v₂ with h5 | h5
    · exact ⟨r, A, B, hA, hB, hAB.le, e₁.ge, h5, Or.inr (Or.inl ⟨e₁, hAB, by omega⟩)⟩
    · have hv₀ : 0 < v₁ := (pow_pos h₁ _).trans_le h
      have h6 : (r : ℝ) + 2 ≤ K := by exact_mod_cast (by omega : r + 2 ≤ K)
      have hp := possible_pair (x₁ := x₁) (x₂ := x₂) (r := r) hA hB hAB.le
      have h7 := pair_ratio (r := r) (B := B) h₁ hx hA
      rw [e₁] at hp h7
      refine both r hv₀ (hp.lower hv h5 hv₀.le hv₁) (le_trans ?_ hqK.le) (h5.le.trans h7)
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [r.cast_nonneg (α := ℝ)])
  rcases le_or_gt (x₂ ^ (K - 1)) v₂ with h' | h'
  · -- The order with the largest target respects both limits.
    have e : K - 2 + 1 = K - 1 := by omega
    refine ⟨K - 2, 0, 1, le_rfl, zero_le_one, by norm_num, ?_, ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)))⟩ <;>
      rw [e] <;> linarith
  -- The upper limit alone; if its solution breaks the lower limit, both bind.
  have hv₂' : v₂ ≤ 1 := h'.le.trans (pow_le_one₀ h₂.le hx₂.le)
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_order hq₀ (hqx.trans hx)
  rcases le_or_gt v₂ (x₂ ^ j) with h3 | h3
  · have hxj := pow_pos h₂ j
    have hA : 0 ≤ v₂ / x₂ ^ j := div_nonneg hv₂ hxj.le
    have hA₁ : v₂ / x₂ ^ j + 0 ≤ 1 := by rw [add_zero]; exact (div_le_one hxj).2 h3
    have e₂ : v₂ / x₂ ^ j * x₂ ^ j = v₂ := div_mul_cancel₀ _ hxj.ne'
    rcases le_or_gt v₁ (v₂ / x₂ ^ j * x₁ ^ j) with h4 | h4
    · exact ⟨j, _, 0, hA, le_rfl, hA₁, by linarith, by linarith, Or.inr (Or.inr (Or.inr (Or.inl ⟨e₂, rfl, hj₁, hj₂⟩)))⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hp := possible_pair (x₁ := x₁) (x₂ := x₂) (r := i + 1) hA le_rfl hA₁
      rw [zero_mul, add_zero, zero_mul, add_zero, e₂] at hp
      have h5 := pair_ratio (r := i) (A := 0) (B := v₂ / x₂ ^ (i + 1)) h₁ hx le_rfl
      rw [zero_mul, zero_add, zero_mul, zero_add, e₂] at h5
      push_cast at hj₁
      exact both i ((mul_nonneg hA (pow_pos h₁ _).le).trans_lt h4) (hp.raise h4 hv hv₂ hv₂') (by linarith)
        (h5.trans (mul_le_mul_of_nonneg_right h4.le (by positivity)))
  · obtain ⟨r, hr, h4, h5⟩ := exists_between h3.le hv₂' hj
    have hr' : r * (x₂ - q) ≤ q := mul_le_of_lt (hqx.trans hx) hj₁ hr
    have hrK : K ≤ r + 2 := by
      by_contra hc
      exact absurd (h4.trans_lt h') (not_lt.2 (pow_le_pow_of_le_one h₂.le hx₂.le (by omega)))
    obtain ⟨A, B, hA, hB, hAB, e₂⟩ := exists_interpolation h₂ hx₂ h4 h5
    rcases le_or_gt v₁ (A * x₁ ^ r + B * x₁ ^ (r + 1)) with h6 | h6
    · exact ⟨r, A, B, hA, hB, hAB.le, h6, e₂.le, Or.inr (Or.inr (Or.inl ⟨e₂, hAB, hrK, hr'⟩))⟩
    · have hp := possible_pair (x₁ := x₁) (x₂ := x₂) (r := r) hA hB hAB.le
      have h7 := pair_ratio (r := r) (B := B) h₁ hx hA
      rw [e₂] at hp h7
      exact both r ((by positivity : 0 ≤ A * x₁ ^ r + B * x₁ ^ (r + 1)).trans_lt h6) (hp.raise h6 hv hv₂ hv₂') hr'
        (h7.trans (mul_le_mul_of_nonneg_right h6.le (by positivity)))

/-- Some shares respect the limits exactly when `v₁ ≤ 1`, `0 ≤ v₂` and `v₁ ≤ v₂`. -/
theorem Limits_nonempty_iff {K : ℕ} (hK : 3 ≤ K) (hq : q = (K - 2) / (K - 1)) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) :
    (Limits q x₁ x₂ v₁ v₂).Nonempty ↔ v₁ ≤ 1 ∧ 0 ≤ v₂ ∧ v₁ ≤ v₂ := by
  have h₁ : 0 < x₁ := (q_facts hK hq).1.trans hqx
  constructor
  · rintro ⟨y, p, hp, ⟨t, ht, hpt⟩, ⟨w₁, hw₁, hp₁⟩, ⟨w₂, hw₂, hp₂⟩, -⟩
    have h3 : w₁ ≤ t := hasSum_le (fun s => mul_le_of_le_one_right (hp s) (pow_le_one₀ h₁.le (hx.trans hx₂).le)) hp₁ hpt
    have h4 : 0 ≤ w₂ := hp₂.nonneg fun s => mul_nonneg (hp s) (pow_nonneg (h₁.trans hx).le s)
    have h5 : w₁ ≤ w₂ := Possible.le h₁ hx ⟨p, hp, ⟨t, ht, hpt⟩, hp₁, hp₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h3, h4, h5⟩
    obtain ⟨r, A, B, h⟩ := exists_optimal hK hq hqx hx hx₂ h3 h4 h5
    exact ⟨_, (h.isGreatest hK hq hqx hx hx₂).1⟩

end WorstCase
