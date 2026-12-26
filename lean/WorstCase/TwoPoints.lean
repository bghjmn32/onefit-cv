import WorstCase.OnePoint
/-! # Two readings

With readings `v₁` and `v₂` at `x₁ < x₂`, the largest target is attained by two neighbouring orders `r`, `r + 1` and the jump, where `r` is read
off from the ratio `v₂ / v₁` (`two_worst`). The upper bound is `exists_two_powers` at `a = x₁`, `b = x₂`. That the two shares do not add up to
more than one is where the readings have to be possible (`possible_iff`). If only a lower limit at `x₁` and an upper limit at `x₂` are known, the
same value is an upper bound (`limits_le`), and it is attained when the pair of limits is itself a possible pair of readings (`limits_worst`). -/

namespace WorstCase

variable {q x₁ x₂ v₁ v₂ : ℝ} {r : ℕ}

/-- Some shares give the readings `v₁` at `x₁` and `v₂` at `x₂`. -/
def Possible (x₁ x₂ v₁ v₂ : ℝ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂

/-- The targets that shares with readings `v₁` at `x₁` and `v₂` at `x₂` can give. -/
def Two (q x₁ x₂ v₁ v₂ : ℝ) : Set ℝ :=
  {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
    HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂ ∧ HasSum (fun s => p s * (s * q ^ (s - 1))) y}

/-- The targets that shares with a reading of at least `v₁` at `x₁` and of at most `v₂` at `x₂` can give. -/
def Limits (q x₁ x₂ v₁ v₂ : ℝ) : Set ℝ :=
  {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
    (∃ w₁, v₁ ≤ w₁ ∧ HasSum (fun s => p s * x₁ ^ s) w₁) ∧ (∃ w₂, w₂ ≤ v₂ ∧ HasSum (fun s => p s * x₂ ^ s) w₂) ∧
    HasSum (fun s => p s * (s * q ^ (s - 1))) y}

theorem Two_subset_Limits : Two q x₁ x₂ v₁ v₂ ⊆ Limits q x₁ x₂ v₁ v₂ :=
  fun _ ⟨p, hp, ht, h1, h2, hy⟩ => ⟨p, hp, ht, ⟨v₁, le_rfl, h1⟩, ⟨v₂, le_rfl, h2⟩, hy⟩

/-- The share of order `r`. -/
noncomputable def low (x₁ x₂ v₁ v₂ : ℝ) (r : ℕ) : ℝ := (v₁ * x₂ ^ (r + 1) - v₂ * x₁ ^ (r + 1)) / ((x₁ * x₂) ^ r * (x₂ - x₁))

/-- The share of order `r + 1`. -/
noncomputable def high (x₁ x₂ v₁ v₂ : ℝ) (r : ℕ) : ℝ := (v₂ * x₁ ^ r - v₁ * x₂ ^ r) / ((x₁ * x₂) ^ r * (x₂ - x₁))

/-- The two shares give the two readings. -/
theorem low_high (h₁ : 0 < x₁) (hx : x₁ < x₂) (r : ℕ) :
    low x₁ x₂ v₁ v₂ r * x₁ ^ r + high x₁ x₂ v₁ v₂ r * x₁ ^ (r + 1) = v₁ ∧
      low x₁ x₂ v₁ v₂ r * x₂ ^ r + high x₁ x₂ v₁ v₂ r * x₂ ^ (r + 1) = v₂ := by
  have h₂ : 0 < x₂ := h₁.trans hx
  have hd : x₂ - x₁ ≠ 0 := (sub_pos.2 hx).ne'
  unfold low high
  constructor <;> · field_simp; ring

theorem low_nonneg (h₁ : 0 < x₁) (hx : x₁ < x₂) (hv₁ : 0 < v₁) (hhi : v₂ / v₁ ≤ (x₂ / x₁) ^ (r + 1)) : 0 ≤ low x₁ x₂ v₁ v₂ r := by
  have h₂ : 0 < x₂ := h₁.trans hx
  have hd : 0 < x₂ - x₁ := sub_pos.2 hx
  rw [div_pow, div_le_div_iff₀ hv₁ (by positivity)] at hhi
  exact div_nonneg (by linarith) (by positivity)

theorem high_nonneg (h₁ : 0 < x₁) (hx : x₁ < x₂) (hv₁ : 0 < v₁) (hlo : (x₂ / x₁) ^ r ≤ v₂ / v₁) : 0 ≤ high x₁ x₂ v₁ v₂ r := by
  have h₂ : 0 < x₂ := h₁.trans hx
  have hd : 0 < x₂ - x₁ := sub_pos.2 hx
  rw [div_pow, div_le_div_iff₀ (by positivity) hv₁] at hlo
  exact div_nonneg (by linarith) (by positivity)

/-- If the readings are possible, the two shares do not add up to more than one: some `α x₁^s + β x₂^s` is at most one at every order and
equals one at `r` and `r + 1`. -/
theorem low_add_high_le (h₁ : 0 < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (r : ℕ) (h : Possible x₁ x₂ v₁ v₂) :
    low x₁ x₂ v₁ v₂ r + high x₁ x₂ v₁ v₂ r ≤ 1 := by
  obtain ⟨p, hp, ⟨t, ht, hpt⟩, hp₁, hp₂⟩ := h
  have h₂ : 0 < x₂ := h₁.trans hx
  have hd : 0 < x₂ - x₁ := sub_pos.2 hx
  set α := -((1 - x₂) / (x₁ ^ r * (x₂ - x₁))) with hα
  set β := (1 - x₁) / (x₂ ^ r * (x₂ - x₁)) with hβ
  have hβ₀ : 0 ≤ β := div_nonneg (by linarith) (by positivity)
  have e₀ : α * x₁ ^ r + β * x₂ ^ r = 1 := by rw [hα, hβ]; field_simp; ring
  have e₁ : α * x₁ ^ (r + 1) + β * x₂ ^ (r + 1) = 1 := by rw [hα, hβ]; field_simp; ring
  have key (s : ℕ) : α * x₁ ^ s + β * x₂ ^ s ≤ 1 := by
    refine sub_nonneg.1 (nonneg_of_two_zeros (G := fun s => 1 - (α * x₁ ^ s + β * x₂ ^ s)) h₁ (r := r)
      (by rw [e₀, sub_self]) (by rw [e₁, sub_self]) (fun m n hmn => ?_) s)
    have e (k : ℕ) : 1 - (α * x₁ ^ (k + 1) + β * x₂ ^ (k + 1)) - x₁ * (1 - (α * x₁ ^ k + β * x₂ ^ k))
        = 1 - x₁ - β * (x₂ - x₁) * x₂ ^ k := by ring
    beta_reduce
    rw [e, e]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₂.le hx₂.le hmn) (mul_nonneg hβ₀ hd.le)
    linarith
  have h3 : α * v₁ + β * v₂ ≤ t :=
    hasSum_le (fun s => (by linarith [mul_le_mul_of_nonneg_left (key s) (hp s)] :
      α * (p s * x₁ ^ s) + β * (p s * x₂ ^ s) ≤ p s)) ((hp₁.mul_left α).add (hp₂.mul_left β)) hpt
  obtain ⟨h4, h5⟩ := low_high (v₁ := v₁) (v₂ := v₂) h₁ hx r
  linear_combination h3 + ht + α * h4 + β * h5 - low x₁ x₂ v₁ v₂ r * e₀ - high x₁ x₂ v₁ v₂ r * e₁

/-- The pair of shares, seen as an element of `Two`. -/
theorem pair_mem_Two (h₁ : 0 < x₁) (hx : x₁ < x₂) (hA : 0 ≤ low x₁ x₂ v₁ v₂ r) (hB : 0 ≤ high x₁ x₂ v₁ v₂ r)
    (hAB : low x₁ x₂ v₁ v₂ r + high x₁ x₂ v₁ v₂ r ≤ 1) :
    low x₁ x₂ v₁ v₂ r * (r * q ^ (r - 1)) + high x₁ x₂ v₁ v₂ r * ((r + 1) * q ^ r) ∈ Two q x₁ x₂ v₁ v₂ := by
  obtain ⟨h4, h5⟩ := low_high (v₁ := v₁) (v₂ := v₂) h₁ hx r
  refine ⟨pair r (low x₁ x₂ v₁ v₂ r) (high x₁ x₂ v₁ v₂ r), pair_nonneg hA hB r, ⟨_, hAB, hasSum_pair_total r _ _⟩, ?_, ?_, ?_⟩
  · have h := hasSum_pair r (low x₁ x₂ v₁ v₂ r) (high x₁ x₂ v₁ v₂ r) fun s => x₁ ^ s
    rwa [h4] at h
  · have h := hasSum_pair r (low x₁ x₂ v₁ v₂ r) (high x₁ x₂ v₁ v₂ r) fun s => x₂ ^ s
    rwa [h5] at h
  · simpa using hasSum_pair r (low x₁ x₂ v₁ v₂ r) (high x₁ x₂ v₁ v₂ r) fun s => (s * q ^ (s - 1) : ℝ)

/-- For a pair `(v₁, v₂)` in the sector of `r`, the readings are possible exactly when the two shares do not add up to more than one. -/
theorem possible_iff (h₁ : 0 < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁) (hlo : (x₂ / x₁) ^ r ≤ v₂ / v₁)
    (hhi : v₂ / v₁ ≤ (x₂ / x₁) ^ (r + 1)) : Possible x₁ x₂ v₁ v₂ ↔ low x₁ x₂ v₁ v₂ r + high x₁ x₂ v₁ v₂ r ≤ 1 := by
  refine ⟨low_add_high_le h₁ hx hx₂ r, fun h => ?_⟩
  obtain ⟨p, hp, ht, hp₁, hp₂, -⟩ := pair_mem_Two (q := 0) h₁ hx (low_nonneg h₁ hx hv₁ hhi) (high_nonneg h₁ hx hv₁ hlo) h
  exact ⟨p, hp, ht, hp₁, hp₂⟩

/-- The value at the two shares bounds every target, for two exact readings. -/
theorem two_le (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hr : r * (x₁ - q) ≤ q) {y : ℝ} (hy : y ∈ Two q x₁ x₂ v₁ v₂) :
    y ≤ low x₁ x₂ v₁ v₂ r * (r * q ^ (r - 1)) + high x₁ x₂ v₁ v₂ r * ((r + 1) * q ^ r) := by
  obtain ⟨p, hp, -, hp₁, hp₂, hy⟩ := hy
  obtain ⟨l, m, -, -, hs, e₀, e₁⟩ := exists_two_powers hq hqx hx hr
  have h3 := target_le hp hs hp₁ hp₂ hy
  obtain ⟨h4, h5⟩ := low_high (v₁ := v₁) (v₂ := v₂) (hq.trans hqx) hx r
  rw [← e₀, ← e₁]
  linear_combination h3 - l * h4 - m * h5

/-- The same value bounds every target when only a lower limit at `x₁` and an upper limit at `x₂` are known. -/
theorem limits_le (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hr : r * (x₂ - q) ≤ q) {y : ℝ} (hy : y ∈ Limits q x₁ x₂ v₁ v₂) :
    y ≤ low x₁ x₂ v₁ v₂ r * (r * q ^ (r - 1)) + high x₁ x₂ v₁ v₂ r * ((r + 1) * q ^ r) := by
  obtain ⟨p, hp, -, ⟨w₁, hw₁, hp₁⟩, ⟨w₂, hw₂, hp₂⟩, hy⟩ := hy
  have hr' : r * (x₁ - q) ≤ q := (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)).trans hr
  obtain ⟨l, m, hm, hl, hs, e₀, e₁⟩ := exists_two_powers hq hqx hx hr'
  have h3 := target_le hp hs hp₁ hp₂ hy
  obtain ⟨h4, h5⟩ := low_high (v₁ := v₁) (v₂ := v₂) (hq.trans hqx) hx r
  have h6 := mul_le_mul_of_nonpos_left hw₁ (hl hr)
  have h7 := mul_le_mul_of_nonneg_left hw₂ hm
  rw [← e₀, ← e₁]
  linear_combination h3 + h6 + h7 - l * h4 - m * h5

theorem two_worst (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁) (hfeas : Possible x₁ x₂ v₁ v₂)
    (hlo : (x₂ / x₁) ^ r ≤ v₂ / v₁) (hhi : v₂ / v₁ ≤ (x₂ / x₁) ^ (r + 1)) (hr : r * (x₁ - q) ≤ q) :
    0 ≤ low x₁ x₂ v₁ v₂ r ∧ 0 ≤ high x₁ x₂ v₁ v₂ r ∧ low x₁ x₂ v₁ v₂ r + high x₁ x₂ v₁ v₂ r ≤ 1 ∧
      IsGreatest (Two q x₁ x₂ v₁ v₂) (low x₁ x₂ v₁ v₂ r * (r * q ^ (r - 1)) + high x₁ x₂ v₁ v₂ r * ((r + 1) * q ^ r)) := by
  have h₁ := hq.trans hqx
  have hA := low_nonneg h₁ hx hv₁ hhi
  have hB := high_nonneg h₁ hx hv₁ hlo
  have hAB := low_add_high_le h₁ hx hx₂ r hfeas
  exact ⟨hA, hB, hAB, pair_mem_Two h₁ hx hA hB hAB, fun y hy => two_le hq hqx hx hr hy⟩

theorem limits_worst (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁) (hfeas : Possible x₁ x₂ v₁ v₂)
    (hlo : (x₂ / x₁) ^ r ≤ v₂ / v₁) (hhi : v₂ / v₁ ≤ (x₂ / x₁) ^ (r + 1)) (hr : r * (x₂ - q) ≤ q) :
    0 ≤ low x₁ x₂ v₁ v₂ r ∧ 0 ≤ high x₁ x₂ v₁ v₂ r ∧ low x₁ x₂ v₁ v₂ r + high x₁ x₂ v₁ v₂ r ≤ 1 ∧
      IsGreatest (Limits q x₁ x₂ v₁ v₂) (low x₁ x₂ v₁ v₂ r * (r * q ^ (r - 1)) + high x₁ x₂ v₁ v₂ r * ((r + 1) * q ^ r)) := by
  have h₁ := hq.trans hqx
  have hA := low_nonneg h₁ hx hv₁ hhi
  have hB := high_nonneg h₁ hx hv₁ hlo
  have hAB := low_add_high_le h₁ hx hx₂ r hfeas
  exact ⟨hA, hB, hAB, Two_subset_Limits (pair_mem_Two h₁ hx hA hB hAB), fun y hy => limits_le hq hqx hx hr hy⟩

/-- A reading closer to one is at least as large. -/
theorem Possible.le (h₁ : 0 < x₁) (hx : x₁ < x₂) (h : Possible x₁ x₂ v₁ v₂) : v₁ ≤ v₂ := by
  obtain ⟨p, hp, -, hp₁, hp₂⟩ := h
  exact hasSum_le (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le hx.le s) (hp s)) hp₁ hp₂

theorem two_chord (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁) (hfeas : Possible x₁ x₂ v₁ v₂)
    (hhi : v₂ / v₁ ≤ x₂ / x₁) : IsGreatest (Two q x₁ x₂ v₁ v₂) ((v₂ - v₁) / (x₂ - x₁)) := by
  have h := (two_worst (r := 0) hq hqx hx hx₂ hv₁ hfeas
    (by rw [pow_zero]; exact (one_le_div hv₁).2 (hfeas.le (hq.trans hqx) hx)) (by simpa using hhi) (by simpa using hq.le)).2.2.2
  simpa [low, high] using h

/-- The order read off with logarithms puts the ratio of the readings in the right sector. -/
theorem sector_of_floor {ρ w : ℝ} (hρ : 1 < ρ) (hw : 1 ≤ w) (hr : r = ⌊Real.log w / Real.log ρ⌋₊) : ρ ^ r ≤ w ∧ w ≤ ρ ^ (r + 1) := by
  have hρ₀ : 0 < ρ := one_pos.trans hρ
  have hw₀ : 0 < w := one_pos.trans_le hw
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h0 : 0 ≤ Real.log w / Real.log ρ := div_nonneg (Real.log_nonneg hw) hl.le
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hw₀, Real.log_pow, ← le_div_iff₀ hl, hr]
    exact Nat.floor_le h0
  · rw [← Real.log_le_log_iff hw₀ (by positivity), Real.log_pow, ← div_le_iff₀ hl, hr]
    push_cast
    exact (Nat.lt_floor_add_one _).le

end WorstCase
