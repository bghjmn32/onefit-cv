import WorstCase.Limits
/-! # Headline: the largest between-fold covariance that one or two readings allow

Split the loss of a learner into parts that involve `s = 0, 1, 2, …` training rows, and let `p s ≥ 0` be the share of the variance `D` within
a fold that sits in the part of order `s`. The shares may add up to less than one; the rest, the jump, sits at unbounded order. For `K` folds
let `q = (K - 2) / (K - 1)`. In the limit of many rows, the number of rows times the variance of the cross-validation error is at most
`D (1 + y)`, where `y = ∑ p s (s q^(s-1))` is called the target. An extra fit that shares the fraction `x` of its training rows with an old
model shows `1 - v`, up to noise, where `v = ∑ p s x^s` is called the reading at `x`. The theorems give the largest target that the readings
allow, and they say that it is attained. They are about these limits, not about finitely many rows.

The statements use nothing but Mathlib. -/

namespace WorstCase

/-- **One reading, high.** If `r (x - q) ≤ q` and the reading `v` lies between `x^(r+1)` and `x^r`, the largest target is the value at `v` of
the line through the points `(x^r, r q^(r-1))` and `(x^(r+1), (r+1) q^r)`. It is attained by the orders `r` and `r + 1` with shares that add up
to one. In the library: `exists_two_powers`, `one_two_orders`. -/
theorem one_reading_two_orders {q x v : ℝ} {r : ℕ} (hq : 0 < q) (hqx : q < x) (hx : x < 1)
    (hr : r * (x - q) ≤ q) (hlo : x ^ (r + 1) ≤ v) (hhi : v ≤ x ^ r) :
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      ((v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1)) * (r * q ^ (r - 1))
        + (x ^ r - v) / (x ^ r - x ^ (r + 1)) * ((r + 1) * q ^ r)) :=
  one_two_orders hq hqx hx hr hlo hhi

/-- **One reading, low.** If `(j - 1)(x - q) ≤ q ≤ j (x - q)` and the reading `v` is at most `x^j`, the largest target is `v` times
`j q^(j-1) / x^j`. It is attained by the order `j` with share `v / x^j` and the jump with the rest. In the library: `target_ratio_le`,
`one_one_order`. -/
theorem one_reading_one_order {q x v : ℝ} {j : ℕ} (hq : 0 < q) (hqx : q < x)
    (hj₁ : (j - 1) * (x - q) ≤ q) (hj₂ : q ≤ j * (x - q)) (hv₀ : 0 ≤ v) (hv : v ≤ x ^ j) :
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      (v * (j * q ^ (j - 1)) / x ^ j) :=
  one_one_order hq hqx hj₁ hj₂ hv₀ hv

/-- **The two cases cover every reading.** A reading in `[0, 1]` satisfies the conditions of `one_reading_two_orders` for some `r`, or those of
`one_reading_one_order` for some `j`. In the library: `one_cases`. -/
theorem one_reading_cases {q x v : ℝ} (hq : 0 < q) (hqx : q < x) (hv : v ≤ 1) :
    (∃ r : ℕ, r * (x - q) ≤ q ∧ x ^ (r + 1) ≤ v ∧ v ≤ x ^ r) ∨
      ∃ j : ℕ, 1 ≤ j ∧ (j - 1) * (x - q) ≤ q ∧ q ≤ j * (x - q) ∧ v ≤ x ^ j :=
  one_cases hq hqx hv

/-- **One reading, in one statement.** Let `j` be an order with the largest ratio of the target `j q^(j-1)` to the reading `x^j`. For a reading
`v ≤ x^j` the largest target is `v` times this ratio. A reading `v ≥ x^j` lies between `x^(r+1)` and `x^r` for some `r < j`, and the largest
target is the value at `v` of the line through the orders `r` and `r + 1`. In the library: `exists_order`, `exists_between`. -/
theorem one_reading {q x : ℝ} (hq : 0 < q) (hqx : q < x) (hx : x < 1) :
    ∃ j : ℕ, 1 ≤ j ∧ (∀ s : ℕ, s * q ^ (s - 1) / x ^ s ≤ j * q ^ (j - 1) / x ^ j) ∧
      (∀ v, 0 ≤ v → v ≤ x ^ j → IsGreatest
        {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
          HasSum (fun s => p s * (s * q ^ (s - 1))) y}
        (v * (j * q ^ (j - 1)) / x ^ j)) ∧
      ∀ v, x ^ j ≤ v → v ≤ 1 → ∃ r < j, x ^ (r + 1) ≤ v ∧ v ≤ x ^ r ∧ IsGreatest
        {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
          HasSum (fun s => p s * (s * q ^ (s - 1))) y}
        ((v - x ^ (r + 1)) / (x ^ r - x ^ (r + 1)) * (r * q ^ (r - 1))
          + (x ^ r - v) / (x ^ r - x ^ (r + 1)) * ((r + 1) * q ^ r)) := by
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_order hq hqx
  refine ⟨j, hj, target_ratio_le hq hqx hj₁ hj₂, fun v => one_one_order hq hqx hj₁ hj₂, fun v hlo hhi => ?_⟩
  obtain ⟨r, hr, h1, h2⟩ := exists_between hlo hhi hj
  exact ⟨r, hr, h1, h2, one_two_orders hq hqx hx (mul_le_of_lt hqx hj₁ hr) h1 h2⟩

/-- **One reading, the chord.** Whatever the case, the largest target is at most `(1 - v) / (1 - x)`. For `v ≥ x` it is equal to this value.
In the library: `one_le_chord`, `one_chord`. -/
theorem one_reading_le_chord {q x v : ℝ} (hq : 0 < q) (hqx : q < x) (hx : x < 1) :
    (∀ y ∈ {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}, y ≤ (1 - v) / (1 - x)) ∧
    (x ≤ v → v ≤ 1 → IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      ((1 - v) / (1 - x))) :=
  ⟨fun _ hy => one_le_chord hq hqx hx hy, one_chord hq hqx hx⟩

/-- **One reading, the cap.** For `q = (K - 2) / (K - 1)` with `K ≥ 3` folds, the target is never more than `(K - 1) q^(K-2)`, whatever the
reading. The reading `x^(K-1)` allows exactly this value. In the library: `target_le_cap`, `one_le_cap`, `one_cap`. -/
theorem one_reading_le_cap {K : ℕ} (hK : 3 ≤ K) {q : ℝ} (hq : q = (K - 2) / (K - 1)) (x : ℝ) :
    (∀ v, ∀ y ∈ {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) v ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}, y ≤ (K - 1) * q ^ (K - 2)) ∧
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧ HasSum (fun s => p s * x ^ s) (x ^ (K - 1)) ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      ((K - 1) * q ^ (K - 2)) :=
  ⟨fun _ _ hy => one_le_cap hK hq hy, one_cap hK hq⟩

/-- **Two readings.** Let `v₁ > 0` and `v₂` be readings at `x₁ < x₂` that some shares give, and let `r` be the order for which the ratio
`v₂ / v₁` lies between `(x₂ / x₁)^r` and `(x₂ / x₁)^(r+1)`. If `r (x₁ - q) ≤ q`, the largest target is `A r q^(r-1) + B (r+1) q^r`, with the
shares `A` of order `r` and `B` of order `r + 1` that give both readings. Both are nonnegative and they add up to at most one; the rest is the
jump. In the library: `exists_two_powers`, `low_add_high_le`, `two_worst`. -/
theorem two_readings {q x₁ x₂ v₁ v₂ : ℝ} {r : ℕ} (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁)
    (hfeas : ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
      HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂)
    (hlo : (x₂ / x₁) ^ r ≤ v₂ / v₁) (hhi : v₂ / v₁ ≤ (x₂ / x₁) ^ (r + 1)) (hr : r * (x₁ - q) ≤ q) (A B : ℝ)
    (hA : A = (v₁ * x₂ ^ (r + 1) - v₂ * x₁ ^ (r + 1)) / ((x₁ * x₂) ^ r * (x₂ - x₁)))
    (hB : B = (v₂ * x₁ ^ r - v₁ * x₂ ^ r) / ((x₁ * x₂) ^ r * (x₂ - x₁))) :
    0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂ ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      (A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r)) := by
  subst hA hB; exact two_worst hq hqx hx hx₂ hv₁ hfeas hlo hhi hr

/-- **Two readings, `r = 0`.** If `v₂ / v₁ ≤ x₂ / x₁`, the largest target is the slope `(v₂ - v₁) / (x₂ - x₁)`. In the library:
`two_chord`. -/
theorem two_readings_chord {q x₁ x₂ v₁ v₂ : ℝ} (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁)
    (hfeas : ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
      HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂)
    (hhi : v₂ / v₁ ≤ x₂ / x₁) :
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂ ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      ((v₂ - v₁) / (x₂ - x₁)) :=
  two_chord hq hqx hx hx₂ hv₁ hfeas hhi

/-- **Two readings, with the order read off by logarithms.** The order in `two_readings` is the integer part of
`log (v₂ / v₁) / log (x₂ / x₁)`, the slope of the line through the two readings on a doubly logarithmic scale; it is never negative. The
condition is `r < q / (x₁ - q)`. In the library: `sector_of_floor`. -/
theorem two_readings_log {q x₁ x₂ v₁ v₂ : ℝ} (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁)
    (hfeas : ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
      HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂)
    (r : ℕ) (hr : r = ⌊Real.log (v₂ / v₁) / Real.log (x₂ / x₁)⌋₊) (hrq : r < q / (x₁ - q)) (A B : ℝ)
    (hA : A = (v₁ * x₂ ^ (r + 1) - v₂ * x₁ ^ (r + 1)) / ((x₁ * x₂) ^ r * (x₂ - x₁)))
    (hB : B = (v₂ * x₁ ^ r - v₁ * x₂ ^ r) / ((x₁ * x₂) ^ r * (x₂ - x₁))) :
    0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂ ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      (A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r)) := by
  have hs := sector_of_floor ((one_lt_div (hq.trans hqx)).2 hx) ((one_le_div hv₁).2 (Possible.le (hq.trans hqx) hx hfeas)) hr
  exact two_readings hq hqx hx hx₂ hv₁ hfeas hs.1 hs.2 ((lt_div_iff₀ (sub_pos.2 hqx)).1 hrq).le A B hA hB

/-- **A lower limit and an upper limit.** Only a lower limit `v₁` for the reading at `x₁` and an upper limit `v₂` for the reading at `x₂` are
known, and the pair `(v₁, v₂)` is itself a pair of readings that some shares give. If `r (x₂ - q) ≤ q`, the largest target is the one of
`two_readings`. In the library: `limits_worst`. -/
theorem two_limits {q x₁ x₂ v₁ v₂ : ℝ} {r : ℕ} (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁)
    (hfeas : ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
      HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂)
    (hlo : (x₂ / x₁) ^ r ≤ v₂ / v₁) (hhi : v₂ / v₁ ≤ (x₂ / x₁) ^ (r + 1)) (hr : r * (x₂ - q) ≤ q) (A B : ℝ)
    (hA : A = (v₁ * x₂ ^ (r + 1) - v₂ * x₁ ^ (r + 1)) / ((x₁ * x₂) ^ r * (x₂ - x₁)))
    (hB : B = (v₂ * x₁ ^ r - v₁ * x₂ ^ r) / ((x₁ * x₂) ^ r * (x₂ - x₁))) :
    0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧
    IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        (∃ w₁, v₁ ≤ w₁ ∧ HasSum (fun s => p s * x₁ ^ s) w₁) ∧ (∃ w₂, w₂ ≤ v₂ ∧ HasSum (fun s => p s * x₂ ^ s) w₂) ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      (A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r)) := by
  subst hA hB; exact limits_worst hq hqx hx hx₂ hv₁ hfeas hlo hhi hr

/-- **The value stays an upper bound for any pair of limits.** If the pair `(v₁, v₂)` is not itself a possible pair of readings, the value of
`two_limits` need not be attained, but no target exceeds it. In the library: `limits_le`. -/
theorem two_limits_le {q x₁ x₂ v₁ v₂ : ℝ} {r : ℕ} (hq : 0 < q) (hqx : q < x₁) (hx : x₁ < x₂)
    (hr : r * (x₂ - q) ≤ q) (A B : ℝ)
    (hA : A = (v₁ * x₂ ^ (r + 1) - v₂ * x₁ ^ (r + 1)) / ((x₁ * x₂) ^ r * (x₂ - x₁)))
    (hB : B = (v₂ * x₁ ^ r - v₁ * x₂ ^ r) / ((x₁ * x₂) ^ r * (x₂ - x₁))) :
    ∀ y ∈ {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        (∃ w₁, v₁ ≤ w₁ ∧ HasSum (fun s => p s * x₁ ^ s) w₁) ∧ (∃ w₂, w₂ ≤ v₂ ∧ HasSum (fun s => p s * x₂ ^ s) w₂) ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y},
      y ≤ A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r) := by
  subst hA hB; exact fun _ hy => limits_le hq hqx hx hr hy

/-- **When a pair of readings is possible.** With `r`, `A` and `B` as in `two_readings`, some shares give the readings `v₁` and `v₂` exactly when
`A + B ≤ 1`. In the library: `possible_iff`. -/
theorem readings_possible_iff {x₁ x₂ v₁ v₂ : ℝ} {r : ℕ} (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hx₂ : x₂ < 1) (hv₁ : 0 < v₁)
    (hlo : (x₂ / x₁) ^ r ≤ v₂ / v₁) (hhi : v₂ / v₁ ≤ (x₂ / x₁) ^ (r + 1)) (A B : ℝ)
    (hA : A = (v₁ * x₂ ^ (r + 1) - v₂ * x₁ ^ (r + 1)) / ((x₁ * x₂) ^ r * (x₂ - x₁)))
    (hB : B = (v₂ * x₁ ^ r - v₁ * x₂ ^ r) / ((x₁ * x₂) ^ r * (x₂ - x₁))) :
    (∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
      HasSum (fun s => p s * x₁ ^ s) v₁ ∧ HasSum (fun s => p s * x₂ ^ s) v₂) ↔ A + B ≤ 1 := by
  subst hA hB; exact possible_iff hx₁ hx hx₂ hv₁ hlo hhi

/-- **A lower limit and an upper limit, solved.** Let `v₁` be a lower limit for the reading at `x₁` and `v₂` an upper limit for the reading at
`x₂`, with `v₁ ≤ 1`, `0 ≤ v₂` and `v₁ ≤ v₂`; otherwise no shares respect them. The largest target is always attained by two neighbouring orders
`r`, `r + 1` with shares `A`, `B`, and the jump. It is enough to find `r`, `A`, `B` that respect the limits in one of five cases: both limits
bind and `r (x₂ - q) ≤ q`; only the lower limit is known to bind, there is no jump, and `r ≤ K - 2`; only the upper limit is known to bind,
there is no jump, and `r ≥ K - 2`, `r (x₂ - q) ≤ q`; only the upper limit is known to bind, there are only the order `r` and the jump, and
`(r - 1) (x₂ - q) ≤ q ≤ r (x₂ - q)`; or the order `K - 1` alone respects both limits. In the library: `Limits_nonempty_iff`, `exists_optimal`,
`Optimal.isGreatest`. -/
theorem two_limits_solved {K : ℕ} (hK : 3 ≤ K) {q x₁ x₂ v₁ v₂ : ℝ} (hq : q = (K - 2) / (K - 1)) (hqx : q < x₁) (hx : x₁ < x₂)
    (hx₂ : x₂ < 1) (hv₁ : v₁ ≤ 1) (hv₂ : 0 ≤ v₂) (hv : v₁ ≤ v₂) (Case : ℕ → ℝ → ℝ → Prop)
    (hCase : ∀ r A B, Case r A B ↔ 0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ 1 ∧
      v₁ ≤ A * x₁ ^ r + B * x₁ ^ (r + 1) ∧ A * x₂ ^ r + B * x₂ ^ (r + 1) ≤ v₂ ∧
      (A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁ ∧ A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂ ∧ r * (x₂ - q) ≤ q ∨
        A * x₁ ^ r + B * x₁ ^ (r + 1) = v₁ ∧ A + B = 1 ∧ r + 2 ≤ K ∨
        A * x₂ ^ r + B * x₂ ^ (r + 1) = v₂ ∧ A + B = 1 ∧ K ≤ r + 2 ∧ r * (x₂ - q) ≤ q ∨
        A * x₂ ^ r = v₂ ∧ B = 0 ∧ (r - 1) * (x₂ - q) ≤ q ∧ q ≤ r * (x₂ - q) ∨
        A = 0 ∧ B = 1 ∧ r + 2 = K)) :
    (∃ r A B, Case r A B) ∧ ∀ r A B, Case r A B → IsGreatest
      {y : ℝ | ∃ p : ℕ → ℝ, (∀ s, 0 ≤ p s) ∧ (∃ t ≤ 1, HasSum p t) ∧
        (∃ w₁, v₁ ≤ w₁ ∧ HasSum (fun s => p s * x₁ ^ s) w₁) ∧ (∃ w₂, w₂ ≤ v₂ ∧ HasSum (fun s => p s * x₂ ^ s) w₂) ∧
        HasSum (fun s => p s * (s * q ^ (s - 1))) y}
      (A * (r * q ^ (r - 1)) + B * ((r + 1) * q ^ r)) := by
  obtain rfl : Case = Optimal K q x₁ x₂ v₁ v₂ := by
    funext r A B; exact propext (hCase r A B)
  exact ⟨exists_optimal hK hq hqx hx hx₂ hv₁ hv₂ hv, fun _ _ _ h => h.isGreatest hK hq hqx hx hx₂⟩

end WorstCase
