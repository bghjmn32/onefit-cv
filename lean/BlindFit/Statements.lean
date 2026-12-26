import BlindFit.Final
import BlindFit.ASub
import BlindFit.ALimit
/-! # The final statements

Nothing is assumed besides what is written in the theorems. The first three theorems use no definition of this library: every
quantity is given by its formula. The texts agree with those of `ASpell.lean` and
`ASub.lean`, where the same statements are derived from the interface. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BlindFit

/-- **One look beats every schedule of refits, every definition written out.** `K` models have been trained for cross-validation.
The ratio `C / D` says by which factor the usual variance estimate has to be corrected. Two more fits, the second chosen after the
first, read this ratio for every learner of the class. Any number `M` of more fits whose training sets are fixed before a model is
seen leaves an error of at least `1 / (5 (K + M))` with probability at least `39 / 100` for some learner of the same class,
whatever the rule for the training sets and whatever the estimator. -/
theorem adaptive_beats_every_schedule (K : ℕ) (hK : 2 ≤ K) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M : ℕ,
    -- The data space is a set of `N` points with the uniform law `P`. The data `x` are `K` folds of `b` independent points; `n = K b`.
    -- A learner is a table `G` with `N × N` entries. The analyst does not know the table. `𝓛` is a class of learners
    ∃ (N : ℕ) (𝓛 : Set (Fin N → Fin N → ℝ)), 0 < N ∧
    ∀ (n ℓ : ℝ) (P : Measure (Fin N)) (PX : Measure (Fin K × Fin b → Fin N)),
      n = (K : ℝ) * b → ℓ = C₀ * √(Real.log (Real.exp 1 * n)) →
      P = (N : ℝ≥0∞)⁻¹ • Measure.count → (PX = Measure.pi fun _ => P) →
    -- `f G w`: the model returned by the learner `G` for the training set that contains the point `c` with multiplicity `w c`. It is
    -- a vector with `N` entries, and its loss at the point `a` is `sin (f G w a)`
    ∀ f : (Fin N → Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ, (∀ G w a, f G w a = (∑ c, w c * G a c) / √n) →
    -- `W x k B`: training set of fold `k`, all data outside fold `k` except the points `B`, as a list of multiplicities
    ∀ W : (Fin K × Fin b → Fin N) → Fin K → Finset (Fin K × Fin b) → Fin N → ℝ,
      (∀ x k B c, W x k B c = ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B ∧ x p = c).card : ℝ)) →
    -- `e G x B i`: loss at the held-out point `i` of the model of its fold, trained without the points `B`. `R G x k`: risk of the
    -- model of fold `k` at a new point
    ∀ (e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ)
      (R : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → ℝ),
      (∀ G x B i, e G x B i = Real.sin (f G (W x i.1 B) (x i))) → (∀ G x k, R G x k = (∑ a, Real.sin (f G (W x k ∅) a)) / N) →
    -- the two parts of the variance: `D G` is the average variance of the loss of a model at a new point, `C G` is the sum of the
    -- covariances of held-out losses from different folds, divided by `n`
    ∀ D C : (Fin N → Fin N → ℝ) → ℝ,
      (∀ G, D G = (∑ k, ∫ x, (∑ a, (Real.sin (f G (W x k ∅) a) - R G x k) ^ 2) / N ∂PX) / K) →
      (∀ G, C G = (∑ i, ∑ j, if i.1 = j.1 then 0 else ∫ x, (e G x ∅ i - R G x i.1) * (e G x ∅ j - R G x j.1) ∂PX) / n) →
    -- **Conditions.** For every learner of the class `D G + C G` is the variance of the cross-validation error, scaled by `n`, and it
    -- is at least `1 / 4`. With probability at least `1 - 1 / n⁸`, after any set `B` of at most `b` points has been removed, one more
    -- removal moves a held-out loss by at most `ℓ / √n`, and the tables of first-order and second-order changes have operator norm
    -- at most `ℓ`
    (∀ G ∈ 𝓛, D G + C G = n * ∫ x, ((∑ i, e G x ∅ i) / n - (∑ k, R G x k) / K) ^ 2 ∂PX ∧ 1 / 4 ≤ D G + C G ∧
      ∃ good : Set (Fin K × Fin b → Fin N), 1 - 1 / n ^ 8 ≤ PX.real good ∧ ∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ b →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e G x B i - e G x (insert j B) i| ≤ ℓ / √n) ∧
        ∀ (k : Fin K) (a : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              a j * (e G x B (k, i) - e G x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), a j' *
                (e G x B (k, i) - e G x (insert j B) (k, i) - e G x (insert j' B) (k, i)
                  + e G x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2) ∧
    -- **(a) Two more fits, the second chosen after the first, for every learner of the class.** One outcome `s` consists of the data, a
    -- uniform number for each point of fold `q`, a fair coin, a uniform number for each point of fold `k`; all are independent
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (μ : Measure ((Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (Dh : (Fin K × Fin b → Fin N) → ℝ) (S H : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ch : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      h = Nat.sqrt b →
      (μ = PX.prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- `Dh x`: average of the sample variances of the held-out losses inside the folds
      (∀ x, Dh x = (∑ k : Fin K, (∑ i : Fin b, (e G x ∅ (k, i) - (∑ j : Fin b, e G x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- first extra fit, the model of fold `k` without a random group `S` of fold `q`: every point is removed with probability `h / b`.
      -- `δ` is the change of the held-out losses of fold `k`, and `u` is `δ` minus its average
      (∀ s, S s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e G s.1 ∅ (k, i) - e G s.1 ({q} ×ˢ S s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second extra fit, the model of fold `q` without a random group `H` of fold `k`: a fair sign `ω`, weights `w`, and the point `i`
      -- is removed with probability `c w i`. `δ'` is the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = √((h : ℝ) / b * Dh s.1) / 10) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (9 / 10 / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e G s.1 ∅ (q, j) - e G s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `S` and over the other points of fold `q`
      (∀ s, Ch s = if S s = ∅ ∨ S s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ S s, δ' s j) / ((S s).card : ℝ) - (∑ j ∈ (S s)ᶜ, δ' s j) / ((S s)ᶜ.card : ℝ))) →
      -- the quotient `Ch / Dh` is close to `C G / D G`
      ∀ t : ℝ, 0 < t → μ.real {s | t < |Ch s / Dh s.1 - C G / D G|}
        ≤ C₀ * Real.log (Real.exp 1 * n) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    -- **(b) `M` more fits whose training sets are fixed before any model is seen.** `y = (x, coins)`. The rule `plan` chooses the
    -- training sets from the data and the coins, as arbitrary real multiplicities. The estimator `est` sees the data, the coins, the
    -- `K` models of the folds and the `M` further models. For some learner of the class it misses `C G / D G` by at least
    -- `1 / (5 (K + M))` with probability at least `39 / 100`
    ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (Fin K × Fin b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((Fin K × Fin b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ (PX.prod ν).real {y | 1 / (5 * ((K : ℝ) + M))
        ≤ |est (y, fun k => f G (W y.1 k ∅), fun s => f G (plan y s)) - C G / D G|} :=
  adaptive_beats_every_schedule_of headline K hK

/-- **The same for training sets that are parts of the data, every definition written out.** Every further training set is a part of
the data, chosen by any rule from the data and the coins. -/
theorem adaptive_beats_every_subset_schedule (K : ℕ) (hK : 2 ≤ K) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M : ℕ,
    -- The data space is a set of `N` points with the uniform law `P`. The data `x` are `K` folds of `b` independent points; `n = K b`.
    -- A learner is a table `G` with `N × N` entries. The analyst does not know the table. `𝓛` is a class of learners
    ∃ (N : ℕ) (𝓛 : Set (Fin N → Fin N → ℝ)), 0 < N ∧
    ∀ (n ℓ : ℝ) (P : Measure (Fin N)) (PX : Measure (Fin K × Fin b → Fin N)),
      n = (K : ℝ) * b → ℓ = C₀ * √(Real.log (Real.exp 1 * n)) →
      P = (N : ℝ≥0∞)⁻¹ • Measure.count → (PX = Measure.pi fun _ => P) →
    -- `f G x S`: the model returned by the learner `G` for the training set `x p`, `p ∈ S`. It is a vector with `N` entries, and its
    -- loss at the point `a` is `sin (f G x S a)`
    ∀ f : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin N → ℝ,
      (∀ G x S a, f G x S a = (∑ p ∈ S, G a (x p)) / √n) →
    -- `T k B`: training set of fold `k`, all data outside fold `k` except the points `B`
    ∀ T : Fin K → Finset (Fin K × Fin b) → Finset (Fin K × Fin b), (∀ k B, T k B = univ.filter fun p => p.1 ≠ k ∧ p ∉ B) →
    -- `e G x B i`: loss at the held-out point `i` of the model of its fold, trained without the points `B`. `R G x k`: risk of the
    -- model of fold `k` at a new point
    ∀ (e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ)
      (R : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → ℝ),
      (∀ G x B i, e G x B i = Real.sin (f G x (T i.1 B) (x i))) → (∀ G x k, R G x k = (∑ a, Real.sin (f G x (T k ∅) a)) / N) →
    -- the two parts of the variance: `D G` is the average variance of the loss of a model at a new point, `C G` is the sum of the
    -- covariances of held-out losses from different folds, divided by `n`
    ∀ D C : (Fin N → Fin N → ℝ) → ℝ,
      (∀ G, D G = (∑ k, ∫ x, (∑ a, (Real.sin (f G x (T k ∅) a) - R G x k) ^ 2) / N ∂PX) / K) →
      (∀ G, C G = (∑ i, ∑ j, if i.1 = j.1 then 0 else ∫ x, (e G x ∅ i - R G x i.1) * (e G x ∅ j - R G x j.1) ∂PX) / n) →
    -- **Conditions.** For every learner of the class `D G + C G` is the variance of the cross-validation error, scaled by `n`, and it
    -- is at least `1 / 4`. With probability at least `1 - 1 / n⁸`, after any set `B` of at most `b` points has been removed, one more
    -- removal moves a held-out loss by at most `ℓ / √n`, and the tables of first-order and second-order changes have operator norm
    -- at most `ℓ`
    (∀ G ∈ 𝓛, D G + C G = n * ∫ x, ((∑ i, e G x ∅ i) / n - (∑ k, R G x k) / K) ^ 2 ∂PX ∧ 1 / 4 ≤ D G + C G ∧
      ∃ good : Set (Fin K × Fin b → Fin N), 1 - 1 / n ^ 8 ≤ PX.real good ∧ ∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ b →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e G x B i - e G x (insert j B) i| ≤ ℓ / √n) ∧
        ∀ (k : Fin K) (a : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              a j * (e G x B (k, i) - e G x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), a j' *
                (e G x B (k, i) - e G x (insert j B) (k, i) - e G x (insert j' B) (k, i)
                  + e G x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2) ∧
    -- **(a) Two more fits, the second chosen after the first, for every learner of the class.** One outcome `s` consists of the data, a
    -- uniform number for each point of fold `q`, a fair coin, a uniform number for each point of fold `k`; all are independent
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (μ : Measure ((Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (Dh : (Fin K × Fin b → Fin N) → ℝ) (S H : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ch : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      h = Nat.sqrt b →
      (μ = PX.prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- `Dh x`: average of the sample variances of the held-out losses inside the folds
      (∀ x, Dh x = (∑ k : Fin K, (∑ i : Fin b, (e G x ∅ (k, i) - (∑ j : Fin b, e G x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- first extra fit, the model of fold `k` without a random group `S` of fold `q`: every point is removed with probability `h / b`.
      -- `δ` is the change of the held-out losses of fold `k`, and `u` is `δ` minus its average
      (∀ s, S s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e G s.1 ∅ (k, i) - e G s.1 ({q} ×ˢ S s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second extra fit, the model of fold `q` without a random group `H` of fold `k`: a fair sign `ω`, weights `w`, and the point `i`
      -- is removed with probability `c w i`. `δ'` is the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = √((h : ℝ) / b * Dh s.1) / 10) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (9 / 10 / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e G s.1 ∅ (q, j) - e G s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `S` and over the other points of fold `q`
      (∀ s, Ch s = if S s = ∅ ∨ S s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ S s, δ' s j) / ((S s).card : ℝ) - (∑ j ∈ (S s)ᶜ, δ' s j) / ((S s)ᶜ.card : ℝ))) →
      -- the quotient `Ch / Dh` is close to `C G / D G`
      ∀ t : ℝ, 0 < t → μ.real {s | t < |Ch s / Dh s.1 - C G / D G|}
        ≤ C₀ * Real.log (Real.exp 1 * n) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    -- **(b) `M` more fits whose training sets are fixed before any model is seen.** `y = (x, coins)`. The rule `S` chooses `M` parts of
    -- the data from the data and the coins. The estimator `est` sees the data, the coins, the `K` models of the folds and the `M`
    -- further models. For some learner of the class it misses `C G / D G` by at least `1 / (5 (K + M))` with probability at least
    -- `39 / 100`
    ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (S : (Fin K × Fin b → Fin N) × 𝒰 → Fin M → Finset (Fin K × Fin b)), (∀ s p, MeasurableSet {y | p ∈ S y s}) →
      ∀ est : ((Fin K × Fin b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ (PX.prod ν).real {y | 1 / (5 * ((K : ℝ) + M))
        ≤ |est (y, fun k => f G y.1 (T k ∅), fun s => f G y.1 (S y s)) - C G / D G|} :=
  adaptive_beats_every_subset_schedule_of headline K hK

/-- **How many preset fits are needed, every definition written out.** If a rule for `M` preset fits and an estimator are within `ε`
of the ratio with probability above `61 / 100`, for every learner that satisfies the conditions of the theorem on two more fits,
then `K + M` is at least `1 / (5 ε)`. -/
theorem preset_fits_needed (K : ℕ) (hK : 2 ≤ K) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M : ℕ,
    -- The data space is a set of `N` points with the uniform law `P`. The data `x` are `K` folds of `b` independent points; `n = K b`.
    -- A learner is a table `G` with `N × N` entries. The analyst does not know the table
    ∃ (N : ℕ), 0 < N ∧
    ∀ (n ℓ : ℝ) (P : Measure (Fin N)) (PX : Measure (Fin K × Fin b → Fin N)),
      n = (K : ℝ) * b → ℓ = C₀ * √(Real.log (Real.exp 1 * n)) →
      P = (N : ℝ≥0∞)⁻¹ • Measure.count → (PX = Measure.pi fun _ => P) →
    -- `f G w`: the model returned by the learner `G` for the training set that contains the point `c` with multiplicity `w c`. It is
    -- a vector with `N` entries, and its loss at the point `a` is `sin (f G w a)`
    ∀ f : (Fin N → Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ, (∀ G w a, f G w a = (∑ c, w c * G a c) / √n) →
    -- `W x k B`: training set of fold `k`, all data outside fold `k` except the points `B`, as a list of multiplicities
    ∀ W : (Fin K × Fin b → Fin N) → Fin K → Finset (Fin K × Fin b) → Fin N → ℝ,
      (∀ x k B c, W x k B c = ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B ∧ x p = c).card : ℝ)) →
    -- `e G x B i`: loss at the held-out point `i` of the model of its fold, trained without the points `B`. `R G x k`: risk of the
    -- model of fold `k` at a new point
    ∀ (e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ)
      (R : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Fin K → ℝ),
      (∀ G x B i, e G x B i = Real.sin (f G (W x i.1 B) (x i))) → (∀ G x k, R G x k = (∑ a, Real.sin (f G (W x k ∅) a)) / N) →
    -- the two parts of the variance: `D G` is the average variance of the loss of a model at a new point, `C G` is the sum of the
    -- covariances of held-out losses from different folds, divided by `n`
    ∀ D C : (Fin N → Fin N → ℝ) → ℝ,
      (∀ G, D G = (∑ k, ∫ x, (∑ a, (Real.sin (f G (W x k ∅) a) - R G x k) ^ 2) / N ∂PX) / K) →
      (∀ G, C G = (∑ i, ∑ j, if i.1 = j.1 then 0 else ∫ x, (e G x ∅ i - R G x i.1) * (e G x ∅ j - R G x j.1) ∂PX) / n) →
    -- a rule `plan` for the training sets of `M` more fits and an estimator `est` that sees the data, the coins and all `K + M` models
    ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (Fin K × Fin b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((Fin K × Fin b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est → ∀ ε : ℝ, 0 < ε →
      -- assumed: the estimator is within `ε` of `C G / D G` with probability above `61 / 100` for every learner `G` with the following
      -- properties. `D G + C G` is the variance of the cross-validation error, scaled by `n`, and it is at least `1 / 4`. With
      -- probability at least `1 - 1 / n⁸`, after any set `B` of at most `b` points has been removed, one more removal moves a held-out
      -- loss by at most `ℓ / √n`, and the tables of first-order and second-order changes have operator norm at most `ℓ`
      (∀ G, (D G + C G = n * ∫ x, ((∑ i, e G x ∅ i) / n - (∑ k, R G x k) / K) ^ 2 ∂PX ∧ 1 / 4 ≤ D G + C G ∧
          ∃ good : Set (Fin K × Fin b → Fin N), 1 - 1 / n ^ 8 ≤ PX.real good ∧ ∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ b →
            (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e G x B i - e G x (insert j B) i| ≤ ℓ / √n) ∧
            ∀ (k : Fin K) (a : Fin K × Fin b → ℝ),
              ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
                  a j * (e G x B (k, i) - e G x (insert j B) (k, i))) ^ 2
                ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2 ∧
              ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
                  (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), a j' *
                    (e G x B (k, i) - e G x (insert j B) (k, i) - e G x (insert j' B) (k, i)
                      + e G x (insert j' (insert j B)) (k, i))) ^ 2
                ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), a j ^ 2) →
        61 / 100 < (PX.prod ν).real {y |
          |est (y, fun k => f G (W y.1 k ∅), fun s => f G (plan y s)) - C G / D G| ≤ ε}) →
      -- then the number of fits is at least `1 / (5 ε)`
      1 / (5 * ε) ≤ (K : ℝ) + M :=
  preset_fits_needed_of headline K hK

/-- **One look reads the ratio, and no number of preset fits does.** For every accuracy `ε`, all large sample sizes and every bound
`M₀` there is one class of learners with two properties. Two more fits, the second chosen after the first, are within `ε` of the
ratio with probability at least `1 - ε`, for every learner of the class. Every rule for `M ≤ M₀` preset fits, with every estimator,
misses the ratio by `1 / (5 (K + M))` with probability at least `39 / 100`, for some learner of the class. -/
theorem one_look_beats_every_number {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ M₀ : ℕ,
    ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
      (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ((CVNet.sampleLaw K b (unifPt N)).prod (EchoFit.diceLaw b)).real
          {s | ε < |EchoFit.Chat (look K b G) (Nat.sqrt b) k q s.1 s.2 / (look K b G).Dhat s.1
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} ≤ ε) ∧
      ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
        ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
        ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
          {q | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan q)
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} :=
  one_look_of headlineUpTo hK hε

end BlindFit
