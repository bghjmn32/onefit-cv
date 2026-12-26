import OneFit.ELastSpell
import OneFit.EScale
/-! # Rates in powers of the number of data points, every definition written out

The two main theorems for one explicit group size. As soon as `n ≥ (4 K)^{10/3}`, that is for `n ≥ 1024` with two folds and for
`n ≥ 21716` with five folds, removing about `n^{4/5} / (4 K)` points gives the mean error `n^{-1/5}` for the variance and the error
`n^{-1/10}` for the coverage, up to powers of the size `ℓ` of the deletion tables. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace OneFit

universe u

/-- **One more fit with explicit rates, every definition written out.** The setting is that of `one_more_fit_spelled`; the size of
the removed group and the smallest number of data points are explicit. -/
theorem one_more_fit_rate_spelled (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀)
    (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- the number of data points `n = K b` is at least `(4 K)^{10/3}`; at most `h` points are removed on average
      (4 * K) ^ 10 ≤ (K * b) ^ 3 → h = ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ) / (4 * K)⌉₊ →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, W x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the additional fit, for two different folds `k` and `q`. One outcome `y` consists of the data and a uniform number for each
    -- point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ)
      (p : (Fin K × Fin b → Z) → Fin b → ℝ) (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b))
      (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ) (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * e x ∅ (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the only additional training run: the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, e y.1 ∅ (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - e y.1 ∅ (k, i)) / p y.1 i) / b)) →
      -- the reading estimates the part of the true variance that the within-fold variance misses
      (Integrable (fun y => Ĉ y - (v - V₀)) μ ∧ ∫ y, |Ĉ y - (v - V₀)| ∂μ ≤ C * (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ))) ∧
      -- two estimates of `v`: the sum `W + Ĉ`, and this sum restricted to the range from `0` to `κ₀ W`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + Ĉ y) ∨ ∀ y, V y = min (max (W y.1 + Ĉ y) 0) (κ₀ * W y.1)) →
        -- coverage of the interval `m x ± z √(V / n)`, where `z` is the normal quantile; the root of a
        -- negative number is `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ))) ∧
        -- mean error of the variance estimate
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨C, hC0, hC⟩ := one_more_fit_spelled.{u} K hK s A₀ c₀ Cω κ₀ hs0 hs1 hA hc₀ hκ₀
  have ha : 1 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) + 1 := by
    have : 0 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) := by positivity
    linarith
  refine ⟨_, mul_nonneg (zero_le_one.trans ha) hC0, ?_⟩
  intro b h ℓ hℓ1 hℓ2 hn hh Z _ P _ train hmeas hbdd e R m T W v V₀ good he hR hm hT hW hv hv0 hV₀ hg1 hg2 hg3 k q hkq μ π p D f Ĉ
    hμ hπ hp hD hf hĈ
  obtain ⟨g1, g2, g3, g4, g5⟩ := BlkE.fraction_ceil (by omega) hn hh
  have hn0 := BlkE.mul_pos_of hK g1
  have hρ := BlkE.rate_le_fraction hn0 (by positivity) g4 g5 hℓ1
  obtain ⟨⟨r1, r2⟩, R⟩ := hC b h ℓ (rate K b h ℓ) g1 hℓ1 hℓ2 g2 g3 rfl Z P train hmeas hbdd e R m T W v V₀ good he hR hm hT hW
    hv hv0 hV₀ hg1 hg2 hg3 k q hkq μ π p D f Ĉ hμ hπ hp hD hf hĈ
  refine ⟨⟨r1, r2.trans (BlkE.mean_mono hC0 hρ)⟩, fun V hV => ?_⟩
  obtain ⟨c1, c2, c3⟩ := R V hV
  refine ⟨fun z α hz0 hz => (c1 z α hz0 hz).trans ?_, c2, c3.trans (BlkE.mean_mono hC0 hρ)⟩
  exact (BlkE.err_mono ha hC0 (by positivity) hρ).trans (le_of_eq (BlkE.err_eq hn0 (by linarith)))

/-- **`K` training runs in total with explicit rates, every definition written out.** The setting is that of `last_fit_spelled`: the
ordinary model of fold `q` is not trained. -/
theorem last_fit_rate_spelled (K : ℕ) (hK : 2 ≤ K) (s A₀ c₀ Cω κ₀ : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀)
    (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      -- the number of data points `n = K b` is at least `(4 K)^{10/3}`; at most `h` points are removed on average
      (4 * K) ^ 10 ≤ (K * b) ^ 3 → h = ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ) / (4 * K)⌉₊ →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    -- `e x B i`: loss at the held-out point `i` of a model trained on the other folds without the points `B`. This table is used
    -- to state the assumption on the learner; only the models listed further below are trained
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (good : Set (Fin K × Fin b → Z)),
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the first `K - 1` training runs: one ordinary model for every fold `a ≠ q`. `g x i` is its loss at the held-out point `i`, and
    -- `R x a` is its risk at a new point. Nothing is said about `g` and `R` for the fold `q`: its ordinary model is not trained
    ∀ (k q : Fin K), k ≠ q → ∀ (g : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T W : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ),
      (∀ x i, i.1 ≠ q → g x i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1).val.map x) (x i)) →
      (∀ x a, a ≠ q → R x a = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ ∂P) →
      -- the estimate, the target and the average within-fold sample variance, over the `K - 1` folds different from `q`
      (∀ x, m x = (∑ a ∈ univ.erase q, ∑ i : Fin b, g x (a, i)) / (((K : ℝ) - 1) * b)) →
      (∀ x, T x = (∑ a ∈ univ.erase q, R x a) / ((K : ℝ) - 1)) →
      (∀ x, W x = (∑ a ∈ univ.erase q, (∑ i : Fin b, (g x (a, i) - (∑ j : Fin b, g x (a, j)) / b) ^ 2) / ((b : ℝ) - 1))
        / ((K : ℝ) - 1)) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = ((K : ℝ) - 1) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ a ∈ univ.erase q, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ a).val.map x) ζ - R x a) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) - 1)) →
    -- the last training run. One outcome `y` consists of the data and a uniform number for each point of fold `k`; all are
    -- independent
    ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ))) (π : ℝ) (p : (Fin K × Fin b → Z) → Fin b → ℝ)
      (D : (Fin K × Fin b → Z) × (Fin b → ℝ) → Finset (Fin b)) (f : (Fin K × Fin b → Z) × (Fin b → ℝ) → Z → ℝ)
      (Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the list `D`: point `i` of fold `k` is put on it with probability `p x i`, which grows linearly with its held-out loss and
      -- is at most `h / b`. The list depends on the held-out losses of fold `k` and on the uniform numbers only
      (π = (h : ℝ) / ((1 + s) * b)) → (∀ x i, p x i = π * (1 + s * g x (k, i) / A₀)) →
      (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the model `f` of fold `q`, trained without the points on the list
      (∀ y ζ, f y ζ = train ((univ.filter fun i : Fin K × Fin b => i.1 ≠ q ∧ ¬(i.1 = k ∧ i.2 ∈ D y)).val.map y.1) ζ) →
      -- the reading: the average loss of `f` on fold `q`, minus the average of the old losses of fold `k`, minus a weighted sum of
      -- the differences between the new and the old losses of the points on the list, which `f` has not seen
      (∀ y, Ĉ y = -(((K : ℝ) - 1) * A₀ / (s * π)) * ((∑ j, f y (y.1 (q, j))) / b - (∑ i, g y.1 (k, i)) / b
        - (∑ i ∈ D y, (f y (y.1 (k, i)) - g y.1 (k, i)) / p y.1 i) / b)) →
      -- two estimates of `v`: the sum `W + (K-2)/(K-1) Ĉ`, and this sum restricted to the range from `0` to `κ₀ W`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) → ℝ,
        ((∀ y, V y = W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) ∨
          ∀ y, V y = min (max (W y.1 + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ĉ y) 0) (κ₀ * W y.1)) →
        -- coverage of the interval `m x ± z √(V / ((K - 1) b))`, where `z` is the normal quantile; the root of a
        -- negative number is `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {y | |m y.1 - T y.1| ≤ z * √(V y / (((K : ℝ) - 1) * b))} - (1 - α)|
            ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ))) ∧
        -- mean error of the variance estimate
        Integrable (fun y => V y - v) μ ∧ ∫ y, |V y - v| ∂μ ≤ C * (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨C, hC0, hC⟩ := last_fit_spelled.{u} K hK s A₀ c₀ Cω κ₀ hs0 hs1 hA hc₀ hκ₀
  have ha : 1 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) + 1 := by
    have : 0 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) := by positivity
    linarith
  refine ⟨_, mul_nonneg (zero_le_one.trans ha) hC0, ?_⟩
  intro b h ℓ hℓ1 hℓ2 hn hh Z _ P _ train hmeas hbdd e good he hg1 hg2 hg3 k q hkq g R m T W v V₀ hg hR hm hT hW hv hv0 hV₀ μ π p D f Ĉ
    hμ hπ hp hD hf hĈ
  obtain ⟨g1, g2, g3, g4, g5⟩ := BlkE.fraction_ceil (by omega) hn hh
  have hn0 := BlkE.mul_pos_of hK g1
  have hρ := BlkE.rate_le_fraction hn0 (by positivity) g4 g5 hℓ1
  have R := hC b h ℓ (rate K b h ℓ) g1 hℓ1 hℓ2 g2 g3 rfl Z P train hmeas hbdd e good he hg1 hg2 hg3 k q hkq g R m T W
    v V₀ hg hR hm hT hW hv hv0 hV₀ μ π p D f Ĉ hμ hπ hp hD hf hĈ
  intro V hV
  obtain ⟨c1, c2, c3⟩ := R V hV
  refine ⟨fun z α hz0 hz => (c1 z α hz0 hz).trans ?_, c2, c3.trans (BlkE.mean_mono hC0 hρ)⟩
  exact (BlkE.err_mono ha hC0 (by positivity) hρ).trans (le_of_eq (BlkE.err_eq hn0 (by linarith)))

end OneFit
