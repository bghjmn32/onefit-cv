import BlindFit.ASpell
/-! # Consequences, every definition written out: training sets that are parts of the data, and the number of fits needed -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BlindFit

namespace BlkA
variable {N K b M : ℕ}

/-- The multiplicities of the points in the part `S` of the sample. -/
def mult (x : CVNet.Pt K b → Fin N) (S : Finset (CVNet.Pt K b)) (c : Fin N) : ℝ := ∑ p ∈ S, if x p = c then 1 else 0

/-- The model trained on the part `S` of the sample. -/
theorem fit_mult (n : ℝ) (G : Tab N) (x : CVNet.Pt K b → Fin N) (S : Finset (CVNet.Pt K b)) (a : Fin N) :
    fit n G (mult x S) a = (∑ p ∈ S, G a (x p)) / √n := by
  unfold fit mult
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

/-- A rule that chooses parts of the sample is a rule that chooses multiplicities. -/
theorem measurable_mult {𝒰 : Type*} [MeasurableSpace 𝒰] {S : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Finset (CVNet.Pt K b)}
    (hS : ∀ s p, MeasurableSet {y | p ∈ S y s}) : Measurable fun y s => mult y.1 (S y s) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun c => ?_
  have e : ∀ y : (CVNet.Pt K b → Fin N) × 𝒰, mult y.1 (S y s) c = ∑ p, if p ∈ S y s ∧ y.1 p = c then 1 else 0 := by
    intro y
    unfold mult
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => p ∈ S y s)]
    have h1 : ∑ p ∈ univ.filter (fun p => p ∉ S y s), (if p ∈ S y s ∧ y.1 p = c then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun p hp => by simp [hp]
  simp only [e]
  refine Finset.measurable_sum _ fun p _ => Measurable.ite ?_ measurable_const measurable_const
  exact (hS s p).inter (((measurable_pi_apply p).comp measurable_fst) (measurableSet_singleton c))

/-- For one learner, what the analyst sees depends measurably on the data and the coins. -/
theorem measurable_seen_of {𝒰 : Type*} [MeasurableSpace 𝒰] (G : Tab N)
    {plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ} (hp : Measurable plan) : Measurable fun q => seen G plan q := by
  have mr : ∀ (k : Fin K) (c : Fin N), Measurable fun q : (CVNet.Pt K b → Fin N) × 𝒰 => rows q.1 k ∅ c :=
    fun k c => (measurable_of_countable fun x : CVNet.Pt K b → Fin N => rows x k ∅ c).comp measurable_fst
  have mp : ∀ (s : Fin M) (c : Fin N), Measurable fun q : (CVNet.Pt K b → Fin N) × 𝒰 => plan q s c := by
    intro s c; fun_prop
  unfold seen
  refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun a => ?_
    exact (Finset.measurable_sum _ fun c _ => (mr k c).mul measurable_const).div_const _
  · refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun a => ?_
    exact (Finset.measurable_sum _ fun c _ => (mp s c).mul measurable_const).div_const _

/-- An error that is at least `1 / (5 r)` with probability `39 / 100` cannot be at most `ε < 1 / (5 r)` with probability above
`61 / 100`. -/
theorem near_excludes_far {X : Type*} [MeasurableSpace X] {Q : Measure X} [IsProbabilityMeasure Q] {err : X → ℝ} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hm : Measurable err) (h1 : 39 / 100 ≤ Q.real {q | 1 / (5 * r) ≤ err q})
    (h2 : 61 / 100 < Q.real {q | err q ≤ ε}) : 1 / (5 * ε) ≤ r := by
  by_contra hcon
  have h6 : r < 1 / (5 * ε) := not_le.mp hcon
  have h7 : ε < 1 / (5 * r) := by
    rw [lt_div_iff₀ (by positivity)] at h6 ⊢
    linarith
  have hdis : Disjoint {q | err q ≤ ε} {q | 1 / (5 * r) ≤ err q} := by
    rw [Set.disjoint_left]
    intro q hq hq'
    have a1 : err q ≤ ε := hq
    have a2 : 1 / (5 * r) ≤ err q := hq'
    linarith
  have h8 := measureReal_union hdis (measurableSet_le measurable_const hm) (μ := Q)
  have h9 : Q.real ({q | err q ≤ ε} ∪ {q | 1 / (5 * r) ≤ err q}) ≤ 1 := measureReal_le_one
  linarith

end BlkA

open BlkA

/-- **The same for training sets that are parts of the data, every definition written out.** Every further training set is a part of
the data, chosen by any rule from the data and the coins. -/
theorem adaptive_beats_every_subset_schedule_of (hH : Headline) (K : ℕ) (hK : 2 ≤ K) :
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
        ≤ |est (y, fun k => f G y.1 (T k ∅), fun s => f G y.1 (S y s)) - C G / D G|} := by
  obtain ⟨C₀, b₀, hC⟩ := hH K hK
  refine ⟨C₀, max b₀ 1, fun b hb M => ?_⟩
  obtain ⟨N, hN, 𝓛, h1, h2, h3⟩ := hC b ((le_max_left _ _).trans hb) M
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  refine ⟨N, 𝓛, Nat.pos_of_ne_zero hN.out, ?_⟩
  intro n ℓ P PX hn hℓ hP hPX f hf T hT e R he hR D C hD hC'
  subst hP
  have t1 : ∀ G x k B, f G x (T k B) = fit ((K : ℝ) * b) G (rows x k B) := fun G x k B => funext fun a => by
    rw [hf, hT, fit_rows, hn]
  have he' : ∀ G x B i, e G x B i = (look K b G).loss x i B := fun G x B i => by rw [he, t1]; rfl
  obtain ⟨t3, t4, t5⟩ := parts_spelled hn hPX (F := fun G x k => f G x (T k ∅)) (fun G x k => t1 G x k ∅) he' hR hD hC'
  have hℓ' : ℓ = C₀ * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := by rw [hℓ, hn]
  refine ⟨fun G hG => conditions_spelled hK hb1 G (hℓ' ▸ (h1 G hG).1.some) hn hPX he' t3 t4 t5,
    fun G hG => reading_spelled G hn hPX he' t4 t5 (h2 G hG), ?_⟩
  intro 𝒰 _ ν _ S hS est hest
  obtain ⟨G, hG, h4⟩ := h3 𝒰 ν (fun y s => mult y.1 (S y s)) (measurable_mult hS) est hest
  refine ⟨G, hG, ?_⟩
  have t6 : ∀ (y : (Fin K × Fin b → Fin N) × 𝒰) s, f G y.1 (S y s) = fit ((K : ℝ) * b) G (mult y.1 (S y s)) :=
    fun y s => funext fun a => by rw [hf, fit_mult, hn]
  simp only [t1, t4, t5, t6, hPX]
  exact h4

/-- **How many preset fits are needed, every definition written out.** If a rule for `M` preset fits and an estimator are within `ε`
of the ratio with probability above `61 / 100`, for every learner that satisfies the conditions of the theorem on two more fits,
then `K + M` is at least `1 / (5 ε)`. -/
theorem preset_fits_needed_of (hH : Headline) (K : ℕ) (hK : 2 ≤ K) :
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
      1 / (5 * ε) ≤ (K : ℝ) + M := by
  obtain ⟨C₀, b₀, hC⟩ := hH K hK
  refine ⟨C₀, max b₀ 1, fun b hb M => ?_⟩
  obtain ⟨N, hN, 𝓛, h1, h2, h3⟩ := hC b ((le_max_left _ _).trans hb) M
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  refine ⟨N, Nat.pos_of_ne_zero hN.out, ?_⟩
  intro n ℓ P PX hn hℓ hP hPX f hf W hW e R he hR D C hD hC' 𝒰 _ ν _ plan hp est hest ε hε h
  subst hP
  obtain ⟨t1, t2⟩ := translate hn hf hW
  have he' : ∀ G x B i, e G x B i = (look K b G).loss x i B := fun G x B i => by rw [he, t1, t2]; rfl
  obtain ⟨t3, t4, t5⟩ := parts_spelled hn hPX (F := fun G x k => f G (W x k ∅)) (fun G x k => by rw [t1, t2]) he' hR hD hC'
  have hℓ' : ℓ = C₀ * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := by rw [hℓ, hn]
  obtain ⟨G, hG, h4⟩ := h3 𝒰 ν plan hp est hest
  have h5 := h G (conditions_spelled hK hb1 G (hℓ' ▸ (h1 G hG).1.some) hn hPX he' t3 t4 t5)
  simp only [t1, t2, t4, t5, hPX] at h5
  have hr : (0 : ℝ) < (K : ℝ) + M := by
    have h6 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  exact near_excludes_far hr hε (((hest.comp (measurable_seen_of G hp)).sub_const _).abs) h4 h5

end BlindFit
