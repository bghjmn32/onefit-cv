import BlindFit.AParts
import OneFit.FTwoLine
/-! # The dividing line, every definition written out -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open BlindFit (Tab look unifPt fit rows)

namespace OneFit
namespace BlkF
variable {N K b : ℕ}

/-- The reading from one more fit, written with the losses. The additional model is `g y`; its loss at the point `a` is `sin (g y a)`. -/
theorem one_reading_spelled (hb : 1 ≤ b) (hK : 1 ≤ K) (G : Tab N) {B : ℝ → ℝ} {m : ℝ} {PX : Measure (Fin K × Fin b → Fin N)}
    (hm : m = (K : ℝ) * b) (hPX : PX = CVNet.sampleLaw K b (unifPt N))
    {f : (Fin N → Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ} {W : (Fin K × Fin b → Fin N) → Fin K → Finset (Fin K × Fin b) → Fin N → ℝ}
    {e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ}
    {D C : (Fin N → Fin N → ℝ) → ℝ} (hf : ∀ G w, f G w = fit ((K : ℝ) * b) G w) (hW : ∀ x k B, W x k B = rows x k B)
    (he : ∀ G x B i, e G x B i = (look K b G).loss x i B)
    (hD : ∀ G, D G = (look K b G).Dn (unifPt N)) (hC : ∀ G, C G = (look K b G).Cn (unifPt N))
    (H : ∀ k q : Fin K, k ≠ q → ∀ (U : (Fin K × Fin b → Fin N) → ℝ), (U = foldVar (look K b G) k ∨ U = withinOff (look K b G) q
      ∨ U = (look K b G).Dhat) → ∀ t : ℝ, 0 < t → ((CVNet.sampleLaw K b (unifPt N)).prod (dice b)).real
        {y | t < |Cone (look K b G) (1 / 2) 1 (size K b) k q y.1 y.2 / U y.1
          - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} ≤ B t) :
    ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (μ : Measure ((Fin K × Fin b → Fin N) × (Fin b → ℝ)))
      (p : (Fin K × Fin b → Fin N) → Fin b → ℝ) (S : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → Finset (Fin b))
      (g : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → Fin N → ℝ) (Ch : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → ℝ)
      (V : (Fin K × Fin b → Fin N) → Fin K → ℝ),
      h = ⌈m ^ (4 / 5 : ℝ)⌉₊ →
      (μ = PX.prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      (∀ x i, p x i = h * (2 + e G x ∅ (k, i)) / (3 * b)) →
      (∀ y, S y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      (∀ y, g y = f G (W y.1 q ({k} ×ˢ S y))) →
      (∀ y, Ch y = 3 * ((K : ℝ) - 1) * b / h * ((∑ i, e G y.1 ∅ (k, i)) / b
        + (∑ i ∈ S y, (Real.sin (g y (y.1 (k, i))) - e G y.1 ∅ (k, i)) / p y.1 i) / b
        - (∑ j, Real.sin (g y (y.1 (q, j)))) / b)) →
      (∀ x l, V x l = (∑ i, (e G x ∅ (l, i) - (∑ j, e G x ∅ (l, j)) / b) ^ 2) / ((b : ℝ) - 1)) →
      ∀ t : ℝ, 0 < t →
        μ.real {y | t < |Ch y / V y.1 k - C G / D G|} ≤ B t ∧
        μ.real {y | t < |Ch y / ((∑ l ∈ univ.erase q, V y.1 l) / ((K : ℝ) - 1)) - C G / D G|} ≤ B t ∧
        μ.real {y | t < |Ch y / ((∑ l, V y.1 l) / K) - C G / D G|} ≤ B t := by
  intro k q hkq h μ p S g Ch V hh hμ hp hS hg hCh hV t ht
  subst hm hPX
  have h3 := H k q hkq _ (Or.inl rfl) t ht
  have h2 := H k q hkq _ (Or.inr (Or.inl rfl)) t ht
  have h1 := H k q hkq _ (Or.inr (Or.inr rfl)) t ht
  set A := look K b G with hA
  have hh' : h = size K b := hh
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hh0 : (0 : ℝ) < h := by
    rw [hh']
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (size_ge K b)
  have he' : ∀ x B i, e G x B i = A.loss x i B := he G
  simp only [he'] at hp hCh hV
  have a1 : ∀ x i, incls A (1 / 2) 1 (size K b) k x i = p x i := fun x i => by
    rw [hp, ← hh']; unfold incls incl slope base
    field_simp
    ring
  have a2 : ∀ y, EchoFit.pick (incls A (1 / 2) 1 (size K b) k y.1) y.2 = S y := fun y => by
    rw [hS]; unfold EchoFit.pick; simp only [a1]
  have a3 : ∀ y a, Real.sin (g y a) = A.φ y.1 q ((S y).map (EchoFit.emb k)) a := fun y a => by
    rw [hg, hf, hW, Finset.singleton_product]; rfl
  have e7 : ∀ y : (Fin K × Fin b → Fin N) × (Fin b → ℝ), Cone A (1 / 2) 1 (size K b) k q y.1 y.2 = Ch y := by
    intro y
    unfold Cone
    simp only [a2]
    rw [hCh]
    unfold reading
    have b1 : ∀ i, incl (1 / 2) 1 b (size K b) (A.loss y.1 (k, i) ∅) = p y.1 i := fun i => a1 y.1 i
    have b2 : ∀ j, EchoFit.cross A y.1 q k (S y) j = Real.sin (g y (y.1 (q, j))) := fun j => (a3 y _).symm
    have b3 : ∀ i, back A y.1 q k (S y) i = Real.sin (g y (y.1 (k, i))) := fun i => (a3 y _).symm
    have b4 : ((K : ℝ) - 1) / slope (1 / 2) 1 b (size K b) = 3 * ((K : ℝ) - 1) * b / h := by
      rw [← hh']; unfold slope base; field_simp; ring
    simp only [b1, b2, b3, b4]
    ring
  have e5 : ∀ x, A.Dhat x = (∑ l, V x l) / K := fun x => by simp only [hV]; rfl
  have e6 : ∀ x, withinOff A q x = (∑ l ∈ univ.erase q, V x l) / ((K : ℝ) - 1) := fun x => by simp only [hV]; rfl
  have e9 : ∀ x, foldVar A k x = V x k := fun x => by rw [hV]; rfl
  have e8 : (CVNet.sampleLaw K b (unifPt N)).prod (dice b) = μ := hμ.symm
  rw [hD, hC]
  simp only [e5, e7, e8] at h1
  simp only [e6, e7, e8] at h2
  simp only [e9, e7, e8] at h3
  exact ⟨h3, h2, h1⟩

end BlkF

open BlkF

/-- **The dividing line, every definition written out.** One class of learners is chosen for a bound `M₀`. (a) After a look at the
held-out losses of fold `k`, one fit gives the ratio of the two parts of the variance, for every learner of the class. The first statement of
(a) uses the model of fold `k` and this fit only, so two fits in total are enough. The second statement does not use the model of fold
`q`, so the last of `K` fits can take this place. (b) If all training sets are fixed before a model has been seen, `K` fold models and up to
`M₀` further models are not enough. -/
theorem one_fit_line_spelled (K : ℕ) (hK : 2 ≤ K) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M₀ : ℕ,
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
    -- **Conditions.** For every learner of the class `D G` is at least `1 / 4`, and `D G + C G` is the variance of the
    -- cross-validation error, scaled by `n`, and at least `1 / 4`. With probability at least `1 - 1 / n⁸`, after any set `B` of at
    -- most `b` points has been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and the tables of first-order
    -- and second-order changes have operator norm at most `ℓ`
    (∀ G ∈ 𝓛, 1 / 4 ≤ D G ∧ D G + C G = n * ∫ x, ((∑ i, e G x ∅ i) / n - (∑ k, R G x k) / K) ^ 2 ∂PX ∧ 1 / 4 ≤ D G + C G ∧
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
    -- **(a) One fit chosen after a look, for every learner of the class.** One outcome `y` consists of the data and of an independent
    -- uniform number for each point of fold `k`
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (μ : Measure ((Fin K × Fin b → Fin N) × (Fin b → ℝ)))
      (p : (Fin K × Fin b → Fin N) → Fin b → ℝ) (S : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → Finset (Fin b))
      (g : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → Fin N → ℝ) (Ch : (Fin K × Fin b → Fin N) × (Fin b → ℝ) → ℝ)
      (V : (Fin K × Fin b → Fin N) → Fin K → ℝ),
      h = ⌈n ^ (4 / 5 : ℝ)⌉₊ →
      (μ = PX.prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the look: the point `i` of fold `k` enters the group `S` with a probability that grows linearly with its held-out loss
      (∀ x i, p x i = h * (2 + e G x ∅ (k, i)) / (3 * b)) →
      (∀ y, S y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the one fit: the model `g y` is trained on the data outside fold `q` without the group `S`
      (∀ y, g y = f G (W y.1 q ({k} ×ˢ S y))) →
      -- the reading: the loss of `g` on fold `q` is compared with its loss on the group `S`, weighted by the inverse probabilities
      -- and corrected with the old losses of fold `k`. The model `f G (W y.1 q ∅)` is not used
      (∀ y, Ch y = 3 * ((K : ℝ) - 1) * b / h * ((∑ i, e G y.1 ∅ (k, i)) / b
        + (∑ i ∈ S y, (Real.sin (g y (y.1 (k, i))) - e G y.1 ∅ (k, i)) / p y.1 i) / b
        - (∑ j, Real.sin (g y (y.1 (q, j)))) / b)) →
      -- `V x l`: sample variance of the held-out losses of fold `l`
      (∀ x l, V x l = (∑ i, (e G x ∅ (l, i) - (∑ j, e G x ∅ (l, j)) / b) ^ 2) / ((b : ℝ) - 1)) →
      -- the quotient of `Ch` and a sample variance is close to `C G / D G`. The first statement uses the sample variance of fold `k`, so
      -- the only models are that of fold `k` and `g`: two models are trained in total. The second statement uses the average over the
      -- folds other than `q`: `K` models in total. The third one uses the average over all folds: `K + 1` models in total
      ∀ t : ℝ, 0 < t →
        μ.real {y | t < |Ch y / V y.1 k - C G / D G|}
          ≤ C₀ * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t) ∧
        μ.real {y | t < |Ch y / ((∑ l ∈ univ.erase q, V y.1 l) / ((K : ℝ) - 1)) - C G / D G|}
          ≤ C₀ * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t) ∧
        μ.real {y | t < |Ch y / ((∑ l, V y.1 l) / K) - C G / D G|}
          ≤ C₀ * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t)) ∧
    -- **(b) `K` fold models and `M` more fits, for any `M` up to `M₀`, whose training sets are fixed before any model is seen.**
    -- `y = (x, coins)`. The rule `plan` chooses the training sets from the data and the coins, as arbitrary real multiplicities. The
    -- estimator `est` sees the data, the coins, the `K` models of the folds and the `M` further models. For some learner of the class it
    -- misses `C G / D G` by at least `1 / (5 (K + M))` with probability at least `39 / 100`
    ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (Fin K × Fin b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((Fin K × Fin b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ (PX.prod ν).real {y | 1 / (5 * ((K : ℝ) + M))
        ≤ |est (y, fun k => f G (W y.1 k ∅), fun s => f G (plan y s)) - C G / D G|} := by
  obtain ⟨C₀, b₀, hC⟩ := line_with_two_fits hK (s := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C₀, max b₀ 1, fun b hb M₀ => ?_⟩
  obtain ⟨N, hN, 𝓛, h0, h1, h2, h3⟩ := hC b ((le_max_left _ _).trans hb) M₀
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  refine ⟨N, 𝓛, Nat.pos_of_ne_zero hN.out, ?_⟩
  intro n ℓ P PX hn hℓ hP hPX f hf W hW e R he hR D C hD hC'
  subst hP
  obtain ⟨t1, t2⟩ := BlindFit.BlkA.translate hn hf hW
  have he' : ∀ G x B i, e G x B i = (look K b G).loss x i B := fun G x B i => by rw [he, t1, t2]; rfl
  obtain ⟨t3, t4, t5⟩ := BlindFit.BlkA.parts_spelled hn hPX (F := fun G x k => f G (W x k ∅)) (fun G x k => by rw [t1, t2]) he' hR hD hC'
  have hℓ' : ℓ = C₀ * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := by rw [hℓ, hn]
  refine ⟨fun G hG => ⟨(h0 G hG).trans_eq (t4 G).symm, BlindFit.BlkA.conditions_spelled hK hb1 G (hℓ' ▸ (h1 G hG).1.some) hn hPX he'
    t3 t4 t5⟩, fun G hG => ?_, ?_⟩
  · refine one_reading_spelled hb1 (by omega) G
      (B := fun t => C₀ * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t)) hn hPX t1 t2 he' t4 t5 ?_
    subst hn
    exact h2 G hG
  · intro M hM 𝒰 _ ν _ plan hp est hest
    obtain ⟨G, hG, h4⟩ := h3 M hM 𝒰 ν plan hp est hest
    refine ⟨G, hG, ?_⟩
    simp only [t1, t2, t4, t5, hPX]
    exact h4

end OneFit
