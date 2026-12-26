import OpenPrice.Limit
/-! # The theorems once more with every definition written out

No definition of the library occurs in the statements `open_price_spelled` and `open_price_limit_spelled`. There are `K` folds
of size `b`; a sample is `x : Fin K × Fin b → (features, label)`, features are `(x₀, x', (x_1, …, x_p))`; the adapter has
`h` hidden layers, `h ≥ 1` and `2 h + 2 ≤ K`; `gradient` is the gradient of Mathlib, `gaussianReal 0 1` the standard normal
law. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

section Dictionary
variable {K b p h : ℕ} {η : ℝ} {ω : Fin h → ℝ} {f : Par p h → Feat p → ℝ}
  {Tr : (Pt K b → Feat p × ℝ) → Fin K → Par p h → ℝ} {θ : (Pt K b → Feat p × ℝ) → Fin K → ℕ → Par p h}

/-- Parameters that satisfy the equations of gradient descent are those of `fit`. -/
lemma fit_of_eq (hK : 1 ≤ K)
    (hf : ∀ (ϑ : Par p h) (x : Feat p), f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, (∏ l, ϑ (some (u, l))) * x.2.2 u)
    (hTr : ∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
      / (((K : ℝ) - 1) * b))
    (h0 : ∀ x k, θ x k 0 none = 0) (h1 : ∀ x k u, θ x k 0 (some (u, 0)) = 0)
    (h2 : ∀ x k u l, θ x k 0 (some (u, Fin.succ l)) = ω l)
    (hθ : ∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) (x : Pt K b → Feat p × ℝ) (k : Fin K) :
    θ x k 2 = fit η ω (trainSet x k) := by
  have hKr : (((K - 1) * b : ℕ) : ℝ) = ((K : ℝ) - 1) * b := by
    rw [Nat.cast_mul, Nat.cast_sub hK, Nat.cast_one]
  have ef : f = predict := funext fun ϑ => funext fun x => hf ϑ x
  have eT : Tr x k = trainLoss (trainSet x k) := funext fun ϑ => by
    unfold trainLoss
    rw [hTr, card_trainSet', hKr, ef]
    unfold trainSet
    rw [Multiset.map_map]
    rfl
  have e0 : θ x k 0 = start p ω := by
    ext i
    rcases i with _ | ⟨u, l⟩
    · rw [h0]; rfl
    · refine Fin.cases ?_ (fun l => ?_) l
      · rw [h1]; rfl
      · rw [h2]; rfl
  have s1 : θ x k 1 = gdStep η (trainSet x k) (start p ω) := by
    have := hθ x k 0
    rw [e0, eT] at this
    exact this
  have := hθ x k 1
  rw [s1, eT] at this
  exact this

/-- Objects that satisfy the written-out equations are those of the library. -/
lemma dict (hK : 1 ≤ K) {g e : (Pt K b → Feat p × ℝ) → Pt K b → ℝ}
    {R : Measure (Feat p × ℝ) → (Pt K b → Feat p × ℝ) → Fin K → ℝ} {T : Measure (Feat p × ℝ) → (Pt K b → Feat p × ℝ) → ℝ}
    {D C : Measure (Feat p × ℝ) → ℝ}
    (hf : ∀ (ϑ : Par p h) (x : Feat p), f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, (∏ l, ϑ (some (u, l))) * x.2.2 u)
    (hTr : ∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
      / (((K : ℝ) - 1) * b))
    (h0 : ∀ x k, θ x k 0 none = 0) (h1 : ∀ x k u, θ x k 0 (some (u, 0)) = 0)
    (h2 : ∀ x k u l, θ x k 0 (some (u, Fin.succ l)) = ω l)
    (hθ : ∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t))
    (hg : ∀ x i, g x i = f (θ x i.1 2) (x i).1) (he : ∀ x i, e x i = ((x i).2 - g x i) ^ 2)
    (hR : ∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k 2) s.1) ^ 2 ∂P) (hT : ∀ P x, T P x = (∑ k, R P x k) / K)
    (hD : ∀ P, D P = (∑ i, ∫ x, (e x i - R P x i.1) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b))
    (hC : ∀ P, C P = (∑ i, ∑ j, if i.1 = j.1 then 0 else
      ∫ x, (e x i - R P x i.1) * (e x j - R P x j.1) ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) :
    g = heldOut η ω ∧ (∀ x, e x = lossTable (openRule p η ω) x) ∧ T = Rbar (openRule p η ω) ∧
      D = Dn K b (openRule p η ω) ∧ C = Cn K b (openRule p η ω) ∧
      ∀ x k s, f (θ x k 2) s = predict (fit η ω (trainSet x k)) s := by
  have ef : f = predict := funext fun ϑ => funext fun x => hf ϑ x
  have e2 := fit_of_eq hK hf hTr h0 h1 h2 hθ
  have eg : g = heldOut η ω := funext fun x => funext fun i => by rw [hg, e2, ef]; rfl
  have ee : ∀ x, e x = lossTable (openRule p η ω) x := fun x => funext fun i => by rw [he, eg]; rfl
  have eR : ∀ P x k, R P x k = foldRisk (openRule p η ω) P x k := fun P x k => by rw [hR, e2, ef]; rfl
  exact ⟨eg, ee, funext fun P => funext fun x => by rw [hT]; simp only [eR]; rfl,
    funext fun P => by rw [hD]; simp only [ee, eR]; rfl, funext fun P => by rw [hC]; simp only [ee, eR]; rfl,
    fun x k s => by rw [ef, e2]⟩

end Dictionary

/-- The normal quantile is determined by its value. -/
lemma eq_zq {α z : ℝ} (hα : 0 < α) (hα1 : α < 1) (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2) : z = zq (α / 2) :=
  Phi_strictMono.injective (hz.trans (Phi_zq (by linarith) (by linarith)).symm)

/-- **Fixed number of data points, every definition written out.** The number `(K-1)b · C((K-2)b, 2h) / C((K-1)b, 2h+1)` is
called `r`; for `K` even and `h = K/2 - 1` it is the largest value of `C / D` for any learning rule. -/
theorem open_price_spelled.{w} (K b h : ℕ) (hb : 1 ≤ b) (hh : 1 ≤ h) (hK : 2 * h + 2 ≤ K) (α ε z r : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    -- `z` is the normal quantile
    (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hr : r = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (2 * h) / ((K - 1) * b).choose (2 * h + 1)) :
    ∃ (Λ δ : ℝ) (p₀ : ℕ), 0 < Λ ∧ 0 < δ ∧ ∀ p : ℕ, p₀ ≤ p →
    -- a step size, the scales of a public starting point and two families of laws of a pair (features, label)
    ∃ (η : ℝ) (ω : Fin h → ℝ) (PE PH : ℝ → Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ)), 0 < η ∧ (∀ l, 0 < ω l) ∧
      (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
        (PE ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)) ∧
    ∀ (f : EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ × ℝ × (Fin p → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ)
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℕ → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))))
      (g e : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (D C : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ),
      -- the predictor: a fixed base score, one trainable weight, a diagonal linear adapter with `h + 1` layers
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, (∏ l, ϑ (some (u, l))) * x.2.2 u) →
      -- training loss of fold `k`: average squared loss on the other folds
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- public deterministic starting point: all weights `0`, hidden layers `ω`
      (∀ x k, θ x k 0 none = 0) → (∀ x k u, θ x k 0 (some (u, 0)) = 0) →
      (∀ x k u l, θ x k 0 (some (u, Fin.succ l)) = ω l) →
      -- full-batch gradient descent
      (∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) →
      -- held-out predictions and losses after two steps
      (∀ x i, g x i = f (θ x i.1 2) (x i).1) → (∀ x i, e x i = ((x i).2 - g x i) ^ 2) →
      -- risk of the model of fold `k`; the target is the average of the `K` risks
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k 2) s.1) ^ 2 ∂P) → (∀ P x, T P x = (∑ k, R P x k) / K) →
      -- within-fold variance and cross-fold covariance of the centred losses
      (∀ P, D P = (∑ i, ∫ x, (e x i - R P x i.1) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ P, C P = (∑ i, ∑ j, if i.1 = j.1 then 0 else
        ∫ x, (e x i - R P x i.1) * (e x j - R P x j.1) ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ ϑ, C (PE ϑ) = 0 ∧ 0 < D (PE ϑ)) ∧ (∀ ϑ, |ϑ| ≤ Λ → 0 < D (PH ϑ) ∧ |C (PH ϑ) / D (PH ϑ) - r| ≤ ε) ∧
      -- on both families all `K` classifiers `sign f_k` have accuracy at least `1 - ε` with probability at least `1 - ε`
      (∀ ϑ, |ϑ| ≤ Λ →
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | ∀ k, 1 - ε ≤ (PE ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real {x | ∀ k, 1 - ε ≤ (PH ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}}) ∧
      -- every confidence set computed from all labels, all held-out predictions and an independent seed pays
      (∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set (((Fin K × Fin b → ℝ) × (Fin K × Fin b → ℝ) × 𝒰) × ℝ)), MeasurableSet S →
        (∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PH ϑ).prod ν).real
          {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PH ϑ) w.1) ∈ S}) →
        ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + r) - ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), r) ∈ S}
              ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) := by
  obtain ⟨Λ, δ, p₀, hΛ, hδ, H⟩ := open_price.{w} (K := K) (q := 2 * h + 1) hb ⟨h, rfl⟩ (by omega) (by omega) hα hα1 hε
  rw [show (2 * h + 1 - 1) / 2 = h by omega, show 2 * h + 1 - 1 = 2 * h by omega, ← hr] at H
  refine ⟨Λ, δ, p₀, hΛ, hδ, fun p hp => ?_⟩
  obtain ⟨η, ω, PE, PH, hη, hω, h1, h2, h3, h4, h5⟩ := H p hp
  refine ⟨η, ω, PE, PH, hη, hω, h1, ?_⟩
  intro f Tr θ g e R T D C hf hTr t0 t1 t2 hθ hg he hR hT hD hC
  obtain ⟨rfl, -, rfl, rfl, rfl, ea⟩ := dict (by omega) hf hTr t0 t1 t2 hθ hg he hR hT hD hC
  rw [eq_zq hα hα1 hz]
  simp only [ea]
  exact ⟨h2, h3, h4, h5⟩

/-- **Many data points, every definition written out.** `z` is the normal quantile and `μ = (2h+1) ((K-2)/(K-1))^{2h}`, which is
`μ_K = (K-1) ((K-2)/(K-1))^{K-2}` when `2h + 1` is the largest odd number below `K` (`factor_top`). The interval with multiplier
`t` is `m x ± t √(v x / n)`, where `m x` is the average of the held-out losses, `v x` the average of the sample variances
inside the folds and `n = K b`; its length is `2 t √(v x / n)`. -/
theorem open_price_limit_spelled.{w} (K h : ℕ) (hh : 1 ≤ h) (hK : 2 * h + 2 ≤ K) (α ε z μ : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hμ : μ = (2 * (h : ℝ) + 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (2 * h)) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ (Λ δ : ℝ) (p₀ : ℕ), 0 < Λ ∧ 0 < δ ∧ ∀ p : ℕ, p₀ ≤ p →
    -- a step size, the scales of a public starting point and two families of laws of a pair (features, label)
    ∃ (η : ℝ) (ω : Fin h → ℝ) (PE PH : ℝ → Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ)), 0 < η ∧ (∀ l, 0 < ω l) ∧
      (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
        (PE ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) ∧
        (PH ϑ).map Prod.snd = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)) ∧
    ∀ (f : EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ × ℝ × (Fin p → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ)
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℕ → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))))
      (g e : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (m v : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (D C : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ),
      -- the predictor: a fixed base score, one trainable weight, a diagonal linear adapter with `h + 1` layers
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, (∏ l, ϑ (some (u, l))) * x.2.2 u) →
      -- training loss of fold `k`: average squared loss on the other folds
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- public deterministic starting point: all weights `0`, hidden layers `ω`
      (∀ x k, θ x k 0 none = 0) → (∀ x k u, θ x k 0 (some (u, 0)) = 0) →
      (∀ x k u l, θ x k 0 (some (u, Fin.succ l)) = ω l) →
      -- full-batch gradient descent
      (∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) →
      -- held-out predictions and losses after two steps, their average, and the variance estimate
      (∀ x i, g x i = f (θ x i.1 2) (x i).1) → (∀ x i, e x i = ((x i).2 - g x i) ^ 2) →
      (∀ x, m x = (∑ i, e x i) / ((K : ℝ) * b)) →
      (∀ x, v x = (∑ k : Fin K, ∑ i : Fin b, (e x (k, i) - (∑ j : Fin b, e x (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))) →
      -- risk of the model of fold `k`; the target is the average of the `K` risks
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k 2) s.1) ^ 2 ∂P) → (∀ P x, T P x = (∑ k, R P x k) / K) →
      -- within-fold variance and cross-fold covariance of the centred losses
      (∀ P, D P = (∑ i, ∫ x, (e x i - R P x i.1) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ P, C P = (∑ i, ∑ j, if i.1 = j.1 then 0 else
        ∫ x, (e x i - R P x i.1) * (e x j - R P x j.1) ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) →
      (∀ ϑ, C (PE ϑ) = 0 ∧ 0 < D (PE ϑ)) ∧ (∀ ϑ, |ϑ| ≤ Λ → 0 < D (PH ϑ) ∧ |C (PH ϑ) / D (PH ϑ) - μ| ≤ ε) ∧
      -- on both families all `K` classifiers `sign f_k` have accuracy at least `1 - ε` with probability at least `1 - ε`
      (∀ ϑ, |ϑ| ≤ Λ →
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real {x | ∀ k, 1 - ε ≤ (PE ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}} ∧
        1 - ε ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real {x | ∀ k, 1 - ε ≤ (PH ϑ).real {s | 0 < s.2 * f (θ x k 2) s.1}}) ∧
      -- (i) the textbook interval is right on the easy family: coverage and expected width
      (∀ ϑ, |ϑ| ≤ Λ → |(Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))} - (1 - α)| ≤ ε ∧
        ENNReal.ofReal ((1 - ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b))))
          ≤ ∫⁻ x, ENNReal.ofReal (2 * z * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PE ϑ) ∧
        ∫⁻ x, ENNReal.ofReal (2 * z * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PE ϑ)
          ≤ ENNReal.ofReal (2 * z * √(D (PE ϑ) / ((K : ℝ) * b)))) ∧
      -- (ii) it covers too rarely on every member of the hard family
      (∀ ϑ, |ϑ| ≤ Λ → |(Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ z * √(v x / ((K : ℝ) * b))}
          - (2 * (gaussianReal 0 1).real (Set.Iic (z / √(1 + μ))) - 1)| ≤ ε) ∧
      -- (iii) every confidence set computed from all labels, all held-out predictions and an independent seed pays
      (∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set (((Fin K × Fin b → ℝ) × (Fin K × Fin b → ℝ) × 𝒰) × ℝ)), MeasurableSet S →
        (∀ ϑ, |ϑ| ≤ Λ → 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => PH ϑ).prod ν).real
          {w | ((fun i => (w.1 i).2, g w.1, w.2), T (PH ϑ) w.1) ∈ S}) →
        ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + μ) - ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((fun i => (w.1 i).2, g w.1, w.2), r) ∈ S}
              ∂((Measure.pi fun _ : Fin K × Fin b => PE ϑ).prod ν)) ∧
      -- (iv) this price is enough: coverage on both families, and expected width there
      ∀ ϑ, |ϑ| ≤ Λ →
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PE ϑ).real
          {x | |m x - T (PE ϑ) x| ≤ (√(1 + μ) + ε) * z * √(v x / ((K : ℝ) * b))} ∧
        1 - α ≤ (Measure.pi fun _ : Fin K × Fin b => PH ϑ).real
          {x | |m x - T (PH ϑ) x| ≤ (√(1 + μ) + ε) * z * √(v x / ((K : ℝ) * b))} ∧
        ∫⁻ x, ENNReal.ofReal (2 * ((√(1 + μ) + ε) * z) * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PE ϑ)
          ≤ ENNReal.ofReal ((√(1 + μ) + ε) * (2 * z * √(D (PE ϑ) / ((K : ℝ) * b)))) ∧
        ∫⁻ x, ENNReal.ofReal (2 * ((√(1 + μ) + ε) * z) * √(v x / ((K : ℝ) * b))) ∂(Measure.pi fun _ : Fin K × Fin b => PH ϑ)
          ≤ ENNReal.ofReal ((√(1 + μ) + ε) * (2 * z * √(D (PH ϑ) / ((K : ℝ) * b)))) := by
  have hμ' : μ = depthLim K (2 * h + 1) := by
    rw [hμ]; unfold depthLim; rw [show 2 * h + 1 - 1 = 2 * h by omega]; push_cast; ring
  obtain ⟨b₀, H⟩ := open_price_limit.{w} (K := K) (q := 2 * h + 1) ⟨h, rfl⟩ (by omega) (by omega) hα hα1 hε hμ'
  rw [show (2 * h + 1 - 1) / 2 = h by omega] at H
  refine ⟨b₀ + 1, fun b hb => ?_⟩
  obtain ⟨Λ, δ, p₀, hΛ, hδ, H1⟩ := H b (by omega)
  refine ⟨Λ, δ, p₀, hΛ, hδ, fun p hp => ?_⟩
  obtain ⟨η, ω, PE, PH, hη, hω, h1, h2, h3, h4, h5⟩ := H1 p hp
  refine ⟨η, ω, PE, PH, hη, hω, h1, ?_⟩
  intro f Tr θ g e m v R T D C hf hTr t0 t1 t2 hθ hg he hm hv hR hT hD hC
  obtain ⟨rfl, ee, rfl, rfl, rfl, ea⟩ := dict (by omega) hf hTr t0 t1 t2 hθ hg he hR hT hD hC
  obtain rfl : m = fun x => Rhat (lossTable (openRule p η ω) x) := funext fun x => by rw [hm, ee]; rfl
  obtain rfl : v = fun x => Dhat (lossTable (openRule p η ω) x) := funext fun x => by rw [hv]; simp only [ee]; rfl
  simp only [plainWidth, ← eq_zq hα hα1 hz] at h5
  have i1 := fun ϑ => (h1 ϑ).1
  have i2 := fun ϑ => (h1 ϑ).2.1
  -- the intervals do not use the seed
  obtain ⟨c1, c2, -, c4⟩ := h5 PUnit (Measure.dirac PUnit.unit)
  simp only [ival_cover (K := K) (show 1 ≤ b by omega), lpWidth_ival] at c1 c2 c4
  simp only [ea]
  exact ⟨h2, h3, h4, c1, c2, fun 𝒰 _ ν _ => (h5 𝒰 ν).2.2.1, c4⟩

/-- The equations in the two theorems above can be met for every step size and every starting point: they define their
left-hand sides one after the other. So the statements are about objects that exist (and `dict` shows that there is only one
choice of the predictions, losses, risks and moments). -/
theorem spelled_objects (K b p h : ℕ) (η : ℝ) (ω : Fin h → ℝ) :
    ∃ (f : EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ × ℝ × (Fin p → ℝ) → ℝ)
      (Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))) → ℝ)
      (θ : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℕ → EuclideanSpace ℝ (Option (Fin p × Fin (h + 1))))
      (g e : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K × Fin b → ℝ)
      (m v : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (R : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → ℝ)
      (T : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ)
      (D C : Measure ((ℝ × ℝ × (Fin p → ℝ)) × ℝ) → ℝ),
      (∀ ϑ x, f ϑ x = x.1 + ϑ none * x.2.1 + ∑ u, (∏ l, ϑ (some (u, l))) * x.2.2 u) ∧
      (∀ x k ϑ, Tr x k ϑ = (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - f ϑ (x i).1) ^ 2)
        / (((K : ℝ) - 1) * b)) ∧
      (∀ x k, θ x k 0 none = 0) ∧ (∀ x k u, θ x k 0 (some (u, 0)) = 0) ∧
      (∀ x k u l, θ x k 0 (some (u, Fin.succ l)) = ω l) ∧
      (∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) ∧
      (∀ x i, g x i = f (θ x i.1 2) (x i).1) ∧ (∀ x i, e x i = ((x i).2 - g x i) ^ 2) ∧
      (∀ x, m x = (∑ i, e x i) / ((K : ℝ) * b)) ∧
      (∀ x, v x = (∑ k : Fin K, ∑ i : Fin b, (e x (k, i) - (∑ j : Fin b, e x (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))) ∧
      (∀ P x k, R P x k = ∫ s, (s.2 - f (θ x k 2) s.1) ^ 2 ∂P) ∧ (∀ P x, T P x = (∑ k, R P x k) / K) ∧
      (∀ P, D P = (∑ i, ∫ x, (e x i - R P x i.1) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b)) ∧
      ∀ P, C P = (∑ i, ∑ j, if i.1 = j.1 then 0 else
        ∫ x, (e x i - R P x i.1) * (e x j - R P x j.1) ∂Measure.pi fun _ : Fin K × Fin b => P) / ((K : ℝ) * b) := by
  let Tr : (Fin K × Fin b → (ℝ × ℝ × (Fin p → ℝ)) × ℝ) → Fin K → Par p h → ℝ := fun x k ϑ =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin K × Fin b => i.1 ≠ k), ((x i).2 - predict ϑ (x i).1) ^ 2) / (((K : ℝ) - 1) * b)
  exact ⟨predict, Tr, fun x k t => Nat.rec (start p ω) (fun _ ϑ => ϑ - η • gradient (Tr x k) ϑ) t, _, _, _, _, _, _, _, _,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- With the largest admissible number of layers the constant is `μ_K`. -/
theorem factor_top (K h : ℕ) (hK : 4 ≤ K) (h2 : 2 * h + 1 = K - 2 ∨ 2 * h + 1 = K - 1) :
    (2 * (h : ℝ) + 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (2 * h) = ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2) := by
  have := depthLim_top (K := K) (by omega) h2
  unfold depthLim muLim at this
  rw [← this, show 2 * h + 1 - 1 = 2 * h by omega]; push_cast; ring

/-- Five folds, two layers: the factor is `1.639…`. -/
theorem factor_five : (1.639 : ℝ) < √(1 + (2 * (1 : ℝ) + 1) * ((5 - 2) / (5 - 1)) ^ (2 * 1)) ∧
    √(1 + (2 * (1 : ℝ) + 1) * ((5 - 2) / (5 - 1)) ^ (2 * 1)) < 1.640 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Ten folds, five layers: the factor is `2.123…`. -/
theorem factor_ten : (2.123 : ℝ) < √(1 + (2 * (4 : ℝ) + 1) * ((10 - 2) / (10 - 1)) ^ (2 * 4)) ∧
    √(1 + (2 * (4 : ℝ) + 1) * ((10 - 2) / (10 - 1)) ^ (2 * 4)) < 2.124 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Ten folds, two layers: the factor is `1.835…`. -/
theorem factor_ten_two_layers : (1.835 : ℝ) < √(1 + (2 * (1 : ℝ) + 1) * ((10 - 2) / (10 - 1)) ^ (2 * 1)) ∧
    √(1 + (2 * (1 : ℝ) + 1) * ((10 - 2) / (10 - 1)) ^ (2 * 1)) < 1.836 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

end OpenPrice
