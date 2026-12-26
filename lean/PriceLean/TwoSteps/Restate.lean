import PriceLean.TwoSteps.Corollaries
/-! # The two-step theorem in explicit notation, and once more with every definition written out -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TwoStepNetwork
open PriceOfTable

/-- **Two gradient steps of a deep linear network.** `K ≥ 2` folds of size `b ≥ 1`, `L = (K-1) b`, and `q` is the odd
number among `K-2` and `K-1`. The network `f(x) = a · w_h ⋯ w_1 · x` has `h = (q-1)/2` hidden layers. Every fold starts
at `a = 0`, `w_l = ω_l` and takes two full-batch gradient steps, with one step size `η` for all parameters, on the average
squared loss; the same squared loss scores the held-out points. There are `η > 0` and `ω_l > 0`, depending on `K` and `b`
only, such that for all laws of uncorrelated signs `(x, y)` (for instance two independent fair coins, or `x = 1` and a fair
coin `y`), `D > 0` and `C = (L C((K-2)b, q-1) / C(L, q)) D`. For even `K` the factor is `μ_{K,b}`. -/
theorem two_steps_network {K b q : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    (∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧
      ∀ (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P], SignData P →
        0 < Dn K b (twoStepRule η (start ω)) P ∧
        Cn K b (twoStepRule η (start ω)) P
          = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q
            * Dn K b (twoStepRule η (start ω)) P) ∧
    (Even K → (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q = mu K b) := by
  obtain ⟨j, hj⟩ := hq
  have e0 : (q - 1) / 2 = j := by omega
  have e1 : q - 1 = 2 * j := by omega
  constructor
  · have hh : 2 * j + 1 ≤ (K - 1) * b := by
      have := Nat.le_mul_of_pos_right (K - 1) hb
      omega
    obtain ⟨η, ω, h3, h4, -, H⟩ := two_steps_exact hK hb hh (κ := 3 / 2) (by norm_num) (by norm_num)
    rw [e0, e1, hj]
    exact ⟨η, ω, h3, h4, H⟩
  · rintro ⟨i, hi⟩
    have : q = K - 1 := by omega
    rw [mu_eq_count hK hb, this, show K - 1 - 1 = K - 2 by omega]

/-- For odd `K` the factor of `two_steps_network` (with `q = K - 2`) tends to `μ_K = (K-1) ((K-2)/(K-1))^{K-2}`; for even `K`
(with `q = K - 1`) it is `μ_{K,b}`, which has the same limit. -/
theorem two_steps_factor_tendsto {K q : ℕ} (hK : 2 ≤ K) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    Tendsto (fun b : ℕ => (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q) atTop
      (𝓝 (((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2))) := by
  change Tendsto _ _ (𝓝 (muLim K))
  obtain ⟨j, hj⟩ := hq
  rcases hqK with h | h
  · have h3 : 3 ≤ K := by omega
    have := factor_tendsto h3
    rwa [h, show K - 2 - 1 = K - 3 by omega]
  · rw [h, show K - 1 - 1 = K - 2 by omega]
    refine (mu_tendsto hK).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    exact mu_eq_count hK hb

/-- **The same theorem with every definition written out**; no definition of the library occurs in the statement. The
sample is `x : Fin K × Fin b → ℝ × ℝ`, a table of pairs (input, label); all inputs and labels are independent fair coins
with the values `1` and `-1`. `f` is the network with the parameters `θ_0 = a` (output weight) and `θ_1, …, θ_h` (hidden
weights), `Tr x k` the average squared loss on the points outside fold `k`, `θ x k t` the parameters of fold `k` after `t`
steps of gradient descent (`gradient` is the gradient of Mathlib), `J x p` the held-out loss at the point `p` minus the risk
of the model that produced it, `D` and `C` the within-fold variance and the cross-fold covariance. -/
theorem two_steps_network_spelled (K b q : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    ∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧
    ∀ (coin : Measure ℝ) (P : Measure (ℝ × ℝ)) (law : Measure (Fin K × Fin b → ℝ × ℝ)),
      coin = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) →
      P = coin.prod coin →
      law = Measure.pi (fun _ => P) →
    ∀ (f : EuclideanSpace ℝ (Fin ((q - 1) / 2 + 1)) → ℝ → ℝ)
      (Tr : (Fin K × Fin b → ℝ × ℝ) → Fin K → EuclideanSpace ℝ (Fin ((q - 1) / 2 + 1)) → ℝ)
      (θ : (Fin K × Fin b → ℝ × ℝ) → Fin K → ℕ → EuclideanSpace ℝ (Fin ((q - 1) / 2 + 1)))
      (J : (Fin K × Fin b → ℝ × ℝ) → Fin K × Fin b → ℝ) (D C : ℝ),
      -- the network, one neuron per layer
      (∀ ϑ x, f ϑ x = (∏ l, ϑ l) * x) →
      -- the training loss of fold `k`
      (∀ x k ϑ, Tr x k ϑ = (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin b => p.1 ≠ k), ((x p).2 - f ϑ (x p).1) ^ 2)
        / (((K : ℝ) - 1) * b)) →
      -- gradient descent from output weight zero and hidden weights `ω`
      (∀ x k, θ x k 0 0 = 0) → (∀ x k l, θ x k 0 (Fin.succ l) = ω l) →
      (∀ x k t, θ x k (t + 1) = θ x k t - η • gradient (Tr x k) (θ x k t)) →
      -- held-out loss after two steps minus risk
      (∀ x p, J x p = ((x p).2 - f (θ x p.1 2) (x p).1) ^ 2 - ∫ z, (z.2 - f (θ x p.1 2) z.1) ^ 2 ∂P) →
      D = (∑ p, ∫ x, J x p ^ 2 ∂law) / ((K : ℝ) * b) →
      C = (∑ p, ∑ r, if p.1 = r.1 then 0 else ∫ x, J x p * J x r ∂law) / ((K : ℝ) * b) →
      0 < D ∧ C = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q * D := by
  obtain ⟨⟨η, ω, h3, h4, H⟩, -⟩ := two_steps_network hK hb hq hqK
  refine ⟨η, ω, h3, h4, ?_⟩
  rintro coin P law rfl rfl rfl f Tr θ J D C hf hTr h0 h1 hθ hJ rfl rfl
  have hKr : (((K - 1) * b : ℕ) : ℝ) = ((K : ℝ) - 1) * b := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have eT : ∀ x k, Tr x k = trainLoss (trainSet x k) := fun x k => funext fun ϑ => by
    have h1 : Multiset.card (trainSet x k) = (K - 1) * b := by
      unfold trainSet; rw [Multiset.card_map]; exact card_outFold k
    unfold trainLoss
    rw [hTr, h1, hKr]
    unfold trainSet
    rw [Multiset.map_map]
    simp only [hf]
    rfl
  have e0 : ∀ x k, θ x k 0 = start ω := fun x k => by
    ext l
    refine Fin.cases ?_ (fun i => ?_) l
    · rw [h0]; simp [start]
    · rw [h1]; simp [start]
  have e2 : ∀ x k, θ x k 2 = gdStep η (trainSet x k) (gdStep η (trainSet x k) (start ω)) := fun x k => by
    have s1 : θ x k 1 = gdStep η (trainSet x k) (start ω) := by
      have := hθ x k 0
      rw [e0, eT] at this
      exact this
    have := hθ x k 1
    rw [s1, eT] at this
    exact this
  have eJ : ∀ x p, J x p = resid (twoStepRule η (start ω)) twoCoins x p := fun x p => by
    rw [hJ, e2]; simp only [hf]; rfl
  have := H twoCoins signData_twoCoins
  simp only [eJ]
  exact this

end TwoStepNetwork
