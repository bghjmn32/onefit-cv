import PriceLean.TwoSteps.Wide
/-! # Two gradient steps of a deep linear network in one statement

A deep linear network with `⌊K/2⌋` layers, any fixed width, no biases, from orthogonal hidden layers and a zero output layer,
two full-batch gradient steps with one step size, squared loss in training and in scoring. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal

namespace TwoStepNetwork
open PriceOfTable

/-- For odd `K` (degree `K - 2`) the factor is below `μ_{K,b}` for every fold size, by the ratio
`1 + 1 / ((K-2) (L-K+2))` with `L = (K-1) b`. -/
theorem two_steps_factor_odd {K b : ℕ} (hK : 3 ≤ K) (hb : 1 ≤ b) :
    mu K b = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 3) / ((K - 1) * b).choose (K - 2)
      * (1 + 1 / (((K : ℝ) - 2) * (((K : ℝ) - 1) * b - K + 2))) := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 3 := ⟨K - 3, by omega⟩
  have hL : j + 2 ≤ (j + 3 - 1) * b := by
    rw [show j + 3 - 1 = j + 2 by omega]; exact Nat.le_mul_of_pos_right _ hb
  have h1 := factor_eq_wt (K := j + 3) (b := b) (k := j + 1) (by omega) (by omega)
  have h2 := wt_succ (K := j + 3) (b := b) (k := j + 1) (by omega) (by omega)
  rw [mu_eq (by omega) hb]
  rw [show j + 3 - 1 = j + 2 by omega] at *
  rw [show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega] at *
  rw [Nat.add_sub_cancel] at h1
  rw [h1]
  push_cast at h2 ⊢
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have d1 : (0 : ℝ) < ((j : ℝ) + 3 - 2) * (((j : ℝ) + 3 - 1) * b - (j + 3) + 2) :=
    mul_pos (by linarith) (by nlinarith)
  have e : 1 + 1 / (((j : ℝ) + 3 - 2) * (((j : ℝ) + 3 - 1) * b - (j + 3) + 2))
      = (((j : ℝ) + 3 - 2) * (((j : ℝ) + 3 - 1) * b - (j + 3) + 2) + 1)
        / (((j : ℝ) + 3 - 2) * (((j : ℝ) + 3 - 1) * b - (j + 3) + 2)) := by
    rw [add_div, div_self d1.ne']
  rw [e, ← mul_div_assoc, eq_div_iff d1.ne']
  linear_combination h2

/-- **The explicit parameters, any width.** `r_1, …, r_h > 0` are the positive roots of `p_{2h+1}` (`signPoly`), the elementary
symmetric polynomial of degree `2h+1` of `L = (K-1) b` signs as a polynomial in their sum, up to the factor `(2h+1)!`. For every
`κ` between `1` and `2`, the step size `η > 0` with `(2η)^{h+1} = κ L^{2h} / ((κ(κ-1))^h ∏ r_l²)` and the layer scales `ω_l > 0` with
`ω_l² = 2 η κ (κ-1) r_l² / L²` give the ratio for all widths, all matrices `Q_l` with orthonormal columns, all unit vectors `v₀`
and all laws of uncorrelated signs. (For the loss `½ (y - f)²` in training the step size is `2 η`.) -/
theorem two_steps_explicit_wide {K b h : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hh : 2 * h + 1 ≤ (K - 1) * b) {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2)
    {r : Fin h → ℝ} (hr : ∀ l, 0 < r l)
    (hf : ∀ t : ℝ, signPoly (((K - 1) * b : ℕ) : ℝ) t (2 * h + 1) = t * ∏ l, (t ^ 2 - r l ^ 2)) {η : ℝ} (hη : 0 < η)
    {ω : Fin h → ℝ} (hω : ∀ l, 0 < ω l)
    (e1 : (2 * η) ^ (h + 1) = κ * (((K - 1) * b : ℕ) : ℝ) ^ (2 * h) / ((κ * (κ - 1)) ^ h * ∏ l, r l ^ 2))
    (e2 : ∀ l, ω l ^ 2 = 2 * η * (κ * (κ - 1)) * r l ^ 2 / (((K - 1) * b : ℕ) : ℝ) ^ 2)
    {m : ℕ → ℕ} {Q : (l : ℕ) → Matrix (Fin (m (l + 1))) (Fin (m l)) ℝ} {v₀ : Fin (m 0) → ℝ}
    (hQ : ∀ l < h, (Q l)ᵀ * Q l = 1) (hv : v₀ ⬝ᵥ v₀ = 1)
    (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (hP : SignData P) :
    0 < Dn K b (wideRule η v₀ (wideStart ω Q)) P ∧
      Cn K b (wideRule η v₀ (wideStart ω Q)) P
        = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (2 * h) / ((K - 1) * b).choose (2 * h + 1)
          * Dn K b (wideRule η v₀ (wideStart ω Q)) P := by
  rw [wideRule_eq hQ hv]
  exact (two_steps_explicit hK hb hh h1 h2 hr hf hη hω e1 e2 P hP).2

/-- **Two gradient steps of a small network reach the ceiling.** `K ≥ 2` folds and `q` is the odd number among `K-2` and `K-1`. The
label is a fair coin, independent of the input `x = ±1`, which may have any law. The linear network has `h = (q-1)/2` hidden layers and
the output layer, `⌊K/2⌋` layers in all, one width `w` and no biases; it starts from orthogonal hidden layers, scaled by `ω_l`, and a
zero output layer, and takes two full-batch gradient steps with one step size `η`; the squared loss is used in training and in scoring.
For every fold size `b ≥ 1` there are `η > 0` and `ω_l > 0`, the same for all widths, such that `C / D = L C((K-2)b, q-1) / C(L, q)`
with `L = (K-1) b`. The ratio is `μ_{K,b}` for even `K`; for all `K` it tends to `μ_K = (K-1) ((K-2)/(K-1))^{K-2}` as `b` grows. -/
theorem two_steps_proposition {K q : ℕ} (hK : 2 ≤ K) (hq : Odd q) (hqK : q = K - 2 ∨ q = K - 1) :
    (q - 1) / 2 + 1 = K / 2 ∧
    (∀ b : ℕ, 1 ≤ b → ∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧
      ∀ (w : ℕ) (u : Fin w → ℝ) (O : ℕ → Matrix (Fin w) (Fin w) ℝ), u ⬝ᵥ u = 1 → (∀ l, (O l)ᵀ * O l = 1) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x = 1 ∨ x = -1) →
        0 < Dn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) (ν.prod signCoin) ∧
        Cn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) (ν.prod signCoin)
            / Dn K b (wideRule η (fun _ => 1) (wideStart ω (layersOf u O))) (ν.prod signCoin)
          = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q) ∧
    (Even K → ∀ b : ℕ, 1 ≤ b →
      (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q = mu K b) ∧
    Tendsto (fun b : ℕ => (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q) atTop
      (𝓝 (((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2))) := by
  refine ⟨?_, fun b hb => ?_, fun he b hb => (two_steps_network hK hb hq hqK).2 he, two_steps_factor_tendsto hK hq hqK⟩
  · obtain ⟨j, hj⟩ := hq
    omega
  · obtain ⟨η, ω, h3, h4, H⟩ := two_steps_network_width hK hb hq hqK
    refine ⟨η, ω, h3, h4, fun w u O hu hO ν _ hν => ?_⟩
    obtain ⟨hD, hC⟩ := H w u O hu hO (ν.prod signCoin) (signData_prod hν)
    exact ⟨hD, by rw [hC, mul_div_assoc, div_self hD.ne', mul_one]⟩

/-- **The standard error.** For even `K` and the network of `two_steps_attain_mu` the mean squared error of the cross-validation
estimate, around the average risk of the `K` trained models, is exactly `1 + μ_{K,b}` times `D / n`, the value that one gets if the
`n = K b` held-out losses are treated as uncorrelated. -/
theorem two_steps_mse {K b : ℕ} (hK : 2 ≤ K) (hKe : Even K) (hb : 1 ≤ b) {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2) :
    ∃ (η : ℝ) (ω : Fin ((K - 2) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧ κ = 2 * η * (∏ l, ω l) ^ 2 ∧
      ∀ (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P], SignData P →
        0 < Dn K b (twoStepRule η (start ω)) P ∧
        ∫ x, (Rhat (lossTable (twoStepRule η (start ω)) x) - Rbar (twoStepRule η (start ω)) P x) ^ 2 ∂sampleLaw K b P
          = (1 + mu K b) * (Dn K b (twoStepRule η (start ω)) P / ((K : ℝ) * b)) := by
  obtain ⟨η, ω, h3, h4, h5, H⟩ := two_steps_attain_mu hK hKe hb h1 h2
  refine ⟨η, ω, h3, h4, h5, fun P _ hP => ?_⟩
  obtain ⟨hD, hC⟩ := H P hP
  have m := measurable_table (K := K) (b := b) η (start ω)
  refine ⟨hD, ?_⟩
  rw [mse_eq (by omega) hb m fun p => memLp_of_signs hP ((measurable_pi_apply p).comp m), hC]
  ring

end TwoStepNetwork
