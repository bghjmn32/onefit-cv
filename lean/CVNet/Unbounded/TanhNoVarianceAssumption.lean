import CVNet.Unbounded.RegressionVariance
import CVNet.Unbounded.TanhCrossEntropyVariance
/-! # Networks of arbitrary depth without a condition on the variance -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem tanh_network_squared_noise (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ G : ℝ) (hC₀ : 0 < C₀) {v : NNReal} (hv : 0 < v) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (b d p : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (u : Fin p → EuclideanSpace ℝ (Fin d)) (f : (Fin p → ℝ) → ℝ), Measurable f → (∀ t, |f t| ≤ G) →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → BarsOK ((netSq q).toCV T) (regLaw u f v) ((netSq q).dfold T) τ z α η := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  obtain ⟨N, hN⟩ := (tanh_network_squared K T m H hK A C₀ 2 hC₀ two_pos fun r => 2 ^ r * (G ^ r + ∫ t, |t| ^ r ∂gaussianReal 0 v)).2 v hv' z α hz τ hτ η hη
  refine ⟨max N 2, fun b d p hb hd u f hf hG q hq => ?_⟩
  have hP : IsProbabilityMeasure (regLaw u f v) := isProb_reg hf
  refine hN b d ((le_max_left _ _).trans hb) hd (regLaw u f v) (subGx_of_gauss (regLaw_fst hf)) (reg_mom hf hG) q hq ?_
  refine le_trans ?_ (netSq_s2_ge T hK ((le_max_right _ _).trans hb) hf hG q hq)
  nlinarith [sq_nonneg (v : ℝ)]

theorem tanh_network_crossEntropy_beats_chance (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
        ∫ x, ((netCE q).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀ → BarsOK ((netCE q).toCV T) P ((netCE q).dfold T) τ z α η := by
  obtain ⟨N, hN⟩ := (tanh_network_crossEntropy K T m H hK A C₀ C₁ hC₀ hC₁).2 (4 * γ * κ₀) (by positivity) z α hz τ hτ η hη
  refine ⟨max N 2, fun b d hb hd P _ hP hn q hq hbeat => ?_⟩
  exact hN b d ((le_max_left _ _).trans hb) hd P hP q hq (netCE_s2_ge q T hK ((le_max_right _ _).trans hb) hC₁ hP hq hγ.le hn hκ.le hbeat)

end CVNet
