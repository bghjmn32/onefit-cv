import CVNet.NetMain
import CVNet.Nondeg.TanhVariance
/-! # Error bars for `tanh` networks under elementary conditions -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem tanh_network_beats_chance (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ γ κ₀ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hγ : 0 < γ) (hκ : 0 < κ₀) :
    (∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
        ∀ q : HP d m H K b, q.Bdd T A C₀ →
          ∫ x, ((netSpec q).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 / 4 - κ₀ →
            |((netSpec q).toCV T).cover P z - (1 - α)| ≤ η) ∧
    (∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
        ∀ q : HP d m H K b, q.Bdd T A C₀ →
          ∫ x, ((netSpec q).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 / 4 - κ₀ →
          ∀ (h : ℕ) (w : ℝ) (all : Bool), (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → |w - 1| ≤ 2 * h / b →
            |srcMean h (fun a => signMean fun e => (sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
                  ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatSign T h w all x a e)}) - (1 - α)| ≤ η) := by
  obtain ⟨-, h2, h3⟩ := tanh_network K T m H hK A C₀ C₁ hC₀ hC₁
  have hK0 : K ≠ 0 := by omega
  have hσ : 0 < √(4 * γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(4 * γ * κ₀ ^ 2) ^ 2 = 4 * γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro z α hz η hη
    obtain ⟨N, hN⟩ := h2 _ hσ z α hz η hη
    refine ⟨max N 1, fun b d hb hd P _ hP hn q hq hbeat => ?_⟩
    have hb1 : b ≠ 0 := by have := (le_max_right N 1).trans hb; omega
    refine hN b d ((le_max_left _ _).trans hb) hd P hP q hq ?_
    rw [hσ2]
    exact net_s2_ge_of_beats_chance q T P hK0 hb1 hγ.le hn hκ.le hbeat
  · intro z α hz τ hτ η hη
    obtain ⟨N, hN⟩ := h3 _ hσ z α hz τ hτ η hη
    refine ⟨max N 1, fun b d hb hd P _ hP hn q hq hbeat => ?_⟩
    have hb1 : b ≠ 0 := by have := (le_max_right N 1).trans hb; omega
    refine hN b d ((le_max_left _ _).trans hb) hd P hP q hq ?_
    rw [hσ2]
    exact net_s2_ge_of_beats_chance q T P hK0 hb1 hγ.le hn hκ.le hbeat

end CVNet
