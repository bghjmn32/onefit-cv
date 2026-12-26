import CVNet.Reading.TanhCorollaries
/-! # Foldwise reading for a concrete training run -/

open MeasureTheory Finset

namespace CVNet

theorem tanh_network_fold_gd (T m H : ℕ) (A C₀ C₁ ρ ϱ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (h0 : 0 < ρ)
    (h1 : ρ < 1) (hϱ : |ϱ| ≤ A) :
    ∃ η₀ r : ℝ, 0 < η₀ ∧ 0 < r ∧ ∀ K : ℕ, 2 ≤ K →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ y₀ : EuclideanSpace ℝ (Fin d) → Bool, Measurable y₀ →
          ∀ θ₀ : Par d m H, ‖θ₀ - biasInit d m H (C₀ / 2)‖ ≤ r → ∀ h : ℕ, 1 ≤ h → h ≤ b →
            FoldErr T (gaussTeacher d C₁ y₀ ρ) (gdHP (K := K) (b := b) θ₀ ϱ η₀) h
              (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
      (∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ y₀ : EuclideanSpace ℝ (Fin d) → Bool, Measurable y₀ →
          ∀ θ₀ : Par d m H, ‖θ₀ - biasInit d m H (C₀ / 2)‖ ≤ r →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              FoldCover T (gaussTeacher d C₁ y₀ ρ) (gdHP (K := K) (b := b) θ₀ ϱ η₀) h z α η) := by
  obtain ⟨η₀, r, σ, hη₀, hr, hσ, hgd⟩ := tanh_network_nonvacuous_gd T m H A C₀ C₁ ρ ϱ hA hC₀ hC₁ h0 h1 hϱ
  refine ⟨η₀, r, hη₀, hr, fun K hK => ?_⟩
  obtain ⟨h2, h3⟩ := tanh_network_fold K T m H hK A C₀ C₁ hC₀ hC₁
  refine ⟨fun ε hε => ?_, fun z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC⟩ := h2 ε hε
    refine ⟨C, fun b d hb hd y₀ hy θ₀ hθ₀ h hh1 hh2 => ?_⟩
    obtain ⟨hP, hS, hB, -⟩ := hgd K b d hK (one_le_two.trans hb) hd y₀ hy θ₀ hθ₀
    exact hC b d hb hd _ hS _ hB h hh1 hh2
  · obtain ⟨N, hN⟩ := h3 σ hσ z α hz τ hτ η hη
    refine ⟨max N 1, fun b d hb hd y₀ hy θ₀ hθ₀ h hh1 hh2 => ?_⟩
    obtain ⟨hP, hS, hB, hs⟩ := hgd K b d hK ((le_max_right N 1).trans hb) hd y₀ hy θ₀ hθ₀
    exact hN b d ((le_max_left _ _).trans hb) hd _ hS _ hB hs h hh1 hh2

end CVNet
