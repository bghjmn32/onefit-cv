import CVNet.NetMain
import CVNet.Nondeg.OpenClass
import CVNet.Nondeg.GaussianFeatures
/-! # The premises can be satisfied -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem tanh_network_open (T m H : ℕ) (A C₀ C₁ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ η₀ r : ℝ, 0 < η₀ ∧ 0 < r ∧ ∀ K : ℕ, 2 ≤ K → ∀ γ : ℝ, 0 < γ → ∀ z α : ℝ, IsTwoSided z α →
      (∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
          ∀ q : HP d m H K b, q.Near T A (C₀ / 2) r η₀ → |((netSpec q).toCV T).cover P z - (1 - α)| ≤ η) ∧
      (∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
          ∀ q : HP d m H K b, q.Near T A (C₀ / 2) r η₀ →
          ∀ (h : ℕ) (w : ℝ) (all : Bool), (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → |w - 1| ≤ 2 * h / b →
            |srcMean h (fun a => signMean fun e => (sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
                  ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatSign T h w all x a e)}) - (1 - α)| ≤ η) := by
  obtain ⟨η₀, r, σ₀, hη₀, hr, hσ₀, hopen⟩ := open_class_nondeg T m H A C₀ C₁ hA hC₀ hC₁
  refine ⟨η₀, r, hη₀, hr, fun K hK γ hγ z α hz => ?_⟩
  obtain ⟨-, h2, h3⟩ := tanh_network K T m H hK A C₀ C₁ hC₀ hC₁
  have hσ : 0 < √(γ * σ₀) := Real.sqrt_pos.mpr (mul_pos hγ hσ₀)
  have hσ2 : √(γ * σ₀) ^ 2 = γ * σ₀ := Real.sq_sqrt (mul_pos hγ hσ₀).le
  constructor
  · intro η hη
    obtain ⟨N, hN⟩ := h2 _ hσ z α hz η hη
    refine ⟨max N 1, fun b d hb hd P _ hP hn q hq => ?_⟩
    obtain ⟨hB, hs⟩ := hopen K b d hK ((le_max_right N 1).trans hb) hd P hP γ hγ.le hn q hq
    exact hN b d ((le_max_left _ _).trans hb) hd P hP q hB (by rw [hσ2]; exact hs)
  · intro τ hτ η hη
    obtain ⟨N, hN⟩ := h3 _ hσ z α hz τ hτ η hη
    refine ⟨max N 1, fun b d hb hd P _ hP hn q hq => ?_⟩
    obtain ⟨hB, hs⟩ := hopen K b d hK ((le_max_right N 1).trans hb) hd P hP γ hγ.le hn q hq
    exact hN b d ((le_max_left _ _).trans hb) hd P hP q hB (by rw [hσ2]; exact hs)

/-- Gaussian features and teacher labels `y₀` flipped with probability `ρ`. -/
noncomputable def gaussTeacher (d : ℕ) (C₁ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (ρ : ℝ) : Measure (Smp d) :=
  teacherLaw (gaussFeat d (C₁ / 2)) y₀ ρ

theorem tanh_network_nonvacuous (T m H : ℕ) (A C₀ C₁ ρ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ η₀ r σ : ℝ, 0 < η₀ ∧ 0 < r ∧ 0 < σ ∧ ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ y₀ : EuclideanSpace ℝ (Fin d) → Bool, Measurable y₀ →
        IsProbabilityMeasure (gaussTeacher d C₁ y₀ ρ) ∧ SubG C₁ (gaussTeacher d C₁ y₀ ρ) ∧
        ∀ q : HP d m H K b, q.Near T A (C₀ / 2) r η₀ →
          q.Bdd T A C₀ ∧ σ ^ 2 ≤ ((netSpec q).toCV T).s2 (gaussTeacher d C₁ y₀ ρ) := by
  obtain ⟨η₀, r, σ₀, hη₀, hr, hσ₀, hopen⟩ := open_class_nondeg T m H A C₀ C₁ hA hC₀ hC₁
  have hn : 0 < ρ * (1 - ρ) := mul_pos h0 (by linarith)
  refine ⟨η₀, r, √(ρ * (1 - ρ) * σ₀), hη₀, hr, Real.sqrt_pos.mpr (mul_pos hn hσ₀), fun K b d hK hb hd y₀ hy => ?_⟩
  have hP : IsProbabilityMeasure (gaussTeacher d C₁ y₀ ρ) := nd_isProb_teacher _ hy h0.le h1.le
  have hS : SubG C₁ (gaussTeacher d C₁ y₀ ρ) := nd_subG_teacher _ hy h0.le h1.le (nd_gaussFeat_subG d hC₁)
  refine ⟨hP, hS, fun q hq => ?_⟩
  obtain ⟨hB, hs⟩ := hopen K b d hK hb hd _ hS _ hn.le (nd_noisyLabel_teacher _ hy h0.le h1.le) q hq
  exact ⟨hB, by rw [Real.sq_sqrt (mul_pos hn hσ₀).le]; exact hs⟩

/-- Full-batch gradient descent with constant step size `η`, momentum `ϱ`, no decay, and one
initial value `θ₀` for all folds. -/
def gdHP {d m H K b : ℕ} (θ₀ : Par d m H) (ϱ η : ℝ) : HP d m H K b where
  init := fun _ => θ₀
  keep := fun _ => 1
  mom := fun _ => ϱ
  lr := fun _ => η
  ext := fun _ => 0
  wt := fun _ _ _ => 1

theorem tanh_network_nonvacuous_gd (T m H : ℕ) (A C₀ C₁ ρ ϱ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (h0 : 0 < ρ)
    (h1 : ρ < 1) (hϱ : |ϱ| ≤ A) :
    ∃ η₀ r σ : ℝ, 0 < η₀ ∧ 0 < r ∧ 0 < σ ∧ ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ y₀ : EuclideanSpace ℝ (Fin d) → Bool, Measurable y₀ →
        ∀ θ₀ : Par d m H, ‖θ₀ - biasInit d m H (C₀ / 2)‖ ≤ r →
          IsProbabilityMeasure (gaussTeacher d C₁ y₀ ρ) ∧ SubG C₁ (gaussTeacher d C₁ y₀ ρ) ∧
          (gdHP (K := K) (b := b) θ₀ ϱ η₀).Bdd T A C₀ ∧
          σ ^ 2 ≤ ((netSpec (gdHP (K := K) (b := b) θ₀ ϱ η₀)).toCV T).s2 (gaussTeacher d C₁ y₀ ρ) := by
  obtain ⟨η₀, r, σ, hη₀, hr, hσ, h⟩ := tanh_network_nonvacuous T m H A C₀ C₁ ρ hA hC₀ hC₁ h0 h1
  refine ⟨η₀, r, σ, hη₀, hr, hσ, fun K b d hK hb hd y₀ hy θ₀ hθ₀ => ?_⟩
  obtain ⟨hP, hS, hq⟩ := h K b d hK hb hd y₀ hy
  have hnear : (gdHP (K := K) (b := b) θ₀ ϱ η₀).Near T A (C₀ / 2) r η₀ :=
    { init_near := fun _ => hθ₀
      keep_eq := fun _ _ => rfl
      mom_le := fun _ _ => hϱ
      lr_le := fun _ _ => le_of_eq (abs_of_pos hη₀)
      ext_le := fun _ _ => by simpa [gdHP] using hη₀.le
      wt_le := fun _ _ _ _ => by simpa [gdHP] using hA }
  obtain ⟨hB, hs⟩ := hq _ hnear
  exact ⟨hP, hS, hB, hs⟩

end CVNet
