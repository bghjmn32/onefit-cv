import CVNet.Reading.Tanh
/-! # Foldwise reading for `tanh` networks: coverage under elementary conditions -/

open MeasureTheory Finset

namespace CVNet

/-- The three forms of the interval have coverage (averaged over the sample, the sources and the
signs) within `η` of `1 - α`: without signs; with independent signs for every ordered fold pair;
with one set of signs per unordered pair used in both directions. -/
def FoldCover {d m H K b : ℕ} (T : ℕ) (P : Measure (Smp d)) (q : HP d m H K b) (h : ℕ) (z α η : ℝ) : Prop :=
  |srcMean h (fun a => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
        ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatFold T h x a)}) - (1 - α)| ≤ η ∧
  |srcMean h (fun a => pairSignMean fun e => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
        ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldSign T h x a e)}) - (1 - α)| ≤ η ∧
  |srcMean h (fun a => pairSignMean fun e => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
        ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldOnce T h x a e)}) - (1 - α)| ≤ η

/-- The mean absolute errors of the fold-wise reading (three forms) for `s²` and of `Ĉ_h` for
`C_n` are at most `B`. -/
def FoldErr {d m H K b : ℕ} (T : ℕ) (P : Measure (Smp d)) (q : HP d m H K b) (h : ℕ) (B : ℝ) : Prop :=
  srcMean h (fun a => ∫ x, |(netSpec q).ChatFold T h x a - ((netSpec q).toCV T).Cn P| ∂sampleLaw K b P) ≤ B ∧
  srcMean h (fun a => ∫ x, |((netSpec q).toCV T).Dhat x + (netSpec q).ChatFold T h x a
      - ((netSpec q).toCV T).s2 P| ∂sampleLaw K b P) ≤ B ∧
  srcMean h (fun a => pairSignMean fun e => ∫ x, |((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldSign T h x a e
      - ((netSpec q).toCV T).s2 P| ∂sampleLaw K b P) ≤ B ∧
  srcMean h (fun a => pairSignMean fun e => ∫ x, |((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldOnce T h x a e
      - ((netSpec q).toCV T).s2 P| ∂sampleLaw K b P) ≤ B

theorem tanh_network_fold_beats_chance (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ γ κ₀ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hγ : 0 < γ) (hκ : 0 < κ₀) :
    ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
        ∀ q : HP d m H K b, q.Bdd T A C₀ →
          ∫ x, ((netSpec q).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 / 4 - κ₀ →
          ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → FoldCover T P q h z α η := by
  obtain ⟨-, h3⟩ := tanh_network_fold K T m H hK A C₀ C₁ hC₀ hC₁
  have hK0 : K ≠ 0 := by omega
  have hσ : 0 < √(4 * γ * κ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : √(4 * γ * κ₀ ^ 2) ^ 2 = 4 * γ * κ₀ ^ 2 := Real.sq_sqrt (by positivity)
  intro z α hz τ hτ η hη
  obtain ⟨N, hN⟩ := h3 _ hσ z α hz τ hτ η hη
  refine ⟨max N 1, fun b d hb hd P _ hP hn q hq hbeat => ?_⟩
  have hb1 : b ≠ 0 := by have := (le_max_right N 1).trans hb; omega
  refine hN b d ((le_max_left _ _).trans hb) hd P hP q hq ?_
  rw [hσ2]
  exact net_s2_ge_of_beats_chance q T P hK0 hb1 hγ.le hn hκ.le hbeat

theorem tanh_network_fold_open (T m H : ℕ) (A C₀ C₁ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ η₀ r : ℝ, 0 < η₀ ∧ 0 < r ∧ ∀ K : ℕ, 2 ≤ K → ∀ γ : ℝ, 0 < γ → ∀ z α : ℝ, IsTwoSided z α →
      ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
          ∀ q : HP d m H K b, q.Near T A (C₀ / 2) r η₀ →
          ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → FoldCover T P q h z α η := by
  obtain ⟨η₀, r, σ₀, hη₀, hr, hσ₀, hopen⟩ := open_class_nondeg T m H A C₀ C₁ hA hC₀ hC₁
  refine ⟨η₀, r, hη₀, hr, fun K hK γ hγ z α hz τ hτ η hη => ?_⟩
  obtain ⟨-, h3⟩ := tanh_network_fold K T m H hK A C₀ C₁ hC₀ hC₁
  have hσ : 0 < √(γ * σ₀) := Real.sqrt_pos.mpr (mul_pos hγ hσ₀)
  have hσ2 : √(γ * σ₀) ^ 2 = γ * σ₀ := Real.sq_sqrt (mul_pos hγ hσ₀).le
  obtain ⟨N, hN⟩ := h3 _ hσ z α hz τ hτ η hη
  refine ⟨max N 1, fun b d hb hd P _ hP hn q hq => ?_⟩
  obtain ⟨hB, hs⟩ := hopen K b d hK ((le_max_right N 1).trans hb) hd P hP γ hγ.le hn q hq
  exact hN b d ((le_max_left _ _).trans hb) hd P hP q hB (by rw [hσ2]; exact hs)

end CVNet
