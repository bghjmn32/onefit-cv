import CVNet.Reading.Main
import CVNet.Nondeg.Nonvacuous
import CVNet.Nondeg.TanhCorollary
/-! # Foldwise reading for `tanh` networks -/

open MeasureTheory Finset

namespace CVNet

theorem tanh_network_fold (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HP d m H K b, q.Bdd T A C₀ →
        ∀ h : ℕ, 1 ≤ h → h ≤ b →
          srcMean h (fun a => ∫ x, |(netSpec q).ChatFold T h x a - ((netSpec q).toCV T).Cn P| ∂sampleLaw K b P)
            ≤ C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)) ∧
          srcMean h (fun a => ∫ x, |((netSpec q).toCV T).Dhat x + (netSpec q).ChatFold T h x a
              - ((netSpec q).toCV T).s2 P| ∂sampleLaw K b P)
            ≤ C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)) ∧
          srcMean h (fun a => pairSignMean fun e => ∫ x, |((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldSign T h x a e
              - ((netSpec q).toCV T).s2 P| ∂sampleLaw K b P)
            ≤ C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)) ∧
          srcMean h (fun a => pairSignMean fun e => ∫ x, |((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldOnce T h x a e
              - ((netSpec q).toCV T).s2 P| ∂sampleLaw K b P)
            ≤ C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netSpec q).toCV T).s2 P →
          ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            |srcMean h (fun a => (sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
                  ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatFold T h x a)}) - (1 - α)| ≤ η ∧
            |srcMean h (fun a => pairSignMean fun e => (sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
                  ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldSign T h x a e)}) - (1 - α)| ≤ η ∧
            |srcMean h (fun a => pairSignMean fun e => (sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((netSpec q).toCV T).Rhat x - ((netSpec q).toCV T).Rbar P x)|
                  ≤ z * √(((netSpec q).toCV T).Dhat x + (netSpec q).ChatFoldOnce T h x a e)}) - (1 - α)| ≤ η) := by
  obtain ⟨κ, hKκ, hTκ, -, hyp⟩ := net_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨h1, h2⟩ := trace_reading_fold.{0} κ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC⟩ := h1 ε hε
    exact ⟨C, fun b d hb hd P _ hP q hq h hh1 hh2 => hC (netInst κ hb P q (hyp b d hb hd P hP q hq)) h hh1 hh2⟩
  · obtain ⟨N, hN⟩ := h2 σ hσ z α hz τ hτ η hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq hs h hh1 hh2 => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) h ((le_max_left _ _).trans hb) hh1 hh2 hs

end CVNet
