import CVNet.Reading.Readout
import CVNet.Reading.Tanh
/-! # Rates for `tanh` networks -/

open MeasureTheory Finset

namespace CVNet

theorem tanh_network_fold_readout (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {ε : ℝ}
    (hε : 0 < ε) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HP d m H K b, q.Bdd T A C₀ →
        ∀ h : ℕ, 1 ≤ h → h ≤ b →
          srcMean h (fun a => ∫ x, |(netSpec q).ChatFold T h x a - ((netSpec q).toCV T).Cn P| ∂sampleLaw K b P)
              + srcMean h (fun a => pairSignMean fun e =>
                  ∫ x, |(netSpec q).ChatFoldSign T h x a e - ((netSpec q).toCV T).Cn P| ∂sampleLaw K b P)
            ≤ C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) ∧
    (∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HP d m H K b, q.Bdd T A C₀ →
        ∀ h : ℕ, 1 ≤ h → h ≤ b →
          c₁ * ((K : ℝ) * b) ^ (2 / 3 : ℝ) ≤ h → (h : ℝ) ≤ c₂ * ((K : ℝ) * b) ^ (2 / 3 : ℝ) →
            srcMean h (fun a => ∫ x, |(netSpec q).ChatFold T h x a - ((netSpec q).toCV T).Cn P| ∂sampleLaw K b P)
                + srcMean h (fun a => pairSignMean fun e =>
                    ∫ x, |(netSpec q).ChatFoldSign T h x a e - ((netSpec q).toCV T).Cn P| ∂sampleLaw K b P)
              ≤ C * ((K : ℝ) * b) ^ (-(1 / 3 : ℝ) + ε)) := by
  obtain ⟨κ, hKκ, hTκ, -, hyp⟩ := net_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  constructor
  · obtain ⟨C, hC0, hC⟩ := trace_reading_fold_readout.{0} κ hε
    exact ⟨C, hC0, fun b d hb hd P _ hP q hq h hh1 hh2 =>
      (hC (netInst κ hb P q (hyp b d hb hd P hP q hq)) h hh1 hh2).1⟩
  · intro c₁ c₂ hc₁ hc₂
    obtain ⟨C, hC0, hC⟩ := trace_reading_fold_two_thirds.{0} κ hε hc₁ hc₂
    exact ⟨C, hC0, fun b d hb hd P _ hP q hq h hh1 hh2 h1 h2 =>
      (hC (netInst κ hb P q (hyp b d hb hd P hP q hq)) h hh1 hh2 h1 h2).1⟩

end CVNet
