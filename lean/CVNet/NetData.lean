import CVNet.NetDef
import CVNet.DataMoments.Directional
import CVNet.DataMoments.OperatorNorm
/-! # Sub-Gaussian features: moments -/

open MeasureTheory Finset
open scoped ENNReal

namespace CVNet

theorem subG_dir (m H : ℕ) (C₁ : ℝ) (hC₁ : 0 < C₁) (q : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ ϑ : Par d m H,
      Integrable (fun z : Smp d => ‖rdL d m H z.1 ϑ‖ ^ q) P ∧ ∫ z, ‖rdL d m H z.1 ϑ‖ ^ q ∂P ≤ C * ‖ϑ‖ ^ q :=
  feat_subG_dir m H C₁ hC₁ q

theorem subG_op (m H : ℕ) (C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (q : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (K b d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P], 1 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      SubG C₁ P →
        Integrable (fun x : Pt K b → Smp d => stackNorm (fun z : Smp d => rdL d m H z.1) x ^ q) (sampleLaw K b P) ∧
        ∫ x, stackNorm (fun z : Smp d => rdL d m H z.1) x ^ q ∂sampleLaw K b P ≤ C * √((K : ℝ) * b) ^ q :=
  feat_subG_op m H C₀ C₁ hC₀ hC₁ q

end CVNet
