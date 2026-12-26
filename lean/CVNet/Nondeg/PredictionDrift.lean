import CVNet.Nondeg.PredictionJoint
import CVNet.Nondeg.PredictionDriftPoint
import CVNet.Nondeg.PredictionDriftMean
/-! # Training with small steps: deviation of the averaged predictions -/

open MeasureTheory Finset

namespace CVNet

theorem nd_mean_dev (T m H : ℕ) (A C₀ C₁ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ (q : HP d m H K b) (η : ℝ), 0 ≤ η → η ≤ 1 →
        q.SmallStep T A C₀ η → ∀ k : Fin K, ∫ z : Smp d, |meanProb q T P k z.1 - initProb q k z.1| ∂P ≤ C * η := by
  obtain ⟨C, hC, hdev⟩ := nd_dev_x T m H A C₀ C₁ hA hC₀ hC₁
  obtain ⟨D, hD, hXt⟩ := nd_Xt_mean m H C₀ C₁ hC₀ hC₁
  refine ⟨C * (1 + D), by positivity, fun K b d hK hb hd P _ hP q η hη hη1 hq k => ?_⟩
  obtain ⟨hXi, hXm⟩ := hXt K b d hK hb hd P hP
  have hβ : Integrable (fun x : Pt K b → Smp d => η * C * (1 + nd_Xt d m H x)) (sampleLaw K b P) :=
    ((integrable_const 1).add hXi).const_mul _
  have h := nd_avg_dev_le (sampleLaw K b P) P (nd_bm_prob1_joint q T k) (nd_bm_initProb q k) hβ
    (fun x => hdev K b d hK hb P hP q η hη hη1 hq k x)
  refine (le_of_eq rfl : _ ≤ _).trans (h.trans ?_)
  rw [integral_const_mul, integral_add (integrable_const 1) hXi]
  have h1 : ∫ _x : Pt K b → Smp d, (1 : ℝ) ∂sampleLaw K b P = 1 := by simp
  rw [h1]
  have h2 : η * C * (1 + ∫ x : Pt K b → Smp d, nd_Xt d m H x ∂sampleLaw K b P) ≤ η * C * (1 + D) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hη hC)
  linarith

end CVNet
