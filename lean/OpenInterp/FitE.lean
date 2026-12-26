import OpenInterp.FitH
/-! # Predictions and risks after training to zero error: the easy family -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

lemma Fit.emb_easy (p q : ℕ) (d : ℝ) :
    Fit.Emb (Fin.natAdd p : Fin q → Fin (p + q)) d fun z => Fin.append (fun _ => 0) fun u => d * z u where
  inj := Fin.natAdd_injective q p
  on z v := by rw [Fin.append_right]
  off z u hu := by
    refine Fin.addCases (motive := fun u => u ∉ Set.range (Fin.natAdd p) →
      Fin.append (fun _ => (0 : ℝ)) (fun u => d * z u) u = 0) (fun v _ => ?_) (fun v hv => absurd ⟨v, rfl⟩ hv) u hu
    rw [Fin.append_left]

/-- **Training on the easy family.** -/
theorem flowE : FlowE := fun K b p q ω m σ d hK hb hω hd y g ζ hy hζ => by
  have h := Fit.fit_general hK hb hω (ν := 0) (A := 0) le_rfl hd (by simp) (Fit.emb_easy p q d) m σ (g := g) hy hζ.2
  rw [show ω ^ 2 / 2 * d = ω ^ 2 * d / 2 by ring] at h
  exact h

end OpenInterp
