import CVNet.Transformer.TokenNetworks
import CVNet.Nondeg.TanhVariance
import CVNet.Nondeg.GaussianFeatures
/-! # Networks on several tokens: label noise and a lower bound for the true variance -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- Label noise of at least `γ`: the conditional variance `π(1-π)` of the label given everything
else is almost everywhere at least `γ`. -/
def NoisyLab {X : Type*} [MeasurableSpace X] (γ : ℝ) (P : Measure (X × Bool)) : Prop :=
  ∃ π : X → ℝ, LabelProb π P ∧ ∀ᵐ z ∂P, γ ≤ π z.1 * (1 - π z.1)

section beats
variable {X Θ E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem s2_ge_beats_chance (Sp : LSpec (X × Bool) Θ E K b) (T : ℕ) (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (out : X → Θ → ℝ) (hout : ∀ ξ y θ, Sp.loss (ξ, y) θ = brier y (out ξ θ)) (hK : K ≠ 0) (hb : b ≠ 0) {γ κ₀ : ℝ} (hγ : 0 ≤ γ)
    (hn : NoisyLab γ P) (hκ : 0 ≤ κ₀) (hbeat : ∫ x, (Sp.toCV T).Rhat x ∂sampleLaw K b P ≤ 1 / 4 - κ₀) :
    4 * γ * κ₀ ^ 2 ≤ (Sp.toCV T).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hn
  have hφ : ∀ x k B ξ y, (Sp.toCV T).φ x k B (ξ, y) = brier y (out ξ (Sp.theta x k B T)) := fun x k B ξ y => hout ξ y _
  refine (Sp.toCV T).s2_ge_of_beats_chance (M := 1) (r₀ := 1 / 4) (fun x k B ζ => ?_) hK hb hπ hγ hγπ (fun x k ξ => ?_) hκ hbeat
  · obtain ⟨ξ, y⟩ := ζ
    rw [hφ]
    exact brier_bdd _ _
  · rw [hφ, hφ, nd_brier_true, nd_brier_false]
    nlinarith [sq_nonneg (2 * prob1 (out ξ (Sp.theta x k ∅ T)) - 1)]

end beats

theorem tokSubG_of_gauss {Z : Type*} [MeasurableSpace Z] {N d : ℕ} {P : Measure Z} {feat : Z → Tok N d} (hf : Measurable feat)
    (h : P.map feat = Measure.pi fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin d))) : TokSubG 2 P feat := by
  intro p u hu
  have h1 := nd_gaussFeat_subG d (C₁ := 2) two_pos u hu
  have h2 : gaussFeat d (2 / 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    unfold gaussFeat
    have h3 : (fun x : EuclideanSpace ℝ (Fin d) => (2 / 2 : ℝ) • x) = id := by funext x; simp
    rw [h3, Measure.map_id]
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp ((inner ℝ x u) ^ 2 / 2 ^ 2)) := by fun_prop
  have h4 : P.map (fun z => feat z p) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have h5 : (P.map feat).map (fun x : Tok N d => x p) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [h]
      exact (measurePreserving_eval (fun _ : Fin N => stdGaussian (EuclideanSpace ℝ (Fin d))) p).map_eq
    rw [Measure.map_map (measurable_pi_apply p) hf] at h5
    exact h5
  have hm2 : Measurable fun z => feat z p := (measurable_pi_apply p).comp hf
  rw [h2, ← h4, lintegral_map hm hm2] at h1
  exact h1

end CVNet
