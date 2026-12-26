import CVNet.NetSmooth
import CVNet.Nondeg.Chance
/-! # Non-degeneracy conditions for `tanh` networks -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- Predicted probability. -/
noncomputable def prob1 (f : ℝ) : ℝ := (1 + Real.exp (-f))⁻¹

theorem nd_prob1_pos (f : ℝ) : 0 < prob1 f := by unfold prob1; positivity
theorem nd_prob1_le_one (f : ℝ) : prob1 f ≤ 1 := by
  unfold prob1
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-f)])
theorem nd_brier_true (f : ℝ) : brier true f = (prob1 f - 1) ^ 2 := by simp [brier, lab, prob1]
theorem nd_brier_false (f : ℝ) : brier false f = prob1 f ^ 2 := by simp [brier, lab, prob1]

/-- Label noise of at least `γ`: the conditional variance `π(1-π)` of the label given the
features is almost everywhere at least `γ`. -/
def NoisyLabel {d : ℕ} (γ : ℝ) (P : Measure (Smp d)) : Prop :=
  ∃ π : EuclideanSpace ℝ (Fin d) → ℝ, LabelProb π P ∧ ∀ᵐ z ∂P, γ ≤ π z.1 * (1 - π z.1)

section
variable {d m H K b : ℕ} (q : HP d m H K b) (T : ℕ) (P : Measure (Smp d))

theorem nd_net_bdd : ∀ x k B ζ, |((netSpec q).toCV T).φ x k B ζ| ≤ 1 := fun _ _ _ _ => brier_bdd _ _

theorem nd_net_chance : ∀ x k ξ, 2 * (1 / 4 : ℝ) ≤
    ((netSpec q).toCV T).φ x k ∅ (ξ, true) + ((netSpec q).toCV T).φ x k ∅ (ξ, false) := by
  intro x k ξ
  show 2 * (1 / 4 : ℝ) ≤ brier true (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T)))
    + brier false (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T)))
  rw [nd_brier_true, nd_brier_false]
  nlinarith [sq_nonneg (2 * prob1 (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T))) - 1)]

/-- Mean predicted probability of the fold-`k` network at the features `ξ` (averaged over the
training set). -/
noncomputable def meanProb (k : Fin K) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, prob1 (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T))) ∂sampleLaw K b P

variable [IsProbabilityMeasure P]

theorem nd_bm_prob1 (k : Fin K) (ξ : EuclideanSpace ℝ (Fin d)) :
    BM fun x : Pt K b → Smp d => prob1 (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T))) := by
  have hb : ∀ y : Bool, BM fun x : Pt K b → Smp d => ((netSpec q).toCV T).φ x k ∅ (ξ, y) := fun y =>
    ((netSpec q).toCV T).nd_bm_phi_left (nd_net_bdd q T) k ∅ (ξ, y)
  have h : (fun x : Pt K b → Smp d => prob1 (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T))))
      = fun x => (1 / 2 : ℝ) * (1 - (((netSpec q).toCV T).φ x k ∅ (ξ, true)
          - ((netSpec q).toCV T).φ x k ∅ (ξ, false))) := by
    funext x
    show _ = (1 / 2 : ℝ) * (1 - (brier true (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T)))
      - brier false (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T)))))
    rw [nd_brier_true, nd_brier_false]; ring
  rw [h]
  exact ((BM.const 1).sub ((hb true).sub (hb false))).const_mul _

theorem nd_net_labGap (k : Fin K) (ξ : EuclideanSpace ℝ (Fin d)) :
    ((netSpec q).toCV T).labGap P k ξ = 1 - 2 * meanProb q T P k ξ := by
  have hb : ∀ y : Bool, BM fun x : Pt K b → Smp d => ((netSpec q).toCV T).φ x k ∅ (ξ, y) := fun y =>
    ((netSpec q).toCV T).nd_bm_phi_left (nd_net_bdd q T) k ∅ (ξ, y)
  unfold CVArray.labGap CVArray.meanLoss
  rw [← integral_sub (hb true).integrable (hb false).integrable]
  have h : ∀ x : Pt K b → Smp d, ((netSpec q).toCV T).φ x k ∅ (ξ, true) - ((netSpec q).toCV T).φ x k ∅ (ξ, false)
      = 1 - 2 * prob1 (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T))) := by
    intro x
    show brier true (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T)))
      - brier false (netOut (rdL d m H ξ ((netSpec q).par x k ∅ T))) = _
    rw [nd_brier_true, nd_brier_false]; ring
  simp only [h]
  rw [integral_sub (BM.const 1).integrable ((nd_bm_prob1 q T k ξ).const_mul 2).integrable, integral_const_mul]
  simp [meanProb]

theorem net_s2_ge_label (hK : K ≠ 0) (hb : b ≠ 0) {π : EuclideanSpace ℝ (Fin d) → ℝ} (h : LabelProb π P) :
    (∑ k, ∫ z, π z.1 * (1 - π z.1) * (1 - 2 * meanProb q T P k z.1) ^ 2 ∂P) / K
      ≤ ((netSpec q).toCV T).s2 P := by
  have := ((netSpec q).toCV T).s2_ge_label (P := P) (nd_net_bdd q T) hK hb h
  simpa only [nd_net_labGap] using this

theorem net_s2_ge_of_beats_chance (hK : K ≠ 0) (hb : b ≠ 0) {γ κ₀ : ℝ} (hγ : 0 ≤ γ) (hn : NoisyLabel γ P)
    (hκ : 0 ≤ κ₀) (hbeat : ∫ x, ((netSpec q).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 / 4 - κ₀) :
    4 * γ * κ₀ ^ 2 ≤ ((netSpec q).toCV T).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hn
  exact ((netSpec q).toCV T).s2_ge_of_beats_chance (nd_net_bdd q T) hK hb hπ hγ hγπ (nd_net_chance q T) hκ hbeat

end

end CVNet
