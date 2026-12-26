import Stein.Gap

/-! # A fixed rule and the centroid rule: the tables overlap, the true variances differ -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace SignPair
open Chatterjee

theorem black_box {Aux : ℕ → Type*} [∀ b, MeasurableSpace (Aux b)]
    (ν : ∀ b, Measure (Aux b)) [∀ b, IsProbabilityMeasure (ν b)] :
    ∃ δ > 0, (∀ᶠ b in atTop, SharesMass (F b).tableLaw (C b).tableLaw δ) ∧
      (∀ᶠ b in atTop, tvN00 (F b).tableLaw (C b).tableLaw ≤ 1 - δ) ∧
      (∀ᶠ b in atTop, ∀ V : TableEstimator 2 b (Aux b),
        δ/2 ≤ max ((F b).errProb (ν b) V (F b).sSq (1/512))
                  ((C b).errProb (ν b) V (C b).sSq (1/512))) ∧
      ∀ V : ∀ b, TableEstimator 2 b (Aux b),
        ¬ ((∀ ε > 0, Tendsto (fun b => (F b).errProb (ν b) (V b) (F b).sSq ε) atTop (𝓝 0)) ∧
           (∀ ε > 0, Tendsto (fun b => (C b).errProb (ν b) (V b) (C b).sSq ε) atTop (𝓝 0))) := by
  obtain ⟨δ,hδ,he⟩ := uniform_mass 2 le_rfl
  have hs : ∀ᶠ b in atTop, SharesMass (F b).tableLaw (C b).tableLaw δ := by
    filter_upwards [he] with b hb
    obtain ⟨η,hη,h⟩ := hb
    exact ⟨η,h 1 le_rfl Unit (Measure.dirac ()) (MomentRule.fixedDir _ (MomentRule.norm_e0 _)),
      h 1 le_rfl Unit (Measure.dirac ()) (MomentRule.centroid (by decide)),hη⟩
  have hg : ∀ᶠ b in atTop, 1/256 ≤ |(C b).sSq - (F b).sSq| :=
    (eventually_gt_atTop 0).mono fun _ hb => (separation hb).trans (le_abs_self _)
  have ht := hs.mono fun _ h => tvN00_le_one_sub_of_sharesMass h
  refine ⟨δ,hδ,hs,ht,?_,?_⟩
  · filter_upwards [ht,hg] with b ht' hg'
    intro V
    apply le_trans _ (twoPoint_cv (F b) (C b) (ν b) V (F b).sSq (C b).sSq
      |(C b).sSq - (F b).sSq| (1/512) rfl (by norm_num) (by linarith))
    linarith
  · exact fun V => item3_not_consistent (K := 2) F C ν hδ hs (g := 1/256) (by norm_num) hg V

end SignPair
end CVBasics.Statements.Section02
