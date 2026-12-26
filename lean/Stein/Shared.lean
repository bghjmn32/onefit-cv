import Stein.Overlap

/-! # A common lower bound for the table laws of all moment rules -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]

theorem uniform_mass (K : ℕ) (hK : 2 ≤ K) :
    ∃ δ > 0, ∀ᶠ b : ℕ in atTop, ∃ ν : Measure (Slot K b → ℝ),
      δ ≤ ν.real Set.univ ∧
      ∀ d ≥ 1, ∀ (Ξ : Type) [MeasurableSpace Ξ] (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
        (r : MomentRule d Ξ), ν ≤ (r.cv (K := K) (b := b) (stdRow d) ρ).tableLaw := by
  obtain ⟨a, δ, ha, hδ, b₀, hb⟩ := LatticeLB.theorem1_item1_complete hK (show (0:ℝ) < 1 by norm_num)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop b₀] with b h
  obtain ⟨hs,hcnt,_,_⟩ := hb b h
  let c := a * (b : ℝ) ^ (-(K : ℝ)/2)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨(Table.commonMeasure K b 1 c).map encode, ?_, ?_⟩
  · rw [measureReal_def, Measure.map_apply encode_meas MeasurableSet.univ, Set.preimage_univ,
      ← measureReal_def, Table.commonMeasure_mass hc]
    exact hs
  · intro d hd Ξ _ ρ _ r
    rw [table_transport]
    exact Measure.map_mono (Table.commonMeasure_le ρ (liftRule r)
      (hcnt d hd Ξ ρ (liftRule r))) encode_meas
end CVBasics.Statements.Section02
