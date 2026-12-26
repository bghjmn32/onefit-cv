import Stein.Logit

/-! # Ridge logistic regression and the fixed rule share mass, given a lower bound for the counts -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace LogPair

lemma common_log {C a l : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hcnt : ∀ s ∈ box K b C, a ≤ (RidgeLogistic.cv K b hd l hl).tableLaw.real (countIs s)) :
    Table.commonMeasure K b C a ≤ P K b hd hl := by
  have hw : ∀ e, ENNReal.ofReal (Table.wgt K b C a e) ≤ P K b hd hl {e} := by
    intro e
    unfold Table.wgt
    split_ifs with he
    · rw [← ofReal_measureReal (measure_ne_top _ _), logit_atom]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hcnt _ he) (Nat.cast_nonneg _))
    · simp
  refine Measure.le_iff.mpr fun A hA => ?_
  conv_rhs => rw [← Measure.sum_smul_dirac (P K b hd hl)]
  rw [Table.commonMeasure, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  refine tsum_le_tsum fun e => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hw e) (by simp)

end LogPair

theorem item5_sharedMass_of_counts (lam : ℝ) (hlam : 0 < lam)
    (d : ℕ → ℕ) (hd : ∀ b, 0 < d b)
    (u : ∀ b, Row (d b)) (hu : ∀ b, ‖u b‖ = 1)
    (hl : ∃ c > 0, ∀ᶠ b in atTop, ∀ s ∈ box 2 b 1,
      c / (b:ℝ) ≤ (RidgeLogistic.cv 2 b (hd b) lam hlam).tableLaw.real (countIs s)) :
    let PF := fun b => Rule.fixed.cv 2 b (hd b) (u b) (hu b)
    let PL := fun b => RidgeLogistic.cv 2 b (hd b) lam hlam
    ∃ δ > 0, ∀ᶠ b in atTop, SharesMass (PF b).tableLaw (PL b).tableLaw δ := by
  intro PF PL
  obtain ⟨c,hc,hcl⟩ := hl
  obtain ⟨a,δ,ha,hδ,b₀,hb⟩ := LatticeLB.theorem1_item1_complete
    (k:=2) le_rfl (show (0:ℝ) < 1 by norm_num)
  let α := min a c / a
  have hα : 0 < α := div_pos (lt_min ha hc) ha
  have hα' : α ≤ 1 := (div_le_one ha).mpr (min_le_left _ _)
  refine ⟨α * δ,mul_pos hα hδ,?_⟩
  filter_upwards [hcl,eventually_ge_atTop b₀] with b h hbb
  obtain ⟨hs,hcnt,_,_⟩ := hb b hbb
  let m := a * (b:ℝ)^(-(2:ℝ)/2)
  have hm : 0 ≤ m := by unfold m; positivity
  let ν := Table.commonMeasure 2 b 1 (α*m)
  let r := MomentRule.fixedDir (u b) (hu b)
  refine ⟨ν.map encode,?_,?_,?_⟩
  · change _ ≤ (r.cv (K:=2) (b:=b) (stdRow (d b)) (Measure.dirac ())).tableLaw
    rw [table_transport]
    apply Measure.map_mono _ encode_meas
    apply Table.commonMeasure_le
    exact fun s ht => (mul_le_of_le_one_left hm hα').trans
      (hcnt (d b) (hd b) Unit (Measure.dirac ()) (liftRule r) s ht)
  · unfold PL; rw [LogPair.tab_law]
    apply Measure.map_mono _ encode_meas
    apply LogPair.common_log
    intro s ht
    apply le_trans _ (h s ht)
    have he : α*m = min a c / (b:ℝ) := by
      unfold α m
      rw [show -(2:ℝ)/2 = -1 by norm_num,Real.rpow_neg_one,← mul_assoc,div_mul_cancel₀ _ ha.ne',
        div_eq_mul_inv]
    rw [he]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  · rw [measureReal_def,Measure.map_apply encode_meas MeasurableSet.univ,Set.preimage_univ,
      ← measureReal_def]
    unfold ν
    rw [Table.commonMeasure_mass (mul_nonneg hα.le hm),← mul_sum]
    exact mul_le_mul_of_nonneg_left hs hα.le
end CVBasics.Statements.Section02
