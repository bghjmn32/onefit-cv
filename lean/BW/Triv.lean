import BW.Level
/-! # A trivial problem for small fold sizes -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

/-- The input space has a single point, the rule always answers `false`, and the label is a fair
coin. -/
noncomputable def triv : BProb Unit := ⟨fun _ _ => false, coin.map fun y => ((), y)⟩

lemma measurable_unitPair : Measurable fun y : Bool => ((), y) := Measurable.of_discrete

instance : IsProbabilityMeasure triv.law :=
  (Measure.isProbabilityMeasure_map_iff measurable_unitPair.aemeasurable).2 inferInstance

lemma triv_err (S : Multiset (Unit × Bool)) (z : Unit × Bool) : err01 triv.rule S z = if z.2 = true then 1 else 0 := by
  unfold err01 triv
  cases z.2 <;> simp

lemma triv_risk : ∫ z : Unit × Bool, (if z.2 = true then (1 : ℝ) else 0) ∂triv.law = 1 / 2 := by
  have e : triv.law = coin.map fun y => ((), y) := rfl
  rw [e, integral_map measurable_unitPair.aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Fintype.sum_bool, coin_real, coin_real]
  simp

lemma triv_resid {K b : ℕ} (x : Pt K b → Unit × Bool) (p : Pt K b) :
    resid (err01 triv.rule) triv.law x p = (if (x p).2 = true then (1 : ℝ) else 0) - 1 / 2 := by
  unfold resid lossTable foldRisk
  simp_rw [triv_err]
  rw [triv_risk]

lemma triv_mean {K b : ℕ} (p : Pt K b) :
    ∫ x : Pt K b → Unit × Bool, ((if (x p).2 = true then (1 : ℝ) else 0) - 1 / 2) ∂sampleLaw K b triv.law = 0 := by
  have mp : MeasurePreserving (fun x : Pt K b → Unit × Bool => x p) (sampleLaw K b triv.law) triv.law :=
    measurePreserving_eval (fun _ : Pt K b => triv.law) p
  have h := mp.map_eq
  have e : ∫ x : Pt K b → Unit × Bool, ((if (x p).2 = true then (1 : ℝ) else 0) - 1 / 2) ∂sampleLaw K b triv.law
      = ∫ z : Unit × Bool, ((if z.2 = true then (1 : ℝ) else 0) - 1 / 2) ∂((sampleLaw K b triv.law).map fun x => x p) :=
    (integral_map mp.measurable.aemeasurable (f := fun z : Unit × Bool => (if z.2 = true then (1 : ℝ) else 0) - 1 / 2)
      (Measurable.of_discrete).aestronglyMeasurable).symm
  rw [e, h, integral_sub Integrable.of_finite Integrable.of_finite, triv_risk]
  simp

lemma triv_D {K b : ℕ} (hK : 0 < K) (hb : 0 < b) : triv.D K b = 1 / 4 := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : ∀ p : Pt K b, ∫ x, resid (err01 triv.rule) triv.law x p ^ 2 ∂sampleLaw K b triv.law = 1 / 4 := fun p => by
    have : ∀ x : Pt K b → Unit × Bool, resid (err01 triv.rule) triv.law x p ^ 2 = 1 / 4 := fun x => by
      rw [triv_resid]; split_ifs <;> norm_num
    simp_rw [this]; simp
  unfold BProb.D Dn
  simp_rw [e]
  rw [Finset.sum_const, nsmul_eq_mul, show ((Finset.univ : Finset (Pt K b)).card : ℝ) = K * b from card_Pt]
  field_simp

lemma triv_C {K b : ℕ} : triv.C K b = 0 := by
  have ind := iIndepFun_pi (ι := Pt K b) (μ := fun _ => triv.law) (X := fun _ (z : Unit × Bool) => z)
    fun _ => measurable_id.aemeasurable
  have e : ∀ p q : Pt K b, p.1 ≠ q.1 →
      ∫ x, resid (err01 triv.rule) triv.law x p * resid (err01 triv.rule) triv.law x q ∂sampleLaw K b triv.law = 0 := fun p q hpq => by
    simp_rw [triv_resid]
    have i := ind.indepFun (show p ≠ q from fun h => hpq (by rw [h]))
    have h := i.integral_fun_comp_mul_comp (f := fun z : Unit × Bool => (if z.2 = true then (1 : ℝ) else 0) - 1 / 2)
      (g := fun z : Unit × Bool => (if z.2 = true then (1 : ℝ) else 0) - 1 / 2) (measurable_pi_apply p).aemeasurable
      (measurable_pi_apply q).aemeasurable (Measurable.of_discrete).aestronglyMeasurable (Measurable.of_discrete).aestronglyMeasurable
    refine h.trans ?_
    have m := triv_mean (K := K) (b := b) p
    unfold sampleLaw at m
    rw [m, zero_mul]
  unfold BProb.C Cn
  have z : ∀ p q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else
      ∫ x, resid (err01 triv.rule) triv.law x p * resid (err01 triv.rule) triv.law x q ∂sampleLaw K b triv.law) = 0 := fun p q => by
    split_ifs with h
    · rfl
    · exact e p q h
  simp_rw [z]; simp

end PriceOfTable.BW
