import Stein.TwoFolds

/-! # The true variances of the centroid rule and of the fixed rule differ by at least 1/256 -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace SignPair
open Chatterjee

def score (p : XY b) := ((avg sgn p.1)^2 + (avg sgn p.2)^2 +
    2 * (cross p.1 * cross p.2)) / 8

lemma score_eq (hb : 0 < b) (p : XY b × Seeds)
    (hx : ∀ i, p.1.1 i ≠ 0) (hy : ∀ i, p.1.2 i ≠ 0) :
    (C b).F (pack p) ^ 2 = score p.1 := by
  rw [CVProblem.F, risk, CVProblem.RHat, Fintype.sum_prod_type, Fin.sum_univ_two,
    count_fold hb p 0 1 (by decide) hx, count_fold hb p 1 0 (by decide) hy, val0, val1,
    mul_pow, Real.sq_sqrt (by positivity)]
  let X := ∑ i, sgn (p.1.1 i)
  let Y := ∑ i, sgn (p.1.2 i)
  let s := sgn (avg id p.1.1)
  let t := sgn (avg id p.1.2)
  have hs : s^2 = 1 := sgn_sq _
  have ht : t^2 = 1 := sgn_sq _
  have hh : 0 < (b:ℝ) := by exact_mod_cast hb
  push_cast
  change 2 * (b:ℝ) * ((2 * (b:ℝ))⁻¹ * (((b:ℝ) - X*t)/2 + ((b:ℝ) - Y*s)/2) - 1/2)^2 =
    (((Real.sqrt b)⁻¹ * X)^2 + ((Real.sqrt b)⁻¹ * Y)^2 +
      2 * (((Real.sqrt b)⁻¹ * X * s) * ((Real.sqrt b)⁻¹ * Y * t))) / 8
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring_nf
  simp only [hs,ht]
  ring

lemma good : ∀ᵐ z ∂Z b, ∀ i, z i ≠ 0 := by
  rw [ae_all_iff]; intro i
  have he : ∀ᵐ x ∂G, x ≠ 0 := by
    exact ae_iff.mpr (by simpa using LatticeLB.gauss_singleton 0)
  exact (measurePreserving_eval (fun _ : Fin b => G) i).quasiMeasurePreserving.ae he

lemma score_integral (hb : 0 < b) :
    (∫ p, score p ∂(Z b).prod (Z b)) =
    1 / 4 + (∫ z, cross z ∂Z b)^2 / 4 := by
  have ha := avg_lp (b := b) sgn_lp
  have hi := ha.integrable_sq
  have hc : MemLp cross 2 (Z b) := by
    apply ha.mono
    · exact (ha.aestronglyMeasurable.mul
        (sgn_meas.comp (avg_std hb).measurable).aestronglyMeasurable)
    · exact Eventually.of_forall fun z => by simp [cross,Real.norm_eq_abs,sgn_abs]
  have hp : Integrable (fun p : XY b => cross p.1 * cross p.2) ((Z b).prod (Z b)) :=
    (hc.comp_measurePreserving measurePreserving_fst).integrable_mul
      (hc.comp_measurePreserving measurePreserving_snd)
  unfold score
  erw [integral_div, integral_add ((hi.comp_fst _).add (hi.comp_snd _)) (hp.const_mul 2),
    integral_add (hi.comp_fst _) (hi.comp_snd _), integral_const_mul, integral_prod_mul]
  rw [integral_fun_fst (fun z => avg sgn z ^ 2), integral_fun_snd (fun z => avg sgn z ^ 2),
    avg_sgn_sq hb]
  simp only [probReal_univ,one_smul]
  ring

theorem centroid_formula (hb : 0 < b) :
    (C b).sSq = 1 / 4 + (∫ z, cross z ∂Z b)^2 / 4 := by
  have h := pack_pres (b := b)
  rw [CVProblem.sSq, ← h.map_eq, integral_map h.measurable.aemeasurable
    ((C b).measurable_F.pow_const 2).aestronglyMeasurable, ← score_integral hb]
  have he : ∀ᵐ p ∂joint b, (C b).F (pack p)^2 = score p.1 := by
    have h₀ : MeasurePreserving (fun p : XY b × Seeds => p.1.1) (joint b) (Z b) :=
      measurePreserving_fst.comp measurePreserving_fst
    have h₁ : MeasurePreserving (fun p : XY b × Seeds => p.1.2) (joint b) (Z b) :=
      measurePreserving_snd.comp measurePreserving_fst
    filter_upwards [h₀.quasiMeasurePreserving.ae good, h₁.quasiMeasurePreserving.ae good]
      with p hx hy
    exact score_eq hb p hx hy
  rw [integral_congr_ae he, joint, integral_fun_fst score, probReal_univ, one_smul]

theorem separation (hb : 0 < b) : 1/256 ≤ (C b).sSq - (F b).sSq := by
  have he : (F b).sSq = 1/4 :=
    fixed_sSq le_rfl hb (by decide : 0 < 1) _ (MomentRule.norm_e0 _)
  rw [centroid_formula hb, he]
  nlinarith [correlation hb]

end SignPair
end CVBasics.Statements.Section02
