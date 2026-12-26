import Stein.SecBase
import ProbabilityApproximation.Stein.IndicatorSolution

/-! # The fixed rule: its true variance is 1/4 -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]

def err (u : Row d) (x : Row d) := chi (inner ℝ x u)
lemma err_meas (u : Row d) : Measurable (err u) :=
  measurable_chi.comp (measurable_id.inner measurable_const)
lemma err_lp (u : Row d) : MemLp (err u) 2 (stdRow d) := by
  refine MemLp.of_bound (err_meas u).aestronglyMeasurable 1 (Eventually.of_forall ?_)
  intro x; unfold err chi; split <;> simp
lemma err_mean (u : Row d) (hu : ‖u‖ = 1) : (∫ x, err u x ∂stdRow d) = 1 / 2 := by
  let L := InnerProductSpace.toDual ℝ (Row d) u
  have he : err u = chi ∘ L := by
    funext x; simp [err,L,real_inner_comm x u]
  have hm : (stdRow d).map L = gaussianReal 0 1 := by
    rw [stdRow, multivariateGaussian_zero_one, IsGaussian.map_eq_gaussianReal,
      variance_dual_stdGaussian]
    have hn : ‖L‖ = 1 := (InnerProductSpace.toDual ℝ (Row d)).norm_map u |>.trans hu
    have hz : (∫ x, L x ∂stdGaussian (Row d)) = 0 := by
      exact (L.integral_comp_comm (μ := stdGaussian (Row d)) IsGaussian.integrable_id).trans
        (by simp [integral_id_stdGaussian])
    rw [hz, hn]; simp
  rw [he, show chi = (Set.Iio (0:ℝ)).indicator (1 : ℝ → ℝ) by ext; simp [chi, Set.indicator]]
  have ha := integral_map (μ := stdRow d) L.continuous.measurable.aemeasurable
    (f := (Set.Iio (0:ℝ)).indicator (1 : ℝ → ℝ))
    ((by fun_prop : Measurable (1 : ℝ → ℝ)).indicator measurableSet_Iio).aestronglyMeasurable
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simp only [Function.comp_apply]
  rw [← ha, hm, integral_indicator_one measurableSet_Iio, ← cdf_gaussian_zero, cdf_eq_real,
    measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

lemma err_variance (u : Row d) (hu : ‖u‖ = 1) : variance (err u) (stdRow d) = 1 / 4 := by
  have he : err u ^ 2 = err u := by
    funext x; simp only [Pi.pow_apply, err, chi]; split <;> norm_num
  rw [variance_eq_sub (err_lp u), he, err_mean u hu]; norm_num

lemma fixed_sSq (hK : 2 ≤ K) (hb : 0 < b) (hd : 0 < d) (u : Row d) (hu : ‖u‖ = 1) :
    (Rule.fixed.cv K b hd u hu).sSq = 1 / 4 := by
  let ν := Measure.pi fun _ : Slot K b => stdRow d
  let Y : (Slot K b → Row d) → ℝ := ∑ i : Slot K b, fun z => err u (z i)
  have hy (z : Slot K b → Row d) : Y z = ∑ i, err u (z i) := by simp [Y]
  have hyv : variance Y ν = ((K * b : ℕ) : ℝ) * (1 / 4) := by
    have hv := variance_sum_pi (X := fun _ : Slot K b => err u)
      (μ := fun _ => stdRow d) (fun _ => err_lp u)
    simpa [err_variance u hu, Slot, Y, ν] using hv
  have hym : Measurable Y := by
    simp only [funext hy]
    exact Finset.measurable_sum _ fun _ _ => (err_meas _).comp (measurable_pi_apply _)
  have hy0 : (∫ z, Y z ∂ν) = ((K * b : ℕ) : ℝ) * (1 / 2) := by
    simp_rw [hy]
    have hi (i : Slot K b) : Integrable (fun z => err u (z i)) ν :=
      ((err_lp u).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have he (i : Slot K b) : (∫ z, err u (z i) ∂ν) = 1 / 2 :=
      (integral_comp_eval (μ := fun _ => stdRow d) (i := i)
        (err_meas u).aestronglyMeasurable).trans (err_mean u hu)
    simp [he, Slot]
  let Q := Rule.fixed.cv K b hd u hu
  have hK' : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hr (ω) : Q.RBar ω = 1 / 2 := by
    have hrt (t : Fin K) : Q.R t ω = 1 / 2 := err_mean u hu
    rw [CVProblem.RBar]; simp_rw [hrt]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have he (ω) : Q.F ω ^ 2 =
      ((K * b : ℕ) : ℝ)⁻¹ * (Y ω.1 - ∫ z, Y z ∂ν)^2 := by
    rw [CVProblem.F, hr, hy0, CVProblem.RHat]
    change (Real.sqrt _ * (_ * (∑ i, err u (ω.1 i)) - _))^2 = _
    rw [← hy, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
    field_simp
  change (∫ ω, Q.F ω ^ 2 ∂Q.law) = _
  simp_rw [he]
  have hp : MeasurePreserving Prod.fst Q.law ν := measurePreserving_fst
  have hsm : Measurable (fun z => (Y z - ∫ z, Y z ∂ν)^2) := by fun_prop
  rw [integral_const_mul, ← integral_map hp.measurable.aemeasurable hsm.aestronglyMeasurable,
    hp.map_eq, ← variance_eq_integral hym.aemeasurable, hyv, Nat.cast_mul]
  field_simp
end CVBasics.Statements.Section02
