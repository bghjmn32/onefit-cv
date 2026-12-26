import Stein.Gaussian
import Stein.Consequences

/-! # Signs and averages of independent normal variables -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace SignPair
open Chatterjee
abbrev G := gaussianReal 0 1
abbrev Z (b : ℕ) := Measure.pi fun _ : Fin b => G
def sgn (x : ℝ) : ℝ := if x < 0 then -1 else 1
lemma sgn_sq (x) : (sgn x)^2 = 1 := by unfold sgn; split <;> norm_num
lemma sgn_abs (x) : |sgn x| = 1 := by unfold sgn; split <;> norm_num
lemma sgn_meas : Measurable sgn := Measurable.ite measurableSet_Iio measurable_const measurable_const
lemma sgn_lp : MemLp sgn 2 G :=
  MemLp.of_bound sgn_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sgn_abs])
lemma id_lp : MemLp id 2 G := by simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
lemma sgn_zero : (∫ x, sgn x ∂G) = 0 := by
  have he : sgn = fun x => 1 - 2 * (Set.Iio 0).indicator (1 : ℝ → ℝ) x := by
    funext x; simp [Set.indicator,sgn]; split <;> norm_num
  have hi : Integrable ((Set.Iio 0).indicator (1 : ℝ → ℝ)) G :=
    (integrable_const _).indicator measurableSet_Iio
  rw [he, integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_indicator_one measurableSet_Iio, LatticeLB.Phi_zero]
  norm_num

lemma abs_mean : (25:ℝ)/32 ≤ ∫ x, |x| ∂G := by
  let g := gaussianPDFReal 0 1
  have hi : Integrable (fun x => g x * |x|) := by
    have hh : Integrable (fun x => |x|) G := IsGaussian.integrable_id.abs
    rw [G, gaussianReal, ite_eq_right one_ne_zero] at hh
    simpa only [toReal_gaussianPDF, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
        (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hh
  have hbot : Tendsto g atBot (𝓝 0) := by
    simpa [g,Function.comp_def, gaussianPDFReal_def] using
      density_vanish.comp (tendsto_neg_atBot_atTop (G := ℝ))
  have hl := integral_Iic_of_hasDerivAt_of_tendsto
    (a := 0) (density_deriv 0).continuousAt.continuousWithinAt
    (f' := fun x => g x * |x|) (fun x hx => by
      rw [abs_of_neg (show x < 0 from hx)]; exact density_deriv x) hi.integrableOn hbot
  have hr := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (density_deriv 0).neg.continuousAt.continuousWithinAt
    (f' := fun x => g x * |x|) (fun x hx => by
      rw [abs_of_pos (show 0 < x from hx)]
      simpa [g] using (density_deriv x).neg) hi.integrableOn density_vanish.neg
  rw [G, integral_gaussianReal_eq_integral_smul one_ne_zero]
  change _ ≤ ∫ x, g x * |x|
  rw [← integral_add_compl measurableSet_Iic hi, Set.compl_Iic, hl, hr]
  simp [gaussianPDFReal]
  have h : Real.sqrt (2*Real.pi) < 64/25 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  field_simp
  linarith

def errSq (x : ℝ) := (sgn x - x)^2
lemma err_small : (∫ x, errSq x ∂G) ≤ 7/16 := by
  have he : errSq = fun x => 1 + x^2 - 2 * |x| := by
    funext x; unfold errSq sgn; split
    · rename_i h; rw [abs_of_neg h]; ring
    · rename_i h; rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hs : (∫ x, x^2 ∂G) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub id_lp] at h
    simpa [G, integral_id_gaussianReal] using h
  have hi : Integrable (fun x : ℝ => x^2) G := id_lp.integrable_sq
  have ha : Integrable (fun x : ℝ => |x|) G := (id_lp.integrable (by norm_num)).abs
  erw [he, integral_sub ((integrable_const (1:ℝ)).add hi) (ha.const_mul 2),
    integral_const_mul, integral_add (integrable_const _) hi, hs]
  simp only [integral_const,probReal_univ, one_smul]
  linarith [abs_mean]

def avg (g : ℝ → ℝ) (z : Fin b → ℝ) := (Real.sqrt b)⁻¹ * ∑ i, g (z i)
lemma avg_lp {g : ℝ → ℝ} (hg : MemLp g 2 G) : MemLp (avg (b := b) g) 2 (Z b) := by
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro i _
  exact hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin b => G) i)
lemma avg_sq (hb : 0 < b) {g : ℝ → ℝ} (hg : MemLp g 2 G) (h0 : (∫ x, g x ∂G) = 0) :
    (∫ z, (avg g z)^2 ∂Z b) = ∫ x, g x ^ 2 ∂G := by
  have hh (i : Fin b) : Integrable (fun z => g (z i)) (Z b) :=
    (hg.comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  have he (i : Fin b) : (∫ z, g (z i) ∂Z b) = 0 :=
    (integral_comp_eval (μ := fun _ => G) (i := i) hg.aestronglyMeasurable).trans h0
  have hm : (∫ z, avg g z ∂Z b) = 0 := by
    unfold avg; rw [integral_const_mul, integral_finsetSum _ (fun i _ => hh i)]
    simp [he]
  have hvar := variance_sum_pi (X := fun _ : Fin b => g) (μ := fun _ => G) (fun _ => hg)
  have hx : variance (avg g) (Z b) = variance g G := by
    rw [show (avg g : (Fin b → ℝ) → ℝ) = fun z =>
      (Real.sqrt b)⁻¹ * (∑ i : Fin b, fun w : Fin b → ℝ => g (w i)) z by ext; simp [avg],
      variance_const_mul, Z, hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  rw [variance_eq_integral (avg_lp hg).aemeasurable, hm, variance_eq_integral hg.aemeasurable,
    h0] at hx
  simpa only [sub_zero] using hx
end SignPair
end CVBasics.Statements.Section02
