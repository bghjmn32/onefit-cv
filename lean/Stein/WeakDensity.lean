import Stein.TVLimit

/-! # Integrals against a Gaussian vector through its density -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BoundedContinuousFunction
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open Matrix
open scoped MatrixOrder
def whitened (x : Fin K → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)
lemma white_nn (x : Fin K → ℝ) : 0 ≤ whitened x :=
  prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma white_measure :
    Measure.pi (fun _ : Fin K => gaussianReal 0 1) =
      volume.withDensity (fun x => ENNReal.ofReal (whitened x)) := by
  refine Measure.pi_eq fun s _ => ?_
  have hi : Integrable (whitened (K := K)) volume :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (μ := fun _ => volume) (fun _ => integrable_gaussianPDFReal _ _)
  rw [withDensity_apply' _ _, ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (Eventually.of_forall white_nn)]
  change ENNReal.ofReal (∫ x in Set.univ.pi s, ∏ i, gaussianPDFReal 0 1 (x i)
    ∂Measure.pi (fun _ => volume)) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)]
  simp_rw [gaussianReal_apply_eq_integral 0 (one_ne_zero)]
  let v (i) := ∫ x in s i, gaussianPDFReal 0 1 x
  have hn (i) : 0 ≤ v i := integral_nonneg (gaussianPDFReal_nonneg _ _)
  suffices hh : ∀ t : Finset (Fin K), ENNReal.ofReal (∏ i ∈ t, v i) =
      ∏ i ∈ t, ENNReal.ofReal (v i) from hh univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi, ENNReal.ofReal_mul (hn i),ih]

lemma gauss_test {Γ : Matrix (Fin K) (Fin K) ℝ} (hp : Γ.PosSemidef) (hd : 0 < Γ.det)
    (f : Row K → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂multivariateGaussian 0 Γ) = ∫ x, gaussDens Γ x * f (WithLp.toLp 2 x) := by
  let S := CFC.sqrt Γ
  have he : S*S = Γ := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have hs : Sᵀ = S := by
    have hh := (CFC.sqrt_nonneg Γ).posSemidef.isHermitian.eq
    ext i j; simpa [S] using congrArg (fun M => M i j) hh
  have hn : S.det ≠ 0 := by
    intro hz; rw [← he,det_mul,hz,zero_mul] at hd; exact lt_irrefl _ hd
  have hm : Measurable (fun x : Fin K → ℝ => gaussDens Γ x * f (WithLp.toLp 2 x)) :=
    (dens_cont Γ).measurable.mul (hf.comp (by fun_prop))
  have ht := integral_map (μ := volume) S.mulVecLin.continuous_of_finiteDimensional.measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at ht
  have hh (x : Fin K → ℝ) : gaussDens Γ (S.mulVecLin x) =
      |S.det⁻¹| * whitened x := by rw [← he]; exact dens_prod S hs hn x
  simp_rw [hh,mul_assoc,integral_const_mul] at ht
  rw [mul_left_cancel₀ (abs_ne_zero.mpr (inv_ne_zero hn)) ht]
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian,integral_map (by fun_prop)
      hf.aestronglyMeasurable,integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable; exact hf.comp (show Measurable (fun x : Row K => (0 : Row K) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ) x) by fun_prop)),
      white_measure,integral_withDensity_eq_integral_toReal_smul (by unfold whitened; fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [zero_add,ENNReal.toReal_ofReal (white_nn _),smul_eq_mul]
  rfl
end CVBasics.Statements.Section02
