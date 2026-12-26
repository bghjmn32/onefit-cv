import Stein.Local

/-! # Density of a centred Gaussian vector with a given covariance matrix -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open Matrix
open scoped MatrixOrder
lemma gamma_psd (hK : 2 ≤ K) {H : ℝ} (h0 : 0 ≤ H) (h1 : H ≤ 1) :
    (GammaH K H).PosSemidef := by
  let c := H / (2 * Real.pi * ((K:ℝ)-1))
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hp : 0 < (K:ℝ)-1 := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ 1/4 - c := by
    refine sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2 * Real.pi * ((K:ℝ)-1))).mpr ?_)
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hk) Real.pi_pos.le]
  let a : Fin K → ℝ := fun _ => 1
  have he : GammaH K H = (1/4-c) • (1 : Matrix (Fin K) (Fin K) ℝ) +
      c • vecMulVec a (star a) := by
    ext i j; by_cases h : i = j <;> simp [GammaH,h,a,vecMulVec,c]
  rw [he]
  exact (PosSemidef.one.smul hd).add ((posSemidef_vecMulVec_self_star a).smul hc)

lemma dens_cont (Γ : Matrix (Fin K) (Fin K) ℝ) : Continuous (gaussDens Γ) := by
  unfold gaussDens Matrix.mulVec dotProduct
  fun_prop

lemma dens_prod (S : Matrix (Fin K) (Fin K) ℝ) (hs : Sᵀ = S) (hd : S.det ≠ 0)
    (x : Fin K → ℝ) :
    gaussDens (S*S) (S *ᵥ x) = |S.det⁻¹| * ∏ i, gaussianPDFReal 0 1 (x i) := by
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have he : (S *ᵥ x) ⬝ᵥ ((S*S)⁻¹ *ᵥ (S *ᵥ x)) = ∑ i, (x i)^2 := by
    rw [Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul _ hu, Matrix.mul_one, ← vecMul_transpose S x, hs, ← dotProduct_mulVec,
      mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    simp [dotProduct,sq]
  have hnorm : (2 * Real.pi) ^ (-(K:ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ ^ K := by
    rw [neg_div,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow,inv_pow,
      show (K:ℝ) / 2 = 1/2 * (K:ℝ) by ring,Real.rpow_mul_natCast (by positivity)]
  have he' : (-(1/2:ℝ)) * (∑ i, (x i)^2) = ∑ i, -(x i)^2 / 2 :=
    by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [gaussDens,he,det_mul,← sq,show -(1:ℝ)/2 = -(1/2:ℝ) by ring,Real.rpow_neg (sq_nonneg _),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,abs_inv,hnorm,he',Real.exp_sum]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]
  ring

lemma dens_one {Γ : Matrix (Fin K) (Fin K) ℝ} (hp : Γ.PosSemidef) (hd : 0 < Γ.det) :
    (∫ x, gaussDens Γ x) = 1 := by
  let S := CFC.sqrt Γ
  have he : S*S = Γ := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have hs : Sᵀ = S := by
    have hh := (CFC.sqrt_nonneg Γ).posSemidef.isHermitian.eq
    ext i j; simpa [S] using congrArg (fun M => M i j) hh
  have hn : S.det ≠ 0 := by
    intro hz; rw [← he,det_mul,hz,zero_mul] at hd; exact lt_irrefl _ hd
  have ht := integral_map (μ := volume) S.mulVecLin.continuous_of_finiteDimensional.measurable.aemeasurable
    (dens_cont Γ).measurable.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at ht
  have hh (x : Fin K → ℝ) : gaussDens Γ (S.mulVecLin x) =
      |S.det⁻¹| * ∏ i, gaussianPDFReal 0 1 (x i) := by
    rw [← he]; exact dens_prod S hs hn x
  have h1 : (∫ x : Fin K → ℝ, ∏ i, gaussianPDFReal 0 1 (x i)) = 1 := by
    change (∫ x, ∏ i : Fin K, gaussianPDFReal 0 1 (x i) ∂Measure.pi (fun _ => volume)) = 1
    rw [integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)]
    simp [integral_gaussianPDFReal_eq_one _ one_ne_zero]
  simp_rw [hh,integral_const_mul,h1] at ht
  exact mul_left_cancel₀ (abs_ne_zero.mpr (inv_ne_zero hn)) ht
end CVBasics.Statements.Section02
