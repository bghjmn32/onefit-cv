import Stein.RidgeConstants
import Stein.Overlap

/-! # Least squares under a change of scale: directions and losses -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open scoped MatrixOrder
open MomentRule
variable {v : ℝ}

lemma scaled_pres (hv : 0 < v) : MeasurePreserving (fun x : Row d => Real.sqrt v • x)
    (stdRow d) (scaledRow d v) := by
  refine ⟨by fun_prop, ?_⟩
  have he : CFC.sqrt (v • (1 : Matrix (Fin d) (Fin d) ℝ)) = Real.sqrt v • 1 := by
    have h : (Real.sqrt v • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 = v • 1 := by
      rw [sq, smul_mul_assoc, one_mul, smul_smul, Real.mul_self_sqrt hv.le]
    rw [← h, CFC.sqrt_sq _ (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg v)).nonneg]
  rw [stdRow, multivariateGaussian_zero_one, scaledRow, multivariateGaussian, he]
  simp

lemma scaled_inverse (hv : 0 < v) (A : Matrix (Fin d) (Fin d) ℝ) :
    (v • A)⁻¹ = v⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · let _ := invertibleOfNonzero hv.ne'
    rw [Matrix.inv_smul _ v h, invOf_eq_inv]
  · have hh : ¬ IsUnit (v • A).det := by
      rw [Matrix.det_smul]; simp [isUnit_iff_ne_zero] at h; simp [h]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hh, Matrix.nonsing_inv_apply_not_isUnit _ h,
      smul_zero]

lemma scaled_coef (hv : 0 < v) (l : ℝ) (m : Row d) (S : Matrix (Fin d) (Fin d) ℝ) :
    ridgeLSCoef l (Real.sqrt v • m) (v • S) =
      (Real.sqrt v)⁻¹ • ridgeLSCoef (l / v) m S := by
  have he : (Real.sqrt v • m).ofLp = Real.sqrt v • m.ofLp := rfl
  have hm : v • S + Matrix.vecMulVec (Real.sqrt v • m).ofLp (Real.sqrt v • m).ofLp +
      l • (1 : Matrix (Fin d) (Fin d) ℝ) =
      v • (S + Matrix.vecMulVec m.ofLp m.ofLp + (l/v) • 1) := by
    rw [he, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
      Real.mul_self_sqrt hv.le, smul_add, smul_add, smul_smul, mul_div_cancel₀ _ hv.ne']
  have hc : v⁻¹ * Real.sqrt v = (Real.sqrt v)⁻¹ := by
    have hp := Real.sqrt_pos.mpr hv
    field_simp
    nlinarith [Real.sq_sqrt hv.le]
  unfold ridgeLSCoef
  rw [hm, scaled_inverse hv, he, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hc]
  rfl

lemma scaled_norm (e w : Row d) (hv : 0 < v) : normalizeOr e (v • w) = normalizeOr e w := by
  by_cases hw : w = 0
  · simp [hw]
  rw [normalizeOr, normalizeOr, ite_eq_right (smul_ne_zero hv.ne' hw), ite_eq_right hw,
    norm_smul, Real.norm_of_nonneg hv.le, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hv.ne', mul_one]

lemma scaled_mean (t : Fin K) (z : Slot K b → Row d) (a : ℝ) :
    trainMean (trainSet t) (fun i => a • z i) = a • trainMean (trainSet t) z := by
  unfold trainMean
  rw [← Finset.smul_sum, smul_comm]

lemma scaled_cov (hv : 0 < v) (t : Fin K) (z : Slot K b → Row d) :
    trainCov (trainSet t) (fun i => Real.sqrt v • z i) = v • trainCov (trainSet t) z := by
  ext j k
  simp only [trainCov, Matrix.of_apply, Matrix.smul_apply, scaled_mean, PiLp.smul_apply, smul_eq_mul]
  simp_rw [show ∀ x y : ℝ, Real.sqrt v * x * (Real.sqrt v * y) = v * (x * y) from
    fun x y => by linear_combination x*y*Real.sq_sqrt hv.le]
  rw [← mul_sum]
  ring

def lsStd (K b : ℕ) {d : ℕ} (hd : 0 < d) (l : ℝ) :=
  (ridgeLS hd l).cv (K := K) (b := b) (stdRow d) (Measure.dirac ())
def scaleSample (v : ℝ) (ω : Sample K b (Row d) (Fin K → Unit)) :
    Sample K b (Row d) (Fin K → Unit) := (fun i => Real.sqrt v • ω.1 i, ω.2)

lemma sample_pres (hv : 0 < v) (hd : 0 < d) (l : ℝ) :
    MeasurePreserving (scaleSample v) (lsStd K b hd (l/v)).law (lsScaled K b hd l v).law :=
  (measurePreserving_pi (fun _ : Slot K b => stdRow d) (fun _ => scaledRow d v)
    (f := fun _ (x : Row d) => Real.sqrt v • x) (fun _ => scaled_pres hv)).prod (MeasurePreserving.id (Measure.pi fun _ : Fin K => Measure.dirac ()))

lemma chi_scale (hv : 0 < v) (x u : Row d) :
    chi (inner ℝ (Real.sqrt v • x) u) = chi (inner ℝ x u) := by
  rw [real_inner_smul_left]
  unfold chi
  by_cases h : inner ℝ x u < 0
  · rw [ite_eq_left h, ite_eq_left (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hv) h)]
  · rw [ite_eq_right h, ite_eq_right (not_lt.mpr (mul_nonneg (Real.sqrt_nonneg v) (not_lt.mp h)))]

lemma scale_dir (hv : 0 < v) (hd : 0 < d) (l : ℝ) (t : Fin K) (z : Slot K b → Row d) :
    let u := fun (l : ℝ) (w : Slot K b → Row d) => normalizeOr (e0 hd)
      (ridgeLSCoef l (trainMean (trainSet t) w) (trainCov (trainSet t) w))
    u l (fun i => Real.sqrt v • z i) = u (l/v) z := by
  dsimp only
  rw [scaled_mean t z, scaled_cov hv t z, scaled_coef hv l]
  exact scaled_norm _ _ (inv_pos.mpr (Real.sqrt_pos.mpr hv))

lemma scaled_loss (hv : 0 < v) (hd : 0 < d) (l : ℝ) (t : Fin K)
    (ω : Sample K b (Row d) (Fin K → Unit)) (x : Row d) :
    (lsScaled K b hd l v).foldLoss t (scaleSample v ω) (Real.sqrt v • x) =
    (lsStd K b hd (l/v)).foldLoss t ω x := by
  have he := congrArg (fun w : Row d => chi (inner ℝ x w)) (scale_dir hv hd l t ω.1)
  exact (chi_scale hv x _).trans he
end CVBasics.Statements.Section02
