import LengthBound.Spectrum
/-! # The log density of one centred normal law with respect to another

For positive definite covariance matrices `S₀` and `S₁`, the log density of `N(0, S₁)` with respect to `N(0, S₀)` has under `N(0, S₀)` the law
of `∑ i, (h i ξ i² + log (1 - h i)) / 2`, where the `ξ i` are independent standard normal variables and the `h i` are the eigenvalues of
`1 - S₁⁻¹ S₀` (`log_density_normal`). -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix MatrixOrder

namespace LengthBound

/-- The density of a product law is the product of the densities. -/
lemma pi_withDensity {ι : Type*} [Fintype ι] {m : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (m i)] {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((m i).withDensity (f i))] :
    Measure.pi (fun i => (m i).withDensity (f i)) = (Measure.pi m).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have e : (Set.univ.pi s).indicator (fun x : ι → ℝ => ∏ i, f i (x i)) = fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, e,
    lintegral_prod_eq_prod_lintegral_of_indepFun univ (fun i (x : ι → ℝ) => (s i).indicator (f i) (x i))
      (iIndepFun_pi (X := fun i => (s i).indicator (f i)) fun i => ((hf i).indicator (hs i)).aemeasurable)
      (fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i))]
  refine prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval m i).lintegral_comp ((hf i).indicator (hs i))

/-- `N(0, v)` has density `exp ((h x² + log (1 - h)) / 2)` with respect to `N(0, 1)`, where `h = 1 - 1 / v`. -/
lemma gauss_density {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v = (gaussianReal 0 1).withDensity fun x =>
    ENNReal.ofReal (Real.exp (((1 - (v : ℝ)⁻¹) * x ^ 2 + Real.log (1 - (1 - (v : ℝ)⁻¹))) / 2)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1; funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have h1 : Real.exp (Real.log (v : ℝ)⁻¹ / 2) = (√(v : ℝ))⁻¹ := by
    rw [← Real.log_sqrt (by positivity), Real.exp_log (Real.sqrt_pos.2 (by positivity)), Real.sqrt_inv]
  rw [show 1 - (1 - (v : ℝ)⁻¹) = (v : ℝ)⁻¹ by ring, add_div, Real.exp_add, h1, Real.sqrt_mul (by positivity) (v : ℝ), mul_inv,
    show -x ^ 2 / (2 * (v : ℝ)) = -x ^ 2 / 2 + (1 - (v : ℝ)⁻¹) * x ^ 2 / 2 by field_simp; ring, Real.exp_add]
  ring

/-- The density of the image under a map with a measurable left inverse. -/
lemma map_withDensity_of_leftInverse {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {g : E → ℝ≥0∞} (hg : Measurable g)
    {f : E → F} (hf : Measurable f) {f' : F → E} (hf' : Measurable f') (h : ∀ x, f' (f x) = x) :
    (μ.withDensity g).map f = (μ.map f).withDensity fun y => g (f' y) := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  refine Eq.trans ?_ (setLIntegral_map (f := fun y => g (f' y)) hs (hg.comp hf') hf).symm
  simp only [h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A linear image of independent centred normal variables. -/
lemma map_pi_gauss (B : Matrix ι ι ℝ) (v : ι → ℝ≥0) :
    (Measure.pi fun i => gaussianReal 0 (v i)).map (fun x => WithLp.toLp 2 (B *ᵥ x))
      = multivariateGaussian 0 (B * Matrix.diagonal (fun i => (v i : ℝ)) * Bᵀ) := by
  have hS : (B * Matrix.diagonal (fun i => (v i : ℝ)) * Bᵀ).PosSemidef := by
    have h := (Matrix.PosSemidef.diagonal (d := fun i => (v i : ℝ)) fun i => (v i).2).mul_mul_conjTranspose_same B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
  ext t
  have h1 : charFun ((Measure.pi fun i => gaussianReal 0 (v i)).map (fun x => WithLp.toLp 2 (B *ᵥ x))) t
      = charFun ((Measure.pi fun i => gaussianReal 0 (v i)).map (WithLp.toLp 2)) (WithLp.toLp 2 (Bᵀ *ᵥ t.ofLp)) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h2 : inner ℝ (WithLp.toLp 2 (B *ᵥ x)) t = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (Bᵀ *ᵥ t.ofLp)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp only [h2]
  rw [h1, charFun_pi, charFun_multivariateGaussian hS]
  simp only [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  have h3 : t.ofLp ⬝ᵥ (B * Matrix.diagonal (fun i => (v i : ℝ)) * Bᵀ) *ᵥ t.ofLp = ∑ i, (v i : ℝ) * (Bᵀ *ᵥ t.ofLp) i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [h3]
  push_cast
  simp [Finset.sum_div]

/-- Two positive definite matrices are `B Bᵀ` and `B diag(v) Bᵀ` for one invertible `B`. -/
lemma exists_common_factor {S₀ S₁ : Matrix ι ι ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) : ∃ (B : Matrix ι ι ℝ) (v : ι → ℝ≥0),
    IsUnit B ∧ (∀ i, v i ≠ 0) ∧ S₀ = B * Bᵀ ∧ S₁ = B * Matrix.diagonal (fun i => (v i : ℝ)) * Bᵀ := by
  have hR : CFC.sqrt S₀ * CFC.sqrt S₀ = S₀ := CFC.sqrt_mul_sqrt_self _ h₀.posSemidef.nonneg
  have hRt : (CFC.sqrt S₀)ᵀ = CFC.sqrt S₀ := by
    have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S₀)).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  set R := CFC.sqrt S₀
  have hdet : IsUnit R.det := by
    have h := (Matrix.isUnit_iff_isUnit_det S₀).1 h₀.isUnit
    rw [← hR, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hRu : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).2 hdet
  have hW : (R⁻¹ * S₁ * R⁻¹).PosDef := by
    have h := h₁.mul_mul_conjTranspose_same (B := R⁻¹) (Matrix.vecMul_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.2 hRu))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hRt] at h
  have hU := hW.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hU
  have hUU := Unitary.mul_star_self_of_mem hW.isHermitian.eigenvectorUnitary.2
  set U : Matrix ι ι ℝ := (hW.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU hUU
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ≥0, ∀ i, (v i : ℝ) = hW.isHermitian.eigenvalues i :=
    ⟨fun i => ⟨_, (hW.eigenvalues_pos i).le⟩, fun _ => rfl⟩
  have hd : (RCLike.ofReal ∘ hW.isHermitian.eigenvalues : ι → ℝ) = fun i => (v i : ℝ) := funext fun i => (hv i).symm
  rw [hd] at hU
  refine ⟨R * U, v, hRu.mul (IsUnit.of_mul_eq_one _ hUU), fun i h => ?_, ?_, ?_⟩
  · exact (hW.eigenvalues_pos i).ne' (by rw [← hv i, h, NNReal.coe_zero])
  · rw [Matrix.transpose_mul, hRt, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, hR]
  · rw [Matrix.transpose_mul, hRt]
    calc S₁ = R * (R⁻¹ * S₁ * R⁻¹) * R := by
          rw [Matrix.mul_assoc R⁻¹, ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
      _ = _ := by
          rw [hU]; simp only [Matrix.mul_assoc]

/-- The traces of the powers of `1 - S₁⁻¹ S₀`, and the determinant of `S₁⁻¹ S₀`. -/
lemma trace_pow_common_factor {B : Matrix ι ι ℝ} (hB : IsUnit B) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) {H : Matrix ι ι ℝ}
    (hH : H = 1 - (B * Matrix.diagonal (fun i => (v i : ℝ)) * Bᵀ)⁻¹ * (B * Bᵀ)) :
    (∀ k, (H ^ k).trace = ∑ i, (1 - (v i : ℝ)⁻¹) ^ k) ∧ (1 - H).det = ∏ i, (1 - (1 - (v i : ℝ)⁻¹)) := by
  have hv' : ∀ i, (v i : ℝ) ≠ 0 := fun i => NNReal.coe_ne_zero.2 (hv i)
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  obtain ⟨u, hu⟩ : IsUnit Bᵀ := (Matrix.isUnit_iff_isUnit_det Bᵀ).2 (by rwa [Matrix.det_transpose])
  have hD : Matrix.diagonal (fun i => (v i : ℝ)) * Matrix.diagonal (fun i => (v i : ℝ)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (hv' i))
  have hinv : (B * Matrix.diagonal (fun i => (v i : ℝ)) * Bᵀ)⁻¹ = (↑u⁻¹ : Matrix ι ι ℝ) * Matrix.diagonal (fun i => (v i : ℝ)⁻¹) * B⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hu]
    calc _ = B * Matrix.diagonal (fun i => (v i : ℝ)) * ((u : Matrix ι ι ℝ) * (↑u⁻¹ : Matrix ι ι ℝ))
          * Matrix.diagonal (fun i => (v i : ℝ)⁻¹) * B⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc B, hD, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
  have h1 : 1 - H = (↑u⁻¹ : Matrix ι ι ℝ) * Matrix.diagonal (fun i => (v i : ℝ)⁻¹) * u := by
    rw [hH, sub_sub_cancel, hinv, ← hu, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have h2 : H = (↑u⁻¹ : Matrix ι ι ℝ) * Matrix.diagonal (fun i => 1 - (v i : ℝ)⁻¹) * u := by
    have h3 : Matrix.diagonal (fun i => 1 - (v i : ℝ)⁻¹) = 1 - Matrix.diagonal (fun i => (v i : ℝ)⁻¹) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul, ← h1, sub_sub_cancel]
  constructor
  · intro k
    rw [h2, Units.conj_pow', Matrix.trace_units_conj', Matrix.diagonal_pow, Matrix.trace_diagonal]
    rfl
  · rw [h1, Matrix.det_units_conj', Matrix.det_diagonal]
    exact prod_congr rfl fun i _ => by ring

/-- The log density of `N(0, S₁)` with respect to `N(0, S₀)`: a measurable function whose law under `N(0, S₀)` is that of a weighted sum of
squares. The weights `h i` are given by the traces of the powers of `1 - S₁⁻¹ S₀`. -/
lemma log_density_normal {S₀ S₁ : Matrix ι ι ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) {H : Matrix ι ι ℝ} (hH : H = 1 - S₁⁻¹ * S₀) :
    ∃ (h : ι → ℝ) (t : EuclideanSpace ℝ ι → ℝ), (∀ k, (H ^ k).trace = ∑ i, h i ^ k) ∧ (1 - H).det = ∏ i, (1 - h i) ∧ (∀ i, 0 < 1 - h i) ∧
      Measurable t ∧ multivariateGaussian 0 S₁ = (multivariateGaussian 0 S₀).withDensity (fun o => ENNReal.ofReal (Real.exp (t o))) ∧
      (multivariateGaussian 0 S₀).map t
        = (Measure.pi fun _ : ι => gaussianReal 0 1).map fun ξ => ∑ i, (h i * ξ i ^ 2 + Real.log (1 - h i)) / 2 := by
  obtain ⟨B, v, hB, hv, e₀, e₁⟩ := exists_common_factor h₀ h₁
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  rw [e₀, e₁] at hH
  obtain ⟨tr, dt⟩ := trace_pow_common_factor hB hv hH
  -- the coordinates
  have hf : Measurable fun x : ι → ℝ => WithLp.toLp 2 (B *ᵥ x) := by fun_prop
  have hf' : Measurable fun o : EuclideanSpace ℝ ι => B⁻¹ *ᵥ o.ofLp := by fun_prop
  have hl : ∀ x : ι → ℝ, B⁻¹ *ᵥ (WithLp.toLp 2 (B *ᵥ x)).ofLp = x := fun x => by
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hq : Measurable fun ξ : ι → ℝ => ∑ i, ((1 - (v i : ℝ)⁻¹) * ξ i ^ 2 + Real.log (1 - (1 - (v i : ℝ)⁻¹))) / 2 := by fun_prop
  have g₀ : multivariateGaussian 0 S₀ = (Measure.pi fun _ : ι => gaussianReal 0 1).map fun x => WithLp.toLp 2 (B *ᵥ x) := by
    have h := map_pi_gauss B fun _ => 1
    simp only [NNReal.coe_one, Matrix.diagonal_one, Matrix.mul_one] at h
    rw [e₀, h]
  have g₁ : Measure.pi (fun i => gaussianReal 0 (v i)) = (Measure.pi fun _ : ι => gaussianReal 0 1).withDensity fun ξ =>
      ENNReal.ofReal (Real.exp (∑ i, ((1 - (v i : ℝ)⁻¹) * ξ i ^ 2 + Real.log (1 - (1 - (v i : ℝ)⁻¹))) / 2)) := by
    have : ∀ i, SigmaFinite ((gaussianReal 0 1).withDensity fun x =>
        ENNReal.ofReal (Real.exp (((1 - (v i : ℝ)⁻¹) * x ^ 2 + Real.log (1 - (1 - (v i : ℝ)⁻¹))) / 2))) := fun i => by
      rw [← gauss_density (hv i)]; infer_instance
    rw [show (fun i => gaussianReal 0 (v i)) = _ from funext fun i => gauss_density (hv i),
      pi_withDensity (m := fun _ : ι => gaussianReal 0 1) fun i => by fun_prop]
    congr 1; funext ξ
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine ⟨fun i => 1 - (v i : ℝ)⁻¹, fun o => ∑ i, ((1 - (v i : ℝ)⁻¹) * (B⁻¹ *ᵥ o.ofLp) i ^ 2 + Real.log (1 - (1 - (v i : ℝ)⁻¹))) / 2, tr, dt,
    fun i => ?_, hq.comp hf', ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact inv_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv i)))
  · rw [e₁, ← map_pi_gauss B v, g₁, g₀]
    exact map_withDensity_of_leftInverse (Real.measurable_exp.comp hq).ennreal_ofReal hf hf' hl
  · rw [g₀]
    refine (Measure.map_map (hq.comp hf') hf).trans (congrArg (Measure.map · _) (funext fun x => ?_))
    simp only [Function.comp_apply, hl]

/-- A version of the log density that is jointly measurable in the parameter and the observation. -/
lemma exists_measurable_log_density {𝒜 E : Type*} [MeasurableSpace 𝒜] [MeasurableSpace E] [MeasurableSpace.CountableOrCountablyGenerated 𝒜 E]
    (P₀ P₁ : Kernel 𝒜 E) [IsFiniteKernel P₀] [IsFiniteKernel P₁] {t : 𝒜 → E → ℝ} (ht : ∀ a, Measurable (t a))
    (h : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (t a o))) :
    ∃ T : 𝒜 × E → ℝ, Measurable T ∧ ∀ a, (fun o => T (a, o)) =ᵐ[P₀ a] t a := by
  refine ⟨fun p => Real.log (Kernel.rnDeriv P₁ P₀ p.1 p.2).toReal, (Kernel.measurable_rnDeriv P₁ P₀).ennreal_toReal.log, fun a => ?_⟩
  have h1 := Measure.rnDeriv_withDensity (P₀ a) (f := fun o => ENNReal.ofReal (Real.exp (t a o))) (Real.measurable_exp.comp (ht a)).ennreal_ofReal
  rw [← h a] at h1
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P₁) (η := P₀) (a := a), h1] with o e1 e2
  rw [e1, e2, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end LengthBound
