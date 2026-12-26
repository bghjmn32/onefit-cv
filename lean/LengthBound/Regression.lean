import LengthBound.Covariance
/-! # The law of the error given the observation

If the observation `o` and the error `e` are jointly normal and centred, with covariance matrix `[[S, c], [cᵀ, f]]`, then `o` has the law
`N(0, S)`, and given `o` the error is normal with mean `(S⁻¹ c) · o` and variance `f - c · S⁻¹ c` (`joint_normal`). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace LengthBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma joint_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosDef) (c : ι → ℝ) {f : ℝ} (hf : 0 ≤ f - c ⬝ᵥ S⁻¹ *ᵥ c) :
    (Matrix.fromBlocks S (Matrix.of fun i (_ : Unit) => c i) (Matrix.of fun (_ : Unit) i => c i) (Matrix.of fun (_ _ : Unit) => f)).PosSemidef := by
  have : Invertible S := hS.isUnit.invertible
  refine (Matrix.PosDef.fromBlocks₁₁ (Matrix.of fun i (_ : Unit) => c i) (Matrix.of fun (_ _ : Unit) => f) hS).2 ?_
  convert Matrix.PosSemidef.diagonal (d := fun _ : Unit => f - c ⬝ᵥ S⁻¹ *ᵥ c) (fun _ => hf) using 1
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.diagonal_apply_eq]
  rfl

omit [DecidableEq ι] in
lemma measurable_join (b : ι → ℝ) : Measurable fun p : EuclideanSpace ℝ ι × ℝ =>
    (WithLp.toLp 2 (Sum.elim p.1.ofLp fun _ => b ⬝ᵥ p.1.ofLp + p.2) : EuclideanSpace ℝ (ι ⊕ Unit)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 ?_)
  rintro (i | i)
  · exact (by fun_prop : Measurable fun p : EuclideanSpace ℝ ι × ℝ => p.1 i)
  · simp only [Sum.elim_inr, dotProduct]; fun_prop

/-- The pair `(o, e)` has the law of `(o, b · o + ε)`, where `b = S⁻¹ c` and `ε` is independent of `o`. -/
lemma joint_eq_map {S : Matrix ι ι ℝ} (hS : S.PosDef) (c : ι → ℝ) {f : ℝ} {v : ℝ≥0} (hv : (v : ℝ) = f - c ⬝ᵥ S⁻¹ *ᵥ c) :
    multivariateGaussian 0
        (Matrix.fromBlocks S (Matrix.of fun i (_ : Unit) => c i) (Matrix.of fun (_ : Unit) i => c i) (Matrix.of fun (_ _ : Unit) => f))
      = ((multivariateGaussian 0 S).prod (gaussianReal 0 v)).map
        fun p => WithLp.toLp 2 (Sum.elim p.1.ofLp fun _ => (S⁻¹ *ᵥ c) ⬝ᵥ p.1.ofLp + p.2) := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit
  have hSt : Sᵀ = S := by
    have h := hS.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨b, hb⟩ : ∃ b, b = S⁻¹ *ᵥ c := ⟨_, rfl⟩
  have hSb : S *ᵥ b = c := by rw [hb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hbS : ∀ s : ι → ℝ, b ⬝ᵥ S *ᵥ s = c ⬝ᵥ s := fun s => by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, hSb]
  rw [← hb] at hv ⊢
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian (joint_posSemidef hS c (by rw [← hb, ← hv]; exact v.2)), charFun_apply,
    integral_map (measurable_join b).aemeasurable (by fun_prop)]
  obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, s = fun i => t (Sum.inl i) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = t (Sum.inr ()) := ⟨_, rfl⟩
  have e1 : ∀ p : EuclideanSpace ℝ ι × ℝ, Complex.exp (inner ℝ (WithLp.toLp 2 (Sum.elim p.1.ofLp fun _ => b ⬝ᵥ p.1.ofLp + p.2)) t * Complex.I)
      = Complex.exp (inner ℝ p.1 (WithLp.toLp 2 (s + r • b)) * Complex.I) * Complex.exp (r * p.2 * Complex.I) := fun p => by
    have h : inner ℝ (WithLp.toLp 2 (Sum.elim p.1.ofLp fun _ => b ⬝ᵥ p.1.ofLp + p.2)) t
        = inner ℝ p.1 (WithLp.toLp 2 (s + r • b)) + r * p.2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [show t.ofLp = Sum.elim s fun _ => r by rw [hs, hr]; ext (i | i) <;> rfl, sumElim_dotProduct_sumElim, add_dotProduct,
        smul_dotProduct]
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
      ring
    rw [h, ← Complex.exp_add]
    push_cast; ring_nf
  simp only [e1]
  rw [integral_prod_mul (f := fun o => Complex.exp (inner ℝ o (WithLp.toLp 2 (s + r • b)) * Complex.I))
    (g := fun x : ℝ => Complex.exp (r * x * Complex.I)), ← charFun_apply, ← charFun_apply_real,
    charFun_multivariateGaussian hS.posSemidef, charFun_gaussianReal, ← Complex.exp_add]
  have e2 : t.ofLp ⬝ᵥ (Matrix.fromBlocks S (Matrix.of fun i (_ : Unit) => c i) (Matrix.of fun (_ : Unit) i => c i)
      (Matrix.of fun (_ _ : Unit) => f)) *ᵥ t.ofLp = (s + r • b) ⬝ᵥ S *ᵥ (s + r • b) + v * r ^ 2 := by
    have a1 : (Matrix.of fun i (_ : Unit) => c i) *ᵥ (fun _ => r) = r • c := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    have a2 : (Matrix.of fun (_ : Unit) i => c i) *ᵥ s = fun _ => c ⬝ᵥ s := rfl
    have a3 : (Matrix.of fun (_ _ : Unit) => f) *ᵥ (fun _ => r) = fun _ => f * r := by ext; simp [Matrix.mulVec, dotProduct]
    rw [show t.ofLp = Sum.elim s fun _ => r by rw [hs, hr]; ext (i | i) <;> rfl, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr, a1, a2, a3, Matrix.mulVec_add, Matrix.mulVec_smul, hSb, hv]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hbS, smul_eq_mul, dotProduct_comm s c, dotProduct_comm b c]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
    ring
  rw [e2]
  congr 1
  push_cast
  simp
  ring

/-- **Regression.** Given `o`, the error is normal with mean `(S⁻¹ c) · o` and variance `f - c · S⁻¹ c`. -/
lemma joint_normal {S : Matrix ι ι ℝ} (hS : S.PosDef) (c : ι → ℝ) {f : ℝ} {v : ℝ≥0} (hv : (v : ℝ) = f - c ⬝ᵥ S⁻¹ *ᵥ c)
    (κ : Kernel (EuclideanSpace ℝ ι) ℝ) [IsSFiniteKernel κ] (hκ : ∀ o, κ o = gaussianReal ((S⁻¹ *ᵥ c) ⬝ᵥ o.ofLp) v) :
    (multivariateGaussian 0
        (Matrix.fromBlocks S (Matrix.of fun i (_ : Unit) => c i) (Matrix.of fun (_ : Unit) i => c i) (Matrix.of fun (_ _ : Unit) => f))).map
        (fun q => ((WithLp.toLp 2 fun i => q (Sum.inl i) : EuclideanSpace ℝ ι), q (Sum.inr ())))
      = multivariateGaussian 0 S ⊗ₘ κ := by
  have hd : Measurable fun o : EuclideanSpace ℝ ι => (S⁻¹ *ᵥ c) ⬝ᵥ o.ofLp := by simp only [dotProduct]; fun_prop
  have hg : Measurable fun p : EuclideanSpace ℝ ι × ℝ => (p.1, (S⁻¹ *ᵥ c) ⬝ᵥ p.1.ofLp + p.2) :=
    measurable_fst.prodMk ((hd.comp measurable_fst).add measurable_snd)
  rw [joint_eq_map hS c hv, Measure.map_map (by fun_prop) (measurable_join _)]
  show Measure.map (fun p : EuclideanSpace ℝ ι × ℝ => (p.1, (S⁻¹ *ᵥ c) ⬝ᵥ p.1.ofLp + p.2)) _ = _
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs]
  refine lintegral_congr fun o => ?_
  have h : gaussianReal ((S⁻¹ *ᵥ c) ⬝ᵥ o.ofLp) v = (gaussianReal 0 v).map ((S⁻¹ *ᵥ c) ⬝ᵥ o.ofLp + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [hκ o, h, Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
  rfl

end LengthBound
