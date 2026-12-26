import LengthBound.HeadlineReduction
import LengthBound.Regression
/-! # Headline: the reduction for two jointly normal learners, stated for covariance matrices

The hypotheses are about finite matrices only; the statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace LengthBound

/-- The theorem below, with the law of the error given the observation as a hypothesis. The log density of the second learner with respect to
the first and its cumulants come from the two covariance matrices. In the library: `log_density_normal`, `cumulants_of_spectrum`,
`exists_measurable_log_density`. -/
lemma half_width_ge_of_observation_covariances {𝒜 𝒰 ι : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (S₀ S₁ : 𝒜 → Matrix ι ι ℝ) (hS₀ : ∀ a, (S₀ a).PosDef) (hS₁ : ∀ a, (S₁ a).PosDef)
    (P₀ P₁ : Kernel 𝒜 (EuclideanSpace ℝ ι)) (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S₀ a))
    (hP₁ : ∀ a, P₁ a = multivariateGaussian 0 (S₁ a))
    (κ : Kernel (𝒜 × EuclideanSpace ℝ ι) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), 1.5991 ^ 2 ≤ (v : ℝ) ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × EuclideanSpace ℝ ι) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | 1.96 * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (H : 𝒜 → Matrix ι ι ℝ) (hH : ∀ a, H a = 1 - (S₁ a)⁻¹ * S₀ a)
    (hrows : ∀ a, ((-(H a).trace - Real.log (1 - H a).det) / 2 ≤ 0.129 ∧ (H a ^ 2).trace / 2 ≤ 0.2588 ∧
        |(H a ^ 3).trace| ≤ 0.0255 ∧ 3 * (H a ^ 4).trace ≤ 0.0045) ∨
      ((-(H a).trace - Real.log (1 - H a).det) / 2 ≤ 0.125 ∧ (H a ^ 2).trace / 2 ≤ 0.2482 ∧
        |(H a ^ 3).trace| ≤ 0.0436 ∧ 3 * (H a ^ 4).trace ≤ 0.0235)) :
    ENNReal.ofReal (1.9038 - 7.26 * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) := by
  have : IsMarkovKernel P₀ := ⟨fun a => by rw [hP₀ a]; infer_instance⟩
  have : IsMarkovKernel P₁ := ⟨fun a => by rw [hP₁ a]; infer_instance⟩
  -- the log density for each placement, then a version that is jointly measurable
  choose h t tr dt hpos ht hdens hlaw using fun a => log_density_normal (hS₀ a) (hS₁ a) (hH a)
  obtain ⟨T, hT, hTt⟩ := exists_measurable_log_density P₀ P₁ ht fun a => by rw [hP₁ a, hP₀ a]; exact hdens a
  have hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))) := fun a => by
    rw [hP₁ a, hdens a, ← hP₀ a]
    exact withDensity_congr_ae ((hTt a).mono fun o ho => by simp only [ho])
  -- its cumulants
  have hTa : ∀ a, Measurable fun o => T (a, o) := fun a => hT.comp measurable_prodMk_left
  have cu := fun a => (cumulants_of_spectrum (hTa a) (h a) (by rw [Measure.map_congr (hTt a), hP₀ a]; exact hlaw a)).of_add_const (hTa a)
  have r1 : ∀ a, (-(H a).trace - Real.log (1 - H a).det) / 2 = ∑ i, (-h a i - Real.log (1 - h a i)) / 2 := fun a => by
    have h1 := tr a 1
    simp only [pow_one] at h1
    rw [dt a, Real.log_prod fun i _ => (hpos a i).ne', h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  refine (half_width_ge_level π P₀ P₁ T hT hP (fun _ => 1.5991) (fun _ => le_rfl) κ hκ ν α X hX hX0 hmiss (fun a => (cu a).1)
    _ _ _ _ (fun a => (cu a).2.1) (fun a => (cu a).2.2.1) (fun a => (cu a).2.2.2.1) (fun a => (cu a).2.2.2.2)).1 fun a => ?_
  have h2 := hrows a
  rw [r1 a, tr a 2, tr a 3, tr a 4, Finset.sum_div, Finset.mul_sum] at h2
  rcases h2 with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
  · exact Or.inl ⟨by linarith, g2, g3, g4⟩
  · exact Or.inr ⟨by linarith, g2, g3, g4⟩

/-- **Mean length at least 1.54 at miss probability 5%, from covariance matrices.** The rows of the extra fit are placed at random, with a law
`π` that is fixed before the data are seen. Given the placement `a`, the observation is a centred normal vector, with covariance matrix `S₀ a`
under a first learner and `S₁ a` under a second one. Under the second learner the observation and the error are jointly normal and centred;
`c a` holds the covariances of the error with the observation, and `f a` is the variance of the error. The variance of the error given the
observation is then `f a - c a · (S₁ a)⁻¹ c a`, and it is assumed to be at least `1.5991 ^ 2`. The error bar has half width `1.96 X`, where
`X ≥ 0` may depend on the placement, the observation and an independent random number with law `ν`.

If under the second learner the bar misses the error with probability at most `α`, on average over the placements, then under the first learner
the mean of `X` is at least `1.9038 - 7.26 α`. This is `1.5408` at `α = 0.05` and `1.4682` at `α = 0.06`. In units where the uncorrected bar has
`X = 1`, the correction of Nadeau and Bengio for ten folds has `X = √(1 + 10/9) ≈ 1.453`, which is smaller than both.

The condition is that for every placement the matrix `H a = 1 - (S₁ a)⁻¹ S₀ a` satisfies one of two rows of bounds. The four quantities in a
row belong to the log density of the second law of the observation with respect to the first: minus its mean, its variance, its third and its
fourth cumulant, all under the first law. The rows are hypotheses: nothing here derives them, or the two families of matrices, from a learner.
In the library: `joint_normal`, `half_width_ge_of_observation_covariances`. -/
theorem half_width_ge_of_covariances {𝒜 𝒰 ι : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (S₀ S₁ : 𝒜 → Matrix ι ι ℝ) (hS₀ : ∀ a, (S₀ a).PosDef) (hS₁ : ∀ a, (S₁ a).PosDef)
    (c : 𝒜 → ι → ℝ) (f : 𝒜 → ℝ) (hf : ∀ a, 1.5991 ^ 2 ≤ f a - c a ⬝ᵥ (S₁ a)⁻¹ *ᵥ c a)
    (P₀ : Kernel 𝒜 (EuclideanSpace ℝ ι)) (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S₀ a))
    (P₁ : Kernel 𝒜 (EuclideanSpace ℝ (ι ⊕ Unit))) (hP₁ : ∀ a, P₁ a = multivariateGaussian 0
      (Matrix.fromBlocks (S₁ a) (Matrix.of fun i _ => c a i) (Matrix.of fun _ i => c a i) (Matrix.of fun _ _ => f a)))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × EuclideanSpace ℝ ι) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : ((π ⊗ₘ P₁).prod ν).real
      {q | 1.96 * X ((q.1.1, WithLp.toLp 2 fun i => q.1.2 (Sum.inl i)), q.2) < |q.1.2 (Sum.inr ())|} ≤ α)
    (H : 𝒜 → Matrix ι ι ℝ) (hH : ∀ a, H a = 1 - (S₁ a)⁻¹ * S₀ a)
    (hrows : ∀ a, ((-(H a).trace - Real.log (1 - H a).det) / 2 ≤ 0.129 ∧ (H a ^ 2).trace / 2 ≤ 0.2588 ∧
        |(H a ^ 3).trace| ≤ 0.0255 ∧ 3 * (H a ^ 4).trace ≤ 0.0045) ∨
      ((-(H a).trace - Real.log (1 - H a).det) / 2 ≤ 0.125 ∧ (H a ^ 2).trace / 2 ≤ 0.2482 ∧
        |(H a ^ 3).trace| ≤ 0.0436 ∧ 3 * (H a ^ 4).trace ≤ 0.0235)) :
    ENNReal.ofReal (1.9038 - 7.26 * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) := by
  -- the pair (observation, error) under the second learner, as a kernel into a product
  have hsp : Measurable fun q : EuclideanSpace ℝ (ι ⊕ Unit) =>
      ((WithLp.toLp 2 fun i => q (Sum.inl i) : EuclideanSpace ℝ ι), q (Sum.inr ())) := by fun_prop
  have : IsMarkovKernel P₁ := ⟨fun a => by rw [hP₁ a]; infer_instance⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Kernel 𝒜 (EuclideanSpace ℝ ι × ℝ), Q = P₁.map fun q =>
      ((WithLp.toLp 2 fun i => q (Sum.inl i) : EuclideanSpace ℝ ι), q (Sum.inr ())) := ⟨_, rfl⟩
  have : IsMarkovKernel Q := hQ ▸ Kernel.IsMarkovKernel.map _ hsp
  -- regression, placement by placement
  have hr : ∀ a, ∃ (v : ℝ≥0) (η : Kernel (EuclideanSpace ℝ ι) ℝ), 1.5991 ^ 2 ≤ (v : ℝ) ∧ IsMarkovKernel η ∧
      (∀ o, η o = gaussianReal (((S₁ a)⁻¹ *ᵥ c a) ⬝ᵥ o.ofLp) v) ∧ Q a = multivariateGaussian 0 (S₁ a) ⊗ₘ η := fun a => by
    obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = f a - c a ⬝ᵥ (S₁ a)⁻¹ *ᵥ c a := ⟨⟨_, le_trans (by norm_num) (hf a)⟩, rfl⟩
    have hm : Measurable fun o : EuclideanSpace ℝ ι => gaussianReal (((S₁ a)⁻¹ *ᵥ c a) ⬝ᵥ o.ofLp) v :=
      measurable_gaussianReal.comp ((by simp only [dotProduct]; fun_prop :
        Measurable fun o : EuclideanSpace ℝ ι => ((S₁ a)⁻¹ *ᵥ c a) ⬝ᵥ o.ofLp).prodMk measurable_const)
    have hη : IsMarkovKernel (⟨_, hm⟩ : Kernel (EuclideanSpace ℝ ι) ℝ) := ⟨fun o => by
      show IsProbabilityMeasure (gaussianReal _ v); infer_instance⟩
    refine ⟨v, ⟨_, hm⟩, hv ▸ hf a, hη, fun o => rfl, ?_⟩
    rw [hQ, Kernel.map_apply _ hsp, hP₁ a]
    exact joint_normal (hS₁ a) (c a) hv _ fun o => rfl
  have hfst : ∀ a, (Q a).fst = multivariateGaussian 0 (S₁ a) := fun a => by
    obtain ⟨v, η, -, _, -, e⟩ := hr a
    rw [e]; exact Measure.fst_compProd _ _
  have hfst' : ∀ a, Q.fst a = (Q a).fst := fun a => Kernel.fst_apply Q a
  refine half_width_ge_of_observation_covariances π S₀ S₁ hS₀ hS₁ P₀ Q.fst hP₀ (fun a => (hfst' a).trans (hfst a))
    Q.condKernel (fun a => ?_) ν α X hX hX0 ?_ H hH hrows
  · obtain ⟨v, η, hv, _, hη, e⟩ := hr a
    have h1 := eq_condKernel_of_measure_eq_compProd η (by rw [hfst a]; exact e : Q a = (Q a).fst ⊗ₘ η)
    rw [← hfst' a] at h1
    filter_upwards [h1, Kernel.condKernel_apply_eq_condKernel Q a] with o e1 e2
    exact ⟨_, v, hv, by rw [e2, ← e1, hη]⟩
  · -- the two ways to write the law of (placement, observation, error, random number)
    have hg : Measurable fun p : 𝒜 × EuclideanSpace ℝ (ι ⊕ Unit) =>
        ((p.1, (WithLp.toLp 2 fun i => p.2 (Sum.inl i) : EuclideanSpace ℝ ι)), p.2 (Sum.inr ())) := by fun_prop
    have e1 : (π ⊗ₘ Q.fst) ⊗ₘ Q.condKernel = (π ⊗ₘ P₁).map fun p =>
        ((p.1, (WithLp.toLp 2 fun i => p.2 (Sum.inl i) : EuclideanSpace ℝ ι)), p.2 (Sum.inr ())) := by
      rw [← Measure.compProd_assoc, Kernel.disintegrate, hQ, Measure.compProd_map hsp, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have e2 := Measure.map_prod_map (π ⊗ₘ P₁) ν hg measurable_id
    rw [Measure.map_id] at e2
    rw [e1, e2, measureReal_def, Measure.map_apply (hg.prodMap measurable_id) (measurableSet_lt (by fun_prop) (by fun_prop))]
    exact hmiss

end LengthBound
