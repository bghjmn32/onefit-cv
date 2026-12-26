import LengthBound.HeadlineCovariance
/-! # The reduction at any conditional standard deviation

`HeadlineCovariance` fixes the conditional standard deviation of the error at `1.5991`. Here it is any `s > 0`. The multiplier becomes
`7.26 s / 1.5991`, and the quartic of `quartic_le_least` is used again, times `s / 1.5991` (`quartic_le_least_scaled`). The four quantities of
the log density enter through any upper bounds. The first of them is controlled by the other three (`entropy_le_of_traces`), so no determinant
has to be computed. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace LengthBound

/-- The quartic, rescaled: `s / 1.5991` times the quartic of `quartic_le_least` is below the envelope for the standard deviation `s` and the
multiplier `7.26 s / 1.5991`. -/
lemma quartic_le_least_scaled {s : ℝ} (hs : 0 < s) (t : ℝ) :
    s / 1.5991 * 1.9606 + s / 1.5991 * 0.3449 * t - s / 1.5991 * 0.0286 * t ^ 2 + s / 1.5991 * 0.0099 * t ^ 3 - s / 1.5991 * 0.0118 * t ^ 4
      ≤ ⨅ x : ℝ≥0, ((x : ℝ) + 7.26 * (s / 1.5991) * Real.exp t * (2 * (1 - cdf (gaussianReal 0 1) (1.96 * (x / s))))) := by
  refine le_ciInf fun x => ?_
  have h1 := quartic_le_envelope t (x := 1.5991 * (x / s)) (by positivity)
  rw [show 1.96 * (1.5991 * ((x : ℝ) / s) / 1.5991) = 1.96 * (x / s) by ring] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ s / 1.5991 by positivity)
  unfold tail at h2; rw [PriceOfTable.Phi_eq_cdf] at h2
  refine (le_of_eq (by ring)).trans (h2.trans (le_of_eq ?_))
  field_simp

/-- The bound at every miss level `α` and every standard deviation `s`, from four bounds on the cumulants of the log density. The setting is
that of `half_width_ge_any_placement`. -/
lemma half_width_ge_level_scaled {𝒜 𝒪 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (P₀ P₁ : Kernel 𝒜 𝒪) [IsMarkovKernel P₀] [IsMarkovKernel P₁]
    (T : 𝒜 × 𝒪 → ℝ) (hT : Measurable T)
    (hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))))
    (s : ℝ) (hs : 0 < s) (κ : Kernel (𝒜 × 𝒪) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), s ^ 2 ≤ v ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × 𝒪) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | 1.96 * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (h4i : ∀ a, Integrable (fun o => T (a, o) ^ 4) (P₀ a))
    (m V W Q : 𝒜 → ℝ) (hm : ∀ a, m a = ∫ o, T (a, o) ∂P₀ a) (hV : ∀ a, V a = ∫ o, (T (a, o) - m a) ^ 2 ∂P₀ a)
    (hW : ∀ a, W a = ∫ o, (T (a, o) - m a) ^ 3 ∂P₀ a)
    (hQ : ∀ a, Q a = ∫ o, (T (a, o) - m a) ^ 4 ∂P₀ a - 3 * V a ^ 2) (k v c₃ c₄ : ℝ)
    (h : ∀ a, -k ≤ m a ∧ V a ≤ v ∧ |W a| ≤ c₃ ∧ Q a ≤ c₄) :
    ENNReal.ofReal (s / 1.5991 * (1.9606 - 0.3449 * k - 0.0286 * (k ^ 2 + v) - 0.0099 * (k ^ 3 + 3 * k * v + c₃)
      - 0.0118 * (k ^ 4 + 6 * k ^ 2 * v + 3 * v ^ 2 + 4 * k * c₃ + c₄) - 7.26 * α)) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) := by
  have hTa : ∀ a, Measurable fun o => T (a, o) := fun a => hT.comp measurable_prodMk_left
  have hm0 : ∀ a, m a ≤ 0 := fun a => by
    rw [hm]
    refine mean_log_density_nonpos (hTa a) ?_ (by simpa using integrable_pow_of_four (hTa a) (h4i a) (n := 1) (by norm_num))
    have h := measure_univ (μ := P₁ a)
    rwa [hP a, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have cum : ∀ a, -k ≤ ∫ o, T (a, o) ∂P₀ a ∧ ∫ o, T (a, o) ^ 2 ∂P₀ a ≤ k ^ 2 + v ∧
      -(k ^ 3 + 3 * k * v + c₃) ≤ ∫ o, T (a, o) ^ 3 ∂P₀ a ∧
      ∫ o, T (a, o) ^ 4 ∂P₀ a ≤ k ^ 4 + 6 * k ^ 2 * v + 3 * v ^ 2 + 4 * k * c₃ + c₄ := fun a => by
    obtain ⟨h1, h2, h3, h4⟩ := h a
    rw [hV] at h2; rw [hW] at h3; rw [hQ, hV] at h4
    exact ⟨h1.trans (hm a).le, moments_of_cumulants (hTa a) (h4i a) (hm a) (hm0 a) h1 h2 h3 h4⟩
  have hp : (0 : ℝ) < s / 1.5991 := by positivity
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (half_width_ge_any_placement π P₀ P₁ T hT hP s 1.96 (7.26 * (s / 1.5991)) α hs
    (by norm_num) (by positivity) (fun _ => s) (fun _ => le_rfl) κ hκ ν X hX hX0 hmiss _ (fun _ => rfl) _ (fun _ => rfl)
    (s / 1.5991 * 1.9606) (s / 1.5991 * 0.3449) (s / 1.5991 * 0.0286) (s / 1.5991 * 0.0099) (s / 1.5991 * 0.0118) k _ _ _
    (by positivity) (by positivity) (by positivity) (by positivity) (quartic_le_least_scaled hs) h4i (fun a => (cum a).1)
    (fun a => (cum a).2.1) (fun a => (cum a).2.2.1) fun a => (cum a).2.2.2)
  ring

/-- The theorem below, with the law of the error given the observation as a hypothesis. -/
lemma half_width_ge_of_observation_covariances_scaled {𝒜 𝒰 ι : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰] [Fintype ι]
    [DecidableEq ι] (π : Measure 𝒜) [IsProbabilityMeasure π] (S₀ S₁ : 𝒜 → Matrix ι ι ℝ) (hS₀ : ∀ a, (S₀ a).PosDef)
    (hS₁ : ∀ a, (S₁ a).PosDef) (s : ℝ) (hs : 0 < s)
    (P₀ P₁ : Kernel 𝒜 (EuclideanSpace ℝ ι)) (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S₀ a))
    (hP₁ : ∀ a, P₁ a = multivariateGaussian 0 (S₁ a))
    (κ : Kernel (𝒜 × EuclideanSpace ℝ ι) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), s ^ 2 ≤ (v : ℝ) ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × EuclideanSpace ℝ ι) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | 1.96 * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (H : 𝒜 → Matrix ι ι ℝ) (hH : ∀ a, H a = 1 - (S₁ a)⁻¹ * S₀ a) (k v c₃ c₄ : ℝ)
    (hrow : ∀ a, (-(H a).trace - Real.log (1 - H a).det) / 2 ≤ k ∧ (H a ^ 2).trace / 2 ≤ v ∧
      |(H a ^ 3).trace| ≤ c₃ ∧ 3 * (H a ^ 4).trace ≤ c₄) :
    ENNReal.ofReal (s / 1.5991 * (1.9606 - 0.3449 * k - 0.0286 * (k ^ 2 + v) - 0.0099 * (k ^ 3 + 3 * k * v + c₃)
      - 0.0118 * (k ^ 4 + 6 * k ^ 2 * v + 3 * v ^ 2 + 4 * k * c₃ + c₄) - 7.26 * α)) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) := by
  have : IsMarkovKernel P₀ := ⟨fun a => by rw [hP₀ a]; infer_instance⟩
  have : IsMarkovKernel P₁ := ⟨fun a => by rw [hP₁ a]; infer_instance⟩
  choose h t tr dt hpos ht hdens hlaw using fun a => log_density_normal (hS₀ a) (hS₁ a) (hH a)
  obtain ⟨T, hT, hTt⟩ := exists_measurable_log_density P₀ P₁ ht fun a => by rw [hP₁ a, hP₀ a]; exact hdens a
  have hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))) := fun a => by
    rw [hP₁ a, hdens a, ← hP₀ a]
    exact withDensity_congr_ae ((hTt a).mono fun o ho => by simp only [ho])
  have hTa : ∀ a, Measurable fun o => T (a, o) := fun a => hT.comp measurable_prodMk_left
  have cu := fun a => (cumulants_of_spectrum (hTa a) (h a) (by rw [Measure.map_congr (hTt a), hP₀ a]; exact hlaw a)).of_add_const (hTa a)
  have r1 : ∀ a, (-(H a).trace - Real.log (1 - H a).det) / 2 = ∑ i, (-h a i - Real.log (1 - h a i)) / 2 := fun a => by
    have h1 := tr a 1
    simp only [pow_one] at h1
    rw [dt a, Real.log_prod fun i _ => (hpos a i).ne', h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  refine half_width_ge_level_scaled π P₀ P₁ T hT hP s hs κ hκ ν α X hX hX0 hmiss (fun a => (cu a).1)
    _ _ _ _ (fun a => (cu a).2.1) (fun a => (cu a).2.2.1) (fun a => (cu a).2.2.2.1) (fun a => (cu a).2.2.2.2) k v c₃ c₄ fun a => ?_
  have h2 := hrow a
  rw [r1 a, tr a 2, tr a 3, tr a 4, Finset.sum_div, Finset.mul_sum] at h2
  exact ⟨neg_le_neg h2.1, h2.2⟩

/-- **The reduction at any conditional standard deviation.** The setting is that of `half_width_ge_of_covariances`. The rows of the extra fit
are placed at random, with a law `π` fixed before the data are seen. Given the placement `a`, the observation is a centred normal vector with
covariance matrix `S₀ a` under a first learner and `S₁ a` under a second one. Under the second learner the observation and the error are jointly
normal and centred; `c a` holds the covariances of the error with the observation and `f a` is the variance of the error. The variance of the
error given the observation is `f a - c a · (S₁ a)⁻¹ c a`, assumed to be at least `s ^ 2`. The error bar has half width `1.96 X`.

Suppose that for every placement the four quantities of `H a = 1 - (S₁ a)⁻¹ S₀ a` are bounded by `k`, `v`, `c₃` and `c₄`: minus the mean, the
variance, the third cumulant in absolute value and the fourth cumulant of the log density of the second law of the observation with respect to
the first. If under the second learner the bar misses with probability at most `α`, on average over the placements, then under the first
learner the mean of `X` is at least the displayed number. It is proportional to `s`. -/
theorem half_width_ge_of_covariances_scaled {𝒜 𝒰 ι : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (S₀ S₁ : 𝒜 → Matrix ι ι ℝ) (hS₀ : ∀ a, (S₀ a).PosDef) (hS₁ : ∀ a, (S₁ a).PosDef)
    (s : ℝ) (hs : 0 < s) (c : 𝒜 → ι → ℝ) (f : 𝒜 → ℝ) (hf : ∀ a, s ^ 2 ≤ f a - c a ⬝ᵥ (S₁ a)⁻¹ *ᵥ c a)
    (P₀ : Kernel 𝒜 (EuclideanSpace ℝ ι)) (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S₀ a))
    (P₁ : Kernel 𝒜 (EuclideanSpace ℝ (ι ⊕ Unit))) (hP₁ : ∀ a, P₁ a = multivariateGaussian 0
      (Matrix.fromBlocks (S₁ a) (Matrix.of fun i _ => c a i) (Matrix.of fun _ i => c a i) (Matrix.of fun _ _ => f a)))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × EuclideanSpace ℝ ι) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : ((π ⊗ₘ P₁).prod ν).real
      {q | 1.96 * X ((q.1.1, WithLp.toLp 2 fun i => q.1.2 (Sum.inl i)), q.2) < |q.1.2 (Sum.inr ())|} ≤ α)
    (H : 𝒜 → Matrix ι ι ℝ) (hH : ∀ a, H a = 1 - (S₁ a)⁻¹ * S₀ a) (k v c₃ c₄ : ℝ)
    (hrow : ∀ a, (-(H a).trace - Real.log (1 - H a).det) / 2 ≤ k ∧ (H a ^ 2).trace / 2 ≤ v ∧
      |(H a ^ 3).trace| ≤ c₃ ∧ 3 * (H a ^ 4).trace ≤ c₄) :
    ENNReal.ofReal (s / 1.5991 * (1.9606 - 0.3449 * k - 0.0286 * (k ^ 2 + v) - 0.0099 * (k ^ 3 + 3 * k * v + c₃)
      - 0.0118 * (k ^ 4 + 6 * k ^ 2 * v + 3 * v ^ 2 + 4 * k * c₃ + c₄) - 7.26 * α)) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) := by
  -- the pair (observation, error) under the second learner, as a kernel into a product
  have hsp : Measurable fun q : EuclideanSpace ℝ (ι ⊕ Unit) =>
      ((WithLp.toLp 2 fun i => q (Sum.inl i) : EuclideanSpace ℝ ι), q (Sum.inr ())) := by fun_prop
  have : IsMarkovKernel P₁ := ⟨fun a => by rw [hP₁ a]; infer_instance⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Kernel 𝒜 (EuclideanSpace ℝ ι × ℝ), Q = P₁.map fun q =>
      ((WithLp.toLp 2 fun i => q (Sum.inl i) : EuclideanSpace ℝ ι), q (Sum.inr ())) := ⟨_, rfl⟩
  have : IsMarkovKernel Q := hQ ▸ Kernel.IsMarkovKernel.map _ hsp
  -- regression, placement by placement
  have hr : ∀ a, ∃ (v : ℝ≥0) (η : Kernel (EuclideanSpace ℝ ι) ℝ), s ^ 2 ≤ (v : ℝ) ∧ IsMarkovKernel η ∧
      (∀ o, η o = gaussianReal (((S₁ a)⁻¹ *ᵥ c a) ⬝ᵥ o.ofLp) v) ∧ Q a = multivariateGaussian 0 (S₁ a) ⊗ₘ η := fun a => by
    obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = f a - c a ⬝ᵥ (S₁ a)⁻¹ *ᵥ c a := ⟨⟨_, le_trans (by positivity) (hf a)⟩, rfl⟩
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
  refine half_width_ge_of_observation_covariances_scaled π S₀ S₁ hS₀ hS₁ s hs P₀ Q.fst hP₀ (fun a => (hfst' a).trans (hfst a))
    Q.condKernel (fun a => ?_) ν α X hX hX0 ?_ H hH k v c₃ c₄ hrow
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

/-- **Mean length at least 2.06 at miss probability 5%, from covariance matrices.** The setting is that of
`half_width_ge_of_covariances_scaled`. If the variance of the error given the observation is at least `4.29`, and the four quantities of `H a`
are at most `0.016`, `0.032`, `0.003` and `0.001` for every placement, then a bar that misses with probability at most `α` under the second
learner has mean at least `√4.29 / 1.5991 (1.954 - 7.26 α)` under the first. At `α = 0.05` this is above `2.06`. -/
theorem half_width_ge_of_close_covariances {𝒜 𝒰 ι : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (S₀ S₁ : 𝒜 → Matrix ι ι ℝ) (hS₀ : ∀ a, (S₀ a).PosDef) (hS₁ : ∀ a, (S₁ a).PosDef)
    (c : 𝒜 → ι → ℝ) (f : 𝒜 → ℝ) (hf : ∀ a, 4.29 ≤ f a - c a ⬝ᵥ (S₁ a)⁻¹ *ᵥ c a)
    (P₀ : Kernel 𝒜 (EuclideanSpace ℝ ι)) (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S₀ a))
    (P₁ : Kernel 𝒜 (EuclideanSpace ℝ (ι ⊕ Unit))) (hP₁ : ∀ a, P₁ a = multivariateGaussian 0
      (Matrix.fromBlocks (S₁ a) (Matrix.of fun i _ => c a i) (Matrix.of fun _ i => c a i) (Matrix.of fun _ _ => f a)))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × EuclideanSpace ℝ ι) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : ((π ⊗ₘ P₁).prod ν).real
      {q | 1.96 * X ((q.1.1, WithLp.toLp 2 fun i => q.1.2 (Sum.inl i)), q.2) < |q.1.2 (Sum.inr ())|} ≤ α)
    (H : 𝒜 → Matrix ι ι ℝ) (hH : ∀ a, H a = 1 - (S₁ a)⁻¹ * S₀ a)
    (hrow : ∀ a, (-(H a).trace - Real.log (1 - H a).det) / 2 ≤ 0.016 ∧ (H a ^ 2).trace / 2 ≤ 0.032 ∧
      |(H a ^ 3).trace| ≤ 0.003 ∧ 3 * (H a ^ 4).trace ≤ 0.001) :
    ENNReal.ofReal (√4.29 / 1.5991 * (1.954 - 7.26 * α)) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) ∧
    (α = 0.05 → ENNReal.ofReal 2.06 ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) := by
  have hs : (2.0711 : ℝ) < √4.29 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h := half_width_ge_of_covariances_scaled π S₀ S₁ hS₀ hS₁ (√4.29) (by linarith) c f
    (fun a => by rw [Real.sq_sqrt (by norm_num)]; exact hf a) P₀ hP₀ P₁ hP₁ ν α X hX hX0 hmiss H hH _ _ _ _ hrow
  have h1 : ENNReal.ofReal (√4.29 / 1.5991 * (1.954 - 7.26 * α)) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))).trans h
  refine ⟨h1, fun e => (ENNReal.ofReal_le_ofReal ?_).trans h1⟩
  rw [e, show √4.29 / 1.5991 * (1.954 - 7.26 * 0.05) = √4.29 * (1.591 / 1.5991) by ring]
  linarith [mul_le_mul_of_nonneg_right hs.le (show (0 : ℝ) ≤ 1.591 / 1.5991 by norm_num)]

/-- The first quantity from the other three. For covariance matrices `S₀`, `S₁` with `H = 1 - S₁⁻¹ S₀`, the relative entropy
`(-tr H - log det (1 - H)) / 2` is at most `tr H² / 4 + tr H³ / 6 + tr H⁴` as soon as `tr H⁴ ≤ 1 / 16`. -/
lemma entropy_le_of_traces {ι : Type*} [Fintype ι] [DecidableEq ι] {S₀ S₁ : Matrix ι ι ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    {H : Matrix ι ι ℝ} (hH : H = 1 - S₁⁻¹ * S₀) (h4 : (H ^ 4).trace ≤ 1 / 16) :
    (-H.trace - Real.log (1 - H).det) / 2 ≤ (H ^ 2).trace / 4 + (H ^ 3).trace / 6 + (H ^ 4).trace := by
  obtain ⟨h, -, tr, dt, hpos, -⟩ := log_density_normal h₀ h₁ hH
  have h1 := tr 1
  simp only [pow_one] at h1
  rw [tr 4] at h4
  rw [dt, Real.log_prod fun i _ => (hpos i).ne', h1, tr 2, tr 3, tr 4, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : h i ^ 4 ≤ (1 / 2) ^ 4 := (Finset.single_le_sum (f := fun i => h i ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)).trans
    (h4.trans (by norm_num))
  have h3 : |h i| ≤ 1 / 2 := by
    rw [← (by decide : Even 4).pow_abs (h i)] at h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2
  have h5 := Real.abs_log_sub_add_sum_range_le (x := h i) (by linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h5
  have h6 : |h i| ^ 4 / (1 - |h i|) ≤ 2 * h i ^ 4 := by
    rw [(by decide : Even 4).pow_abs, div_le_iff₀ (by linarith)]
    nlinarith [show 0 ≤ h i ^ 4 by positivity]
  have h7 := (abs_le.1 (h5.trans h6)).1
  norm_num at h7
  linarith

end LengthBound
