import LengthBound.Envelope
import LengthBound.Placement
/-! # Headline: an error bar that seldom misses for one member of a class is long on average for another

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LengthBound

/-- **From a miss probability under one member to a mean length under another.** `P₀` and `P₁` are the laws of the observation under two
members of a class, and `exp T` is the density of `P₁` with respect to `P₀`. Under `P₁`, given the observation `o`, the error has the normal
law `κ o`, with any mean and with variance at least `s ^ 2`. The error bar has half width `z X`, where `X ≥ 0` may depend on the observation
and on a random number with law `ν` that is independent of the observation and of the error. If under `P₁` the bar misses with probability at
most `α`, then for every multiplier `lam ≥ 0` the mean of `X` under `P₀` is at least the mean of `M (T)` minus `lam * α`, where `M t` is the
least value over `x ≥ 0` of `x + lam e^t 2 (1 - Φ(z x / s))`. The mean of `M (T)` is finite; the mean of `X` may be infinite, so it is an
extended real number. In the library: `wide_gaussian`, `miss_ge`, `reduction`. -/
theorem half_width_ge {𝒪 𝒰 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (P₀ P₁ : Measure 𝒪) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (T : 𝒪 → ℝ) (hT : Measurable T) (hP : P₁ = P₀.withDensity fun o => ENNReal.ofReal (Real.exp (T o)))
    (s z lam α : ℝ) (hs : 0 < s) (hz : 0 < z) (hlam : 0 ≤ lam)
    (κ : Kernel 𝒪 ℝ) [IsMarkovKernel κ]
    (hκ : ∀ᵐ o ∂P₁, ∃ (m : ℝ) (v : ℝ≥0), s ^ 2 ≤ v ∧ κ o = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : 𝒪 × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : ((P₁ ⊗ₘ κ).prod ν).real {q | z * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (φ : ℝ → ℝ) (hφ : ∀ x, φ x = 2 * (1 - cdf (gaussianReal 0 1) (z * x)))
    (M : ℝ → ℝ) (hM : ∀ t, M t = ⨅ x : ℝ≥0, ((x : ℝ) + lam * Real.exp t * φ (x / s))) :
    Integrable (fun o => M (T o)) P₀ ∧
    ENNReal.ofReal (∫ o, M (T o) ∂P₀ - lam * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂(P₀.prod ν) := by
  have eM : M = low s z lam := funext fun t => by
    rw [hM]; unfold low tail; simp only [hφ, PriceOfTable.Phi_eq_cdf]
  have hone : ∫⁻ o, ENNReal.ofReal (Real.exp (T o)) ∂P₀ = 1 := by
    have h := measure_univ (μ := P₁)
    rwa [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hκ' : ∀ᵐ o ∂P₁, Wide s (κ o) := hκ.mono fun o => by
    rintro ⟨m, v, hv, e⟩; rw [e]; exact wide_gaussian hs hv
  subst eM
  refine reduction hT hone hlam hX hX0 (measureReal_nonneg.trans hmiss) ?_
  rw [← hP]
  refine (miss_ge hz hX hX0 hκ').trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hmiss

/-- **Random placements and four moments.** The rows of the extra fit are placed at random, with a law `π` that is fixed before the data are
seen; one fixed placement is a point mass. Under placement `a` the observation has the laws `P₀ a` and `P₁ a`, the density is
`exp (T (a, ·))`, and given the observation the error is normal with standard deviation at least `σ a ≥ s`. The half width `z X` may depend on
the placement. The miss probability is bounded once, for the one member `P₁` and averaged over the placements: no placement has to meet the
bound on its own. Suppose that the quartic `A + B t - C t² + D t³ - E t⁴`, with `B, C, D, E ≥ 0`, is below `M` everywhere, and that for
every placement the first four moments of `T (a, ·)` under `P₀ a` are bounded as stated. Then the mean of `X` under `P₀` is at least
`A - B k - C m₂ - D m₃ - E m₄ - lam α`. In the library: `withDensity_placement`, `wide_placement`, `quartic_mean_le`. -/
theorem half_width_ge_any_placement {𝒜 𝒪 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (P₀ P₁ : Kernel 𝒜 𝒪) [IsMarkovKernel P₀] [IsMarkovKernel P₁]
    (T : 𝒜 × 𝒪 → ℝ) (hT : Measurable T)
    (hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))))
    (s z lam α : ℝ) (hs : 0 < s) (hz : 0 < z) (hlam : 0 ≤ lam)
    (σ : 𝒜 → ℝ) (hσ : ∀ a, s ≤ σ a) (κ : Kernel (𝒜 × 𝒪) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), σ a ^ 2 ≤ v ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : (𝒜 × 𝒪) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | z * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (φ : ℝ → ℝ) (hφ : ∀ x, φ x = 2 * (1 - cdf (gaussianReal 0 1) (z * x)))
    (M : ℝ → ℝ) (hM : ∀ t, M t = ⨅ x : ℝ≥0, ((x : ℝ) + lam * Real.exp t * φ (x / s)))
    (A B C D E k m₂ m₃ m₄ : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hM4 : ∀ t, A + B * t - C * t ^ 2 + D * t ^ 3 - E * t ^ 4 ≤ M t)
    (h4i : ∀ a, Integrable (fun o => T (a, o) ^ 4) (P₀ a))
    (h1 : ∀ a, -k ≤ ∫ o, T (a, o) ∂P₀ a) (h2 : ∀ a, ∫ o, T (a, o) ^ 2 ∂P₀ a ≤ m₂)
    (h3 : ∀ a, -m₃ ≤ ∫ o, T (a, o) ^ 3 ∂P₀ a) (h4 : ∀ a, ∫ o, T (a, o) ^ 4 ∂P₀ a ≤ m₄) :
    ENNReal.ofReal (A - B * k - C * m₂ - D * m₃ - E * m₄ - lam * α)
      ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) := by
  have eM : M = low s z lam := funext fun t => by
    rw [hM]; unfold low tail; simp only [hφ, PriceOfTable.Phi_eq_cdf]
  subst eM
  have e1 : π ⊗ₘ P₁ = (π ⊗ₘ P₀).withDensity fun p => ENNReal.ofReal (Real.exp (T p)) :=
    withDensity_placement (Real.measurable_exp.comp hT).ennreal_ofReal hP
  have hone : ∫⁻ p, ENNReal.ofReal (Real.exp (T p)) ∂(π ⊗ₘ P₀) = 1 := by
    have h := measure_univ (μ := π ⊗ₘ P₁)
    rwa [e1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hκ' : ∀ᵐ p ∂(π ⊗ₘ P₁), Wide s (κ p) := wide_placement fun a => (hκ a).mono fun o => by
    rintro ⟨m, v, hv, e⟩; rw [e]; exact (wide_gaussian (hs.trans_le (hσ a)) hv).mono hs (hσ a)
  -- one use of the constraint, for the pair (placement, observation)
  obtain ⟨i1, i2⟩ := reduction (ν := ν) (α := α) (s := s) (z := z) hT hone hlam hX hX0 (measureReal_nonneg.trans hmiss) (by
    rw [← e1]
    refine (miss_ge hz hX hX0 hκ').trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hmiss)
  refine le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_right ?_ _)) i2
  -- the four moments, placement by placement
  rw [Measure.integral_compProd i1]
  have i3 := (Measure.integrable_compProd_iff i1.aestronglyMeasurable).1 i1
  have key : ∀ᵐ a ∂π, A - B * k - C * m₂ - D * m₃ - E * m₄ ≤ ∫ o, low s z lam (T (a, o)) ∂P₀ a := i3.1.mono fun a ha =>
    quartic_mean_le (hT.comp measurable_prodMk_left) ha hB hC hD hE hM4 (h4i a) (h1 a) (h2 a) (h3 a) (h4 a)
  have h5 := integral_mono_ae (integrable_const _) (MeasureTheory.Integrable.integral_compProd i1) key
  rwa [integral_const, probReal_univ, one_smul] at h5

/-- **A quartic below the least value**, for `z = 1.96`, `s = 1.5991` and the multiplier `7.26`. It holds for every real `t`. Only two values of
the normal distribution function are used, at `7/4` and `9/4`. In the library: `slack_nonneg`, `quart_le`, `quartic_le_envelope`. -/
theorem quartic_le_least (φ : ℝ → ℝ) (hφ : ∀ x, φ x = 2 * (1 - cdf (gaussianReal 0 1) (1.96 * x)))
    (M : ℝ → ℝ) (hM : ∀ t, M t = ⨅ x : ℝ≥0, ((x : ℝ) + 7.26 * Real.exp t * φ (x / 1.5991))) (t : ℝ) :
    1.9606 + 0.3449 * t - 0.0286 * t ^ 2 + 0.0099 * t ^ 3 - 0.0118 * t ^ 4 ≤ M t := by
  rw [hM]
  refine le_ciInf fun x => (quartic_le_envelope t x.2).trans (le_of_eq ?_)
  rw [hφ]; unfold tail; rw [PriceOfTable.Phi_eq_cdf]; rfl

/-- The bound at every miss level `α`: the mean of `X` is at least `1.9038 - 7.26 α` under the two rows of bounds on the cumulants of the log
density, and at least `1.899 - 7.26 α` with a wider first row. The setting is explained at `half_width_ge_number`. -/
lemma half_width_ge_level {𝒜 𝒪 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (P₀ P₁ : Kernel 𝒜 𝒪) [IsMarkovKernel P₀] [IsMarkovKernel P₁]
    (T : 𝒜 × 𝒪 → ℝ) (hT : Measurable T)
    (hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))))
    (σ : 𝒜 → ℝ) (hσ : ∀ a, 1.5991 ≤ σ a) (κ : Kernel (𝒜 × 𝒪) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), σ a ^ 2 ≤ v ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (α : ℝ)
    (X : (𝒜 × 𝒪) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | 1.96 * X (q.1.1, q.2) < |q.1.2|} ≤ α)
    (h4i : ∀ a, Integrable (fun o => T (a, o) ^ 4) (P₀ a))
    (m V W Q : 𝒜 → ℝ) (hm : ∀ a, m a = ∫ o, T (a, o) ∂P₀ a) (hV : ∀ a, V a = ∫ o, (T (a, o) - m a) ^ 2 ∂P₀ a)
    (hW : ∀ a, W a = ∫ o, (T (a, o) - m a) ^ 3 ∂P₀ a)
    (hQ : ∀ a, Q a = ∫ o, (T (a, o) - m a) ^ 4 ∂P₀ a - 3 * V a ^ 2) :
    ((∀ a, (-0.129 ≤ m a ∧ V a ≤ 0.2588 ∧ |W a| ≤ 0.0255 ∧ Q a ≤ 0.0045) ∨
        (-0.125 ≤ m a ∧ V a ≤ 0.2482 ∧ |W a| ≤ 0.0436 ∧ Q a ≤ 0.0235)) →
      ENNReal.ofReal (1.9038 - 7.26 * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) ∧
    ((∀ a, (-0.14 ≤ m a ∧ V a ≤ 0.277 ∧ |W a| ≤ 0.028 ∧ Q a ≤ 0.005) ∨
        (-0.125 ≤ m a ∧ V a ≤ 0.2482 ∧ |W a| ≤ 0.0436 ∧ Q a ≤ 0.0235)) →
      ENNReal.ofReal (1.899 - 7.26 * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) := by
  -- four uniform moment bounds give an affine lower bound
  have main : ∀ k m₂ m₃ m₄ : ℝ, (∀ a, -k ≤ ∫ o, T (a, o) ∂P₀ a) → (∀ a, ∫ o, T (a, o) ^ 2 ∂P₀ a ≤ m₂) →
      (∀ a, -m₃ ≤ ∫ o, T (a, o) ^ 3 ∂P₀ a) → (∀ a, ∫ o, T (a, o) ^ 4 ∂P₀ a ≤ m₄) →
      ENNReal.ofReal (1.9606 - 0.3449 * k - 0.0286 * m₂ - 0.0099 * m₃ - 0.0118 * m₄ - 7.26 * α)
        ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) := fun k m₂ m₃ m₄ h1 h2 h3 h4 =>
    half_width_ge_any_placement π P₀ P₁ T hT hP 1.5991 1.96 7.26 α (by norm_num) (by norm_num) (by norm_num) σ hσ κ hκ ν X hX hX0 hmiss
      _ (fun _ => rfl) _ (fun _ => rfl) 1.9606 0.3449 0.0286 0.0099 0.0118 k m₂ m₃ m₄ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (quartic_le_least _ (fun _ => rfl) _ fun _ => rfl) h4i h1 h2 h3 h4
  have hTa : ∀ a, Measurable fun o => T (a, o) := fun a => hT.comp measurable_prodMk_left
  have hm0 : ∀ a, m a ≤ 0 := fun a => by
    rw [hm]
    refine mean_log_density_nonpos (hTa a) ?_ (by simpa using integrable_pow_of_four (hTa a) (h4i a) (n := 1) (by norm_num))
    have h := measure_univ (μ := P₁ a)
    rwa [hP a, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have cum : ∀ a (k v c₃ c₄ : ℝ), -k ≤ m a → V a ≤ v → |W a| ≤ c₃ → Q a ≤ c₄ → -k ≤ ∫ o, T (a, o) ∂P₀ a ∧
      ∫ o, T (a, o) ^ 2 ∂P₀ a ≤ k ^ 2 + v ∧ -(k ^ 3 + 3 * k * v + c₃) ≤ ∫ o, T (a, o) ^ 3 ∂P₀ a ∧
      ∫ o, T (a, o) ^ 4 ∂P₀ a ≤ k ^ 4 + 6 * k ^ 2 * v + 3 * v ^ 2 + 4 * k * c₃ + c₄ := fun a k v c₃ c₄ h1 h2 h3 h4 => by
    rw [hV] at h2; rw [hW] at h3; rw [hQ, hV] at h4
    exact ⟨h1.trans (hm a).le, moments_of_cumulants (hTa a) (h4i a) (hm a) (hm0 a) h1 h2 h3 h4⟩
  constructor
  · intro h
    have key : ∀ a, -0.129 ≤ ∫ o, T (a, o) ∂P₀ a ∧ ∫ o, T (a, o) ^ 2 ∂P₀ a ≤ 0.2755 ∧ -0.1387 ≤ ∫ o, T (a, o) ^ 3 ∂P₀ a ∧
        ∫ o, T (a, o) ^ 4 ∂P₀ a ≤ 0.2537 := fun a => by
      rcases h a with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> obtain ⟨g1, g2, g3, g4⟩ := cum a _ _ _ _ h1 h2 h3 h4 <;>
        norm_num at g1 g2 g3 g4 ⊢ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (main _ _ _ _ (fun a => (key a).1) (fun a => (key a).2.1) (fun a => (key a).2.2.1)
      fun a => (key a).2.2.2)
    linarith
  · intro h
    have key : ∀ a, -0.14 ≤ ∫ o, T (a, o) ∂P₀ a ∧ ∫ o, T (a, o) ^ 2 ∂P₀ a ≤ 0.2967 ∧ -0.1471 ≤ ∫ o, T (a, o) ^ 3 ∂P₀ a ∧
        ∫ o, T (a, o) ^ 4 ∂P₀ a ≤ 0.2839 := fun a => by
      rcases h a with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> obtain ⟨g1, g2, g3, g4⟩ := cum a _ _ _ _ h1 h2 h3 h4 <;>
        norm_num at g1 g2 g3 g4 ⊢ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (main _ _ _ _ (fun a => (key a).1) (fun a => (key a).2.1) (fun a => (key a).2.2.1)
      fun a => (key a).2.2.2)
    linarith

/-- **Mean length at least 1.54 at miss probability 5%.** The setting is that of `half_width_ge_any_placement` with `z = 1.96`, `s = 1.5991`
and `α = 0.05`. `m a`, `V a`, `W a` and `Q a` are the mean, the variance, the third central moment and the fourth cumulant of the log density
`T (a, ·)` under `P₀ a`. If for every placement they satisfy one of the two rows of bounds, the mean of `X` under `P₀` is at least `1.54`; with
a wider first row it is at least `1.53`. The rows are hypotheses: nothing here derives them from a learner. In the library:
`mean_log_density_nonpos`, `moments_of_cumulants`, `quartic_le_least`, `half_width_ge_level`. -/
theorem half_width_ge_number {𝒜 𝒪 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒪] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (P₀ P₁ : Kernel 𝒜 𝒪) [IsMarkovKernel P₀] [IsMarkovKernel P₁]
    (T : 𝒜 × 𝒪 → ℝ) (hT : Measurable T)
    (hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => ENNReal.ofReal (Real.exp (T (a, o))))
    (σ : 𝒜 → ℝ) (hσ : ∀ a, 1.5991 ≤ σ a) (κ : Kernel (𝒜 × 𝒪) ℝ) [IsMarkovKernel κ]
    (hκ : ∀ a, ∀ᵐ o ∂P₁ a, ∃ (m : ℝ) (v : ℝ≥0), σ a ^ 2 ≤ v ∧ κ (a, o) = gaussianReal m v)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : (𝒜 × 𝒪) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (hmiss : (((π ⊗ₘ P₁) ⊗ₘ κ).prod ν).real {q | 1.96 * X (q.1.1, q.2) < |q.1.2|} ≤ 0.05)
    (h4i : ∀ a, Integrable (fun o => T (a, o) ^ 4) (P₀ a))
    (m V W Q : 𝒜 → ℝ) (hm : ∀ a, m a = ∫ o, T (a, o) ∂P₀ a) (hV : ∀ a, V a = ∫ o, (T (a, o) - m a) ^ 2 ∂P₀ a)
    (hW : ∀ a, W a = ∫ o, (T (a, o) - m a) ^ 3 ∂P₀ a)
    (hQ : ∀ a, Q a = ∫ o, (T (a, o) - m a) ^ 4 ∂P₀ a - 3 * V a ^ 2) :
    ((∀ a, (-0.129 ≤ m a ∧ V a ≤ 0.2588 ∧ |W a| ≤ 0.0255 ∧ Q a ≤ 0.0045) ∨
        (-0.125 ≤ m a ∧ V a ≤ 0.2482 ∧ |W a| ≤ 0.0436 ∧ Q a ≤ 0.0235)) →
      ENNReal.ofReal 1.54 ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) ∧
    ((∀ a, (-0.14 ≤ m a ∧ V a ≤ 0.277 ∧ |W a| ≤ 0.028 ∧ Q a ≤ 0.005) ∨
        (-0.125 ≤ m a ∧ V a ≤ 0.2482 ∧ |W a| ≤ 0.0436 ∧ Q a ≤ 0.0235)) →
      ENNReal.ofReal 1.53 ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) := by
  obtain ⟨h1, h2⟩ := half_width_ge_level π P₀ P₁ T hT hP σ hσ κ hκ ν 0.05 X hX hX0 hmiss h4i m V W Q hm hV hW hQ
  exact ⟨fun r => (ENNReal.ofReal_le_ofReal (by norm_num)).trans (h1 r), fun r => (ENNReal.ofReal_le_ofReal (by norm_num)).trans (h2 r)⟩

end LengthBound
