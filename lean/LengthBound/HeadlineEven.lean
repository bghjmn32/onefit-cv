import LengthBound.Scaled
import LengthBound.EvenCurve
import LengthBound.EvenNumbers
import LengthBound.EvenMatrix
/-! # Headline: an average half-width of 2.06 when the extra fold takes twenty rows from every fold

Ten folds of 200 rows and one extra fit whose test fold takes 20 rows from every old fold. The two covariance matrices of the 2,200
observations are written out entry by entry in the statement, which uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace LengthBound

/-- **Mean length at least 2.06 at miss probability 5%, twenty rows from every fold.** There are 2,000 rows in ten folds of 200. Ten old models
are each trained without one fold, and one new model is trained without a new fold of 200 rows, twenty from every old fold: the rows
`row a k j` of fold `k`. Which rows are taken may be random, with a law `π` that is fixed before the data are seen. The observation has 2,200
coordinates: `inl (k, i)` is the score of row `i` of fold `k` by the old model trained without fold `k`, and `inr (l, j)` is the score of row
`row a l j` of fold `l` by the new model.

For a curve `ϱ` and a number `ρ` the observation is a centred normal vector with covariance matrix `S ϱ ρ a`. Two scores by one model share an
offset of variance `1000`, and every score has variance `1` on top of it. The two scores of one row by two models have covariance `ϱ 1620`.
Old scores in two folds have covariance `ρ (ϱ 1601 - ϱ 1600)`. An old score and a new score in two folds have covariance
`ρ (ϱ 1621 - ϱ 1620)` if the old row is not in the new fold, and `0` if it is; in one fold and at two rows they have covariance `0`.
* The first learner has the arccosine curve `ϱ₀` and `ρ = 0.45`; its observation has the law `P₀ a`.
* The second learner is the opponent. Its curve `ϱ₁` is a mixture of `C(c, 5) / C(1800, 5)` and `C(c, 6) / C(1800, 6)`, and `ρ = 1`. The law
  `P₁ a` is the joint law of its observation and of its error; the error has variance `f` and covariances `c` with the observation.

The error bar has half width `1.96 X`, where `X ≥ 0` may depend on the placement, the observation and an independent random number with law `ν`;
the uncorrected bar has `X = 1`. If the bar misses the error of the second learner with probability `α`, on average over the placements, then
the mean of `X` under the first learner is at least `√4.29 / 1.5991 * (1.954 - 7.26 α)`. It is at least `2.06` if `α ≤ 0.05`. Conversely, if
the mean of `X` under the first learner is at most `1.75`, then the bar misses the error of the second learner with probability above `8.3%`.

The bound is on the mean under the first learner only, at the price of the miss probability under the second one; it is not a bound for every
learner. That the two normal laws arise from learners, and the passage from finitely many labels to normal scores, are not part of the
statement. In the library: `half_width_ge_of_close_covariances`, `even_curve`, `even_numbers`, `evenCov_posDef`, `evenCov_trace_pow`,
`evenCov_quadratic`. -/
theorem half_width_ge_even_folds {𝒜 𝒰 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒰]
    (π : Measure 𝒜) [IsProbabilityMeasure π] (row : 𝒜 → Fin 10 → Fin 20 → Fin 200) (hrow : ∀ a k, Function.Injective (row a k))
    (ϱ₀ ϱ₁ : ℕ → ℝ) (hϱ₀ : ∀ c : ℕ, ϱ₀ c = 0.724 - 1.24 * Real.arccos (c / 1800) / Real.pi)
    (hϱ₁ : ∀ c : ℕ, ϱ₁ c = 0.18 * ((c.choose 5 : ℝ) / (Nat.choose 1800 5 : ℝ)) + 0.82 * ((c.choose 6 : ℝ) / (Nat.choose 1800 6 : ℝ)))
    (S : (ℕ → ℝ) → ℝ → 𝒜 → Matrix ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20)) ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20)) ℝ)
    (hoo : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inl (k, i)) (.inl (l, j))
      = if k = l then 1000 + (if i = j then 1 else 0) else ρ * (ϱ 1601 - ϱ 1600))
    (hon : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inl (k, i)) (.inr (l, j)) = if k = l then (if i = row a l j then ϱ 1620 else 0)
      else if ∃ j', row a k j' = i then 0 else ρ * (ϱ 1621 - ϱ 1620))
    (hno : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inr (l, j)) (.inl (k, i)) = S ϱ ρ a (.inl (k, i)) (.inr (l, j)))
    (hnn : ∀ ϱ ρ a k i l j, S ϱ ρ a (.inr (k, i)) (.inr (l, j)) = 1000 + (if (k, i) = (l, j) then 1 else 0))
    (f : ℝ) (hf : f = 1 + 1800 * (ϱ₁ 1601 - ϱ₁ 1600))
    (c : (Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20) → ℝ) (hco : ∀ p, c (.inl p) = (1 + 1800 * (ϱ₁ 1601 - ϱ₁ 1600)) / √2000)
    (hcn : ∀ p, c (.inr p) = (ϱ₁ 1620 + 1620 * (ϱ₁ 1621 - ϱ₁ 1620)) / √2000)
    (P₀ : Kernel 𝒜 (EuclideanSpace ℝ ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20))))
    (hP₀ : ∀ a, P₀ a = multivariateGaussian 0 (S ϱ₀ 0.45 a))
    (P₁ : Kernel 𝒜 (EuclideanSpace ℝ (((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20)) ⊕ Unit)))
    (hP₁ : ∀ a, P₁ a = multivariateGaussian 0
      (Matrix.fromBlocks (S ϱ₁ 1 a) (Matrix.of fun i _ => c i) (Matrix.of fun _ i => c i) (Matrix.of fun _ _ => f)))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (X : (𝒜 × EuclideanSpace ℝ ((Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20))) × 𝒰 → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q)
    (α : ℝ) (hmiss : ((π ⊗ₘ P₁).prod ν).real
      {q | 1.96 * X ((q.1.1, WithLp.toLp 2 fun i => q.1.2 (Sum.inl i)), q.2) < |q.1.2 (Sum.inr ())|} = α) :
    ENNReal.ofReal (√4.29 / 1.5991 * (1.954 - 7.26 * α)) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) ∧
    (α ≤ 0.05 → ENNReal.ofReal 2.06 ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν)) ∧
    (∫⁻ q, ENNReal.ofReal (X q) ∂((π ⊗ₘ P₀).prod ν) ≤ ENNReal.ofReal 1.75 → 0.083 < α) := by
  -- the numbers of the two curves
  obtain ⟨hr₀, hc₀, hc₁⟩ := even_curve ϱ₀ hϱ₀
  obtain ⟨er, e0, e1⟩ := opponent_numbers ϱ₁ hϱ₁
  have r0 : 0 ≤ ϱ₁ 1620 := by rw [er]; norm_num
  have r1 : ϱ₁ 1620 ≤ 0.55 := by rw [er]; norm_num
  have d0 : 0 ≤ ϱ₁ 1601 - ϱ₁ 1600 := by rw [e0]; norm_num
  have d0' : ϱ₁ 1601 - ϱ₁ 1600 ≤ 0.002 := by rw [e0]; norm_num
  have d1 : 0 ≤ ϱ₁ 1621 - ϱ₁ 1620 := by rw [e1]; norm_num
  have d1' : ϱ₁ 1621 - ϱ₁ 1620 ≤ 0.002 := by rw [e1]; norm_num
  have g0 := abs_le.1 hr₀
  have g1 := abs_le.1 hc₀
  have g2 := abs_le.1 hc₁
  -- the two families of covariance matrices
  have hS : ∀ ϱ ρ a, S ϱ ρ a = evenCov (row a) (ϱ 1620) (ρ * (ϱ 1601 - ϱ 1600)) (ρ * (ϱ 1621 - ϱ 1620)) := fun ϱ ρ a => by
    ext (⟨k, i⟩ | ⟨l, j⟩) (⟨k', i'⟩ | ⟨l', j'⟩)
    · rw [hoo]; rfl
    · rw [hon]; rfl
    · rw [hno, hon]; rfl
    · rw [hnn]; rfl
  have hS₁ : ∀ a, S ϱ₁ 1 a = evenCov (row a) (ϱ₁ 1620) (ϱ₁ 1601 - ϱ₁ 1600) (ϱ₁ 1621 - ϱ₁ 1620) := fun a => by rw [hS, one_mul, one_mul]
  have p0 : ∀ a, (S ϱ₀ 0.45 a).PosDef := fun a => by
    rw [hS]; apply evenCov_posDef (row a) (hrow a) <;> linarith
  have p1 : ∀ a, (S ϱ₁ 1 a).PosDef := fun a => by
    rw [hS₁]; exact evenCov_posDef (row a) (hrow a) _ _ _ r0 r1 d0 d0' d1 d1'
  -- the conditional variance and the four quantities
  obtain ⟨n1, n2, n3, n4, n5⟩ := even_numbers _ _ _ _ _ _ ϱ₁ hϱ₁ rfl rfl rfl hr₀ hc₀ hc₁ _ _ rfl rfl _ (fun _ => rfl) _ rfl
  have hv : ∀ a, 4.29 ≤ f - c ⬝ᵥ (S ϱ₁ 1 a)⁻¹ *ᵥ c := fun a => by
    rw [hS₁, evenCov_quadratic (row a) (hrow a) _ _ _ r0 r1 d0 d0' d1 d1' _ _ c
      (funext fun p => by rcases p with p | p; exacts [hco p, hcn p]) _ rfl, hf]
    exact n1
  have tr : ∀ a n, 1 ≤ n → _ := fun a n hn => evenCov_trace_pow (row a) (hrow a) (ϱ₀ 1620) (0.45 * (ϱ₀ 1601 - ϱ₀ 1600))
    (0.45 * (ϱ₀ 1621 - ϱ₀ 1620)) _ _ _ r0 r1 d0 d0' d1 d1' (1 - (S ϱ₁ 1 a)⁻¹ * S ϱ₀ 0.45 a) (by rw [hS₁, hS]) _ _ rfl rfl n hn
  have hq : ∀ a, (-(1 - (S ϱ₁ 1 a)⁻¹ * S ϱ₀ 0.45 a).trace - Real.log (1 - (1 - (S ϱ₁ 1 a)⁻¹ * S ϱ₀ 0.45 a)).det) / 2 ≤ 0.016 ∧
      ((1 - (S ϱ₁ 1 a)⁻¹ * S ϱ₀ 0.45 a) ^ 2).trace / 2 ≤ 0.032 ∧ |((1 - (S ϱ₁ 1 a)⁻¹ * S ϱ₀ 0.45 a) ^ 3).trace| ≤ 0.003 ∧
      3 * ((1 - (S ϱ₁ 1 a)⁻¹ * S ϱ₀ 0.45 a) ^ 4).trace ≤ 0.001 := fun a => by
    have h2 := tr a 2 (by norm_num)
    have h3 := tr a 3 (by norm_num)
    have h4 := tr a 4 (by norm_num)
    refine ⟨(entropy_le_of_traces (p0 a) (p1 a) rfl ?_).trans ?_, ?_, ?_, ?_⟩
    · rw [h4]; linarith
    · rw [h2, h3, h4]; exact n2
    · rw [h2]; exact n3
    · rw [h3]; exact n4
    · rw [h4]; exact n5
  have main := fun (β : ℝ) (hβ : α ≤ β) => half_width_ge_of_close_covariances π (S ϱ₀ 0.45) (S ϱ₁ 1) p0 p1 (fun _ => c) (fun _ => f) hv P₀ hP₀
    P₁ hP₁ ν β X hX hX0 (hmiss.le.trans hβ) _ (fun _ => rfl) hq
  refine ⟨(main α le_rfl).1, fun h => (main 0.05 h).2 rfl, fun h => ?_⟩
  by_contra hα
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 ((main α le_rfl).1.trans h)
  have h2 : (2.0712 : ℝ) ≤ √4.29 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 := mul_le_mul h2 (show (1.35142 : ℝ) ≤ 1.954 - 7.26 * α by linarith) (by norm_num) (Real.sqrt_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h1
  linarith

end LengthBound
