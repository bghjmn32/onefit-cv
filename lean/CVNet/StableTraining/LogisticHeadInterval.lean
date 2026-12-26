import CVNet.StableTraining.LogisticHeadVariance
import CVNet.StableTraining.StableTrainingWidth
import CVNet.StableTraining.SubGaussianFeatures
/-! # Example: ridge-penalised logistic regression on frozen Gaussian features

A linear head is fitted to frozen features by gradient descent on the logistic loss with weight decay,
from any initial value, with any schedule of small step sizes and any batch schedule with bounded
weights, for any number of steps. The features are Gaussian, in dimension up to a
multiple of the sample size, and the labels come from an arbitrary teacher with random flips. Every
hypothesis of the general theorems is verified, the lower bound of the true variance included. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- **Every hypothesis of the general theorems holds** for ridge-penalised logistic regression on frozen Gaussian
features: the training rule is stable with `Λ = max 1 (1 / lam)` for every number of steps, and the
true variance is bounded below. The constants depend only on the feature scale, the aspect ratio, the cost ratio, the
penalty and the largest sample weight. -/
theorem logisticHead_hypotheses (C₀ C₁ cost lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hcost0 : 0 ≤ cost) (hlam : 0 < lam) :
    ∃ A ϱ η₀ : ℝ, 0 < η₀ ∧
      ∀ (K b d : ℕ) (ρ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (T : ℕ), 2 ≤ K → 2 ≤ b →
        0 ≤ ρ → ρ ≤ 1 → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
          IsProbabilityMeasure (gaussTeacher d C₁ y₀ ρ) ∧
          (logisticHead q lam cost).StableTraining (gaussTeacher d C₁ y₀ ρ) T A ϱ (max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ)
            (max 1 (1 / lam)) 1 ∧
          ρ * (1 - ρ) * ((cost - 1) / 4) ^ 2 ≤ ((logisticHead q lam cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ) ∧
          (logisticHead q lam cost).ConvexDecay T A ϱ lam := by
  obtain ⟨A₀, hA0, hA₀⟩ := exists_logistic_bound cost
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  refine ⟨A, ϱ, (lam + 2 * A ^ 2 * ϱ ^ 2)⁻¹, inv_pos.2 hstep, ?_⟩
  intro K b d ρ y₀ q T hK hb hρ0 hρ1 hd hy hlr hwt
  have hP : IsProbabilityMeasure (gaussTeacher d C₁ y₀ ρ) := nd_isProb_teacher _ hy hρ0 hρ1
  have hS : SubG C₁ (gaussTeacher d C₁ y₀ ρ) := nd_subG_teacher _ hy hρ0 hρ1 (nd_gaussFeat_subG d hC₁)
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hsym : SymmetricLaw ((gaussTeacher d C₁ y₀ ρ).map Prod.fst) := by
    rw [gaussTeacher_map_fst hy hρ0 hρ1]; exact gaussFeat_symmetric d _
  have hplain := logisticHead_plainGD (lam := lam) hA₀ (fun t => (hlr t).1) hwt
  have hcd : (logisticHead q lam cost).ConvexDecay T A ϱ lam := logisticHead_convexDecay hlam (fun t => by
    have := mul_le_mul_of_nonneg_right (hlr t).2 hstep.le
    rwa [inv_mul_cancel₀ hstep.ne'] at this) fun k t s => (hwt k t s).1
  exact ⟨hP, hcd.stableTraining hplain hK (by simp) (hS.subGaussianReading hC₁) (hS.prob_stack_gt_le hC₀ hC₁ hn hd),
    logisticHead_s2_ge hcost0 hsym (mul_nonneg hρ0 (by linarith)) (nd_noisyLabel_teacher _ hy hρ0 hρ1) (by omega) (by omega) T,
    hcd⟩

theorem noise_cost_pos {ρ cost : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost : cost ≠ 1) :
    0 < ρ * (1 - ρ) * ((cost - 1) / 4) ^ 2 := by
  have h1 : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  have h2 : (cost - 1) / 4 ≠ 0 := by
    have := sub_ne_zero.2 hcost
    positivity
  positivity

/-- **Logistic regression with a ridge penalty on frozen Gaussian features: coverage for any number of
steps, with nothing left to assume.** `n = K b` samples; features `N(0, (C₁/2)² I_d)` in dimension
`d ≤ C₀ n`; labels from an arbitrary measurable teacher `y₀`, flipped with probability `ρ ∈ (0, 1)`; the
head is trained from any initial value for any number `T` of steps, with any step sizes in
`[0, η₀]` and any nonnegative sample weights at most `W`, on the logistic loss with weight decay
`lam > 0`; evaluation by the Brier score with cost ratio `cost ≠ 1`. Then the coverage error of the
interval is at most `C (log (e n (T + 1)))¹² / √n` at every level. -/
theorem logistic_head_interval (K : ℕ) (hK : 2 ≤ K) (C₀ C₁ ρ cost lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) :
    ∃ C η₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) → ∀ z α : ℝ, IsTwoSided z α →
          |((logisticHead q lam cost).toCV T).cover (gaussTeacher d C₁ y₀ ρ) z - (1 - α)|
            ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := logisticHead_hypotheses C₀ C₁ cost lam W hC₀ hC₁ hcost0 hlam
  obtain ⟨C, hC, H⟩ := stable_training_interval.{0, 0, 0} K hK A ϱ (max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ) _ 1
    (noise_cost_pos hρ0 hρ1 hcost)
  refine ⟨C * max 1 (1 / lam) ^ 44, η₀, by positivity, hη, ?_⟩
  intro b d y₀ q T hb hd hy hlr hwt z α hz
  obtain ⟨hP, hS, hs2, -⟩ := H₁ K b d ρ y₀ q T hK hb hρ0.le hρ1.le hd hy hlr hwt
  exact H (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ (gaussTeacher d C₁ y₀ ρ) b (logisticHead q lam cost) T _ hb hS hs2 z α hz

/-- **The same example without retraining**: the variance estimate is read off the stored training runs. -/
theorem logistic_head_interval_without_retraining (K : ℕ) (hK : 2 ≤ K) (C₀ C₁ ρ cost lam W : ℝ) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 < C₁) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) :
    ∃ C η₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) → ∀ z α : ℝ, IsTwoSided z α →
          |(sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).real
              {x | |√((K : ℝ) * b) * (((logisticHead q lam cost).toCV T).Rhat x
                  - ((logisticHead q lam cost).toCV T).Rbar (gaussTeacher d C₁ y₀ ρ) x)|
                ≤ z * √((logisticHead q lam cost).tangentVhat T x)} - (1 - α)|
            ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := logisticHead_hypotheses C₀ C₁ cost lam W hC₀ hC₁ hcost0 hlam
  obtain ⟨C, hC, H⟩ := stable_training_interval_without_retraining.{0, 0, 0} K hK A ϱ (max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) _ 1 (noise_cost_pos hρ0 hρ1 hcost)
  refine ⟨C * max 1 (1 / lam) ^ 44, η₀, by positivity, hη, ?_⟩
  intro b d y₀ q T hb hd hy hlr hwt z α hz
  obtain ⟨hP, hS, hs2, -⟩ := H₁ K b d ρ y₀ q T hK hb hρ0.le hρ1.le hd hy hlr hwt
  exact H (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ (gaussTeacher d C₁ y₀ ρ) b (logisticHead q lam cost) T _ hb hS hs2 z α hz

/-- **The same example: the intervals have the right width**, for any number of steps: outside an event of probability at most
`C (log (e n (T + 1)))¹² / (ε² n)` both standard errors are within a factor `1 ± ε` of the true standard deviation. -/
theorem logistic_head_width (K : ℕ) (hK : 2 ≤ K) (C₀ C₁ ρ cost lam W : ℝ) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 < C₁) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) :
    ∃ C η₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).real
              {x | ¬ |√(((logisticHead q lam cost).toCV T).Vhat x)
                    - √(((logisticHead q lam cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))|
                ≤ ε * √(((logisticHead q lam cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))}
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) ∧
            (sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).real
              {x | ¬ |√((logisticHead q lam cost).tangentVhat T x)
                    - √(((logisticHead q lam cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))|
                ≤ ε * √(((logisticHead q lam cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))}
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := logisticHead_hypotheses C₀ C₁ cost lam W hC₀ hC₁ hcost0 hlam
  obtain ⟨C, hC, H⟩ := stable_training_width.{0, 0, 0} K hK A ϱ (max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) _ 1 (noise_cost_pos hρ0 hρ1 hcost)
  refine ⟨C * max 1 (1 / lam) ^ 44, η₀, by positivity, hη, ?_⟩
  intro b d y₀ q T hb hd hy hlr hwt ε hε hε1
  obtain ⟨hP, hS, hs2, -⟩ := H₁ K b d ρ y₀ q T hK hb hρ0.le hρ1.le hd hy hlr hwt
  exact H (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ (gaussTeacher d C₁ y₀ ρ) b (logisticHead q lam cost) T _ hb hS hs2 ε hε hε1

end CVNet
