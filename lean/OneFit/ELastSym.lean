import OneFit.EFinal
import OneFit.ELastSpell
/-! # `K` training runs in total, for learners that treat all folds alike

For these learners the lower bound for the variance of the full `K`-fold run is enough: the variance of the scored folds is at
least one half of it. The hypotheses are then those of the theorem on one more fit. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo FoldSymmetric equalPairs_of_foldSymmetric)

namespace OneFit

universe u

/-- **`K` training runs in total are enough, under the hypotheses of one more fit.** The learner is applied by the same rule in every
fold and does not look at the order of its training points. -/
theorem last_fit_symmetric {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → FoldSymmetric A →
      ∀ k q : Fin K, k ≠ q → ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h k q y.1 y.2) κ₀ C (rate K b h ℓ)
        (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := last_fit.{u} hK hs0 hs1 hA Cω (c₀ / 2) κ₀ (by positivity) hκ
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T h1 h2 hS k q hkq => ?_⟩
  have hE := equalPairs_of_foldSymmetric A P hS
  refine hC Z P b h A c₀ ℓ hb T h1 h2 hE k q hkq (le_trans (div_le_div_of_nonneg_right T.nondeg (by norm_num)) ?_)
  exact (s2Off_ge_s2 hK (by omega) hA.le T.bdd hE fun m => BlkE.integral_condVar_eq hS m q).2

/-- **The price of the saved training run.** For learners that treat all folds alike and whose missing term is not negative, the
interval from `K` training runs in total, with the true variance, is at most `√(K / (K - 1))` times as wide as the interval of the
full `K`-fold run with the true variance: at most 12 percent wider for `K = 5` and at most 5.5 percent wider for `K = 10`. -/
theorem last_fit_width {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {Z : Type u} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (A : CVNet.CVArray Z K b) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hS : FoldSymmetric A)
    (hC : 0 ≤ A.Cn P) (q : Fin K) :
    s2Off A P q ≤ A.s2 P ∧
      √(s2Off A P q / (((K : ℝ) - 1) * b)) ≤ √((K : ℝ) / ((K : ℝ) - 1)) * √(A.s2 P / ((K : ℝ) * b)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK1 : 0 < (K : ℝ) - 1 := by linarith
  have h1 := s2Off_eq hK hb hM0 hM (equalPairs_of_foldSymmetric A P hS) fun m => BlkE.integral_condVar_eq hS m q
  have h2 := (CVNet.s2_decomp hK (by omega) P A hM).1
  have h3 : s2Off A P q ≤ A.s2 P := le_of_mul_le_mul_left (by rw [h1]; linarith) hK1
  refine ⟨h3, ?_⟩
  rw [← Real.sqrt_mul (div_nonneg (by linarith) hK1.le)]
  refine Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_))
  have : (K : ℝ) ≠ 0 := by linarith
  field_simp

end OneFit
