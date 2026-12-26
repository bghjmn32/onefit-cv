import CVNet.Estimable.GradientTraining
import CVNet.Estimable.RandomOrder
import CVNet.Estimable.Combination
import CVNet.Estimable.ClassicalTarget
/-! # The boundary of unbiased estimation from one run of `K`-fold cross-validation

`kfold_boundary` collects the results on one run. All statements quantify over all symmetric learners with bounded loss and over all
populations; statistics may be randomised, may store everything and may retrain models without limit. They are
about exact unbiasedness, and do not exclude an estimator with a small bias.

The other modules: gradient training as a symmetric learner (`GradientTraining`), randomised training and random orders
(`RandomTraining`, `RandomOrder`), weighted sums of covariances and second partitions (`Combination`), and the
variance of the estimate around its own mean (`ClassicalTarget`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

/-- **One run is two observations short, and one deletion in each training set makes up for them.** A run of `K`-fold
cross-validation on `K b` observations, `K, b ≥ 2`; folds `k ≠ l`, and in each of them two different points: `(k,i)`,
`(k,i')` and `(l,j)`, `(l,j')`. `S_k` is the training set of fold `k`.
1. The cross-fold covariance `C` has an unbiased estimator from `N` observations if and only if `N ≥ K b + 2`.
2. The same holds for the variance `s² = n E(R̂ - R̄)²` of the cross-validation error.
3. After deleting `(l,j)` from `S_k` only: if and only if `N ≥ K b + 1`.
4. After deleting `(l,j)` from `S_k` and `(k,i)` from `S_l`: if and only if `N ≥ K b`; the run itself is enough.
5. The trace of the deletion table is such an estimator: its expectation is `L = (K-1) b` times the covariance in 4, for every learner and
   every population, without a remainder.
6. So the bias of the variance estimate `V̂` is `L` times the change of the covariance when each of the two training sets loses
   one point, and there is no other term. -/
theorem kfold_boundary {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i)
    (hj : j' ≠ j) :
    (∀ N : ℕ, (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P => (A.kfold K b).Cn P) ↔ K * b + 2 ≤ N) ∧
    (∀ N : ℕ, (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P => (A.kfold K b).s2 P) ↔ K * b + 2 ≤ N) ∧
    (∀ N : ℕ, (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P =>
      A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l ∅) (k, i') (l, j')) ↔ K * b + 1 ≤ N) ∧
    (∀ N : ℕ, (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P =>
      A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j')) ↔ K * b ≤ N) ∧
    (∀ (Z : Type u) [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P],
      ∫ x, Qform (center ((A.kfold K b).delTable x)) ∂sampleLaw K b P = ((K : ℝ) - 1) * b *
        A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j')) ∧
    (∀ (Z : Type u) [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P],
      ∫ x, (A.kfold K b).Vhat x ∂sampleLaw K b P - (A.kfold K b).s2 P = ((K : ℝ) - 1) * b *
        (A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j')
          - A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i') (l, j'))) :=
  ⟨kfold_cov_estimable_iff hK (by omega), kfold_s2_estimable_iff hK (by omega),
    fun N => (deletions_needed hkl hi hj N).2.1, fun N => (deletions_needed hkl hi hj N).2.2.2,
    fun _ _ A P _ => A.integral_trace P hb hkl hi hj, fun _ _ A P _ => A.integral_Vhat_sub_s2 P hK hb hkl hi hj⟩

end CVNet
