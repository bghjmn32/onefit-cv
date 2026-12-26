import Reciprocity.Pair
import Reciprocity.Curve
/-! # K-fold cross-validation: the variance is a within part and a cross part

`outFold K b k` is the training set of fold `k`. A centred held-out loss has second moment `ov L L`; two of them in one fold are
uncorrelated; two of them in different folds have covariance `recip L m`. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Folds
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n K b : ℕ}

lemma held_sq (h : SqAt T P ν n) {ι : Type*} [Fintype ι] {A : Finset ι} (hA : A.card = n) {i : ι} (hi : i ∉ A) :
    ∫ q, held T P A i q ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν = ov T P ν n n := by
  classical
  simp only [sq]
  rw [same_row h h hA hA hi hi]
  exact ov_sets h hA hA (by rw [Finset.inter_self, hA])

lemma notMem_own (p : Fin K × Fin b) : p ∉ outFold K b p.1 := fun h => mem_outFold.1 h rfl

lemma cross_fold (h : SqAt T P ν ((K - 1) * b)) {p q : Fin K × Fin b} (hpq : q.1 ≠ p.1) :
    ∫ ω, held T P (outFold K b p.1) p ω * held T P (outFold K b q.1) q ω ∂(Measure.pi fun _ => P).prod ν
      = recip T P ν ((K - 1) * b) ((K - 2) * b) :=
  pair_eq h (card_outFold _) (card_outFold _) (notMem_own p) (notMem_own q) (mem_outFold.2 hpq) (mem_outFold.2 hpq.symm)
    (card_out_inter hpq.symm)

lemma same_fold (h : SqAt T P ν ((K - 1) * b)) {p q : Fin K × Fin b} (hpq : q.1 = p.1) (hne : q ≠ p) :
    ∫ ω, held T P (outFold K b p.1) p ω * held T P (outFold K b q.1) q ω ∂(Measure.pi fun _ => P).prod ν = 0 :=
  zero_row h h (card_outFold _) (card_outFold _) (notMem_own p) (by rw [hpq]; exact notMem_own p) (notMem_own q) hne

lemma within_sum (h : SqAt T P ν ((K - 1) * b)) :
    ∑ p : Fin K × Fin b, ∫ ω, held T P (outFold K b p.1) p ω ^ 2 ∂(Measure.pi fun _ => P).prod ν
      = K * b * ov T P ν ((K - 1) * b) ((K - 1) * b) := by
  rw [Finset.sum_congr rfl fun p _ => held_sq h (card_outFold _) (notMem_own p), Finset.sum_const, nsmul_eq_mul]
  simp

lemma cross_sum (h : SqAt T P ν ((K - 1) * b)) :
    ∑ p : Fin K × Fin b, ∑ q with q.1 ≠ p.1,
        ∫ ω, held T P (outFold K b p.1) p ω * held T P (outFold K b q.1) q ω ∂(Measure.pi fun _ => P).prod ν
      = K * b * (((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b)) := by
  have e : ∀ p : Fin K × Fin b, ∑ q with q.1 ≠ p.1,
        ∫ ω, held T P (outFold K b p.1) p ω * held T P (outFold K b q.1) q ω ∂(Measure.pi fun _ => P).prod ν
      = ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b) := fun p => by
    rw [Finset.sum_congr rfl fun q hq => cross_fold h (Finset.mem_filter.1 hq).2, Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact card_outFold p.1
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_const, nsmul_eq_mul]
  simp

/-- The second moment of the sum of all centred held-out losses. -/
theorem sum_held_sq (h : SqAt T P ν ((K - 1) * b)) :
    ∫ ω, (∑ p : Fin K × Fin b, held T P (outFold K b p.1) p ω) ^ 2 ∂(Measure.pi fun _ => P).prod ν
      = K * b * (ov T P ν ((K - 1) * b) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b)) := by
  have h2 : ∀ p ∈ (univ : Finset (Fin K × Fin b)), MemLp (held T P (outFold K b p.1) p) 2 ((Measure.pi fun _ => P).prod ν) :=
    fun p _ => (h.held (card_outFold _) (notMem_own p)).2
  have e1 : ∫ ω, (∑ p : Fin K × Fin b, held T P (outFold K b p.1) p ω) ^ 2 ∂(Measure.pi fun _ => P).prod ν
      = ∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b,
        ∫ ω, held T P (outFold K b p.1) p ω * held T P (outFold K b q.1) q ω ∂(Measure.pi fun _ => P).prod ν := by
    simp only [sq]; exact Ladder.integral_sum_mul_sum univ univ h2 h2
  have e2 : ∀ p : Fin K × Fin b, ∑ q : Fin K × Fin b,
        ∫ ω, held T P (outFold K b p.1) p ω * held T P (outFold K b q.1) q ω ∂(Measure.pi fun _ => P).prod ν
      = (∑ q with q.1 ≠ p.1,
          ∫ ω, held T P (outFold K b p.1) p ω * held T P (outFold K b q.1) q ω ∂(Measure.pi fun _ => P).prod ν)
        + ∫ ω, held T P (outFold K b p.1) p ω ^ 2 ∂(Measure.pi fun _ => P).prod ν := fun p => by
    rw [← Finset.sum_filter_add_sum_filter_not univ fun q : Fin K × Fin b => q.1 ≠ p.1]
    congr 1
    rw [Finset.sum_eq_single_of_mem p (by simp) fun q hq hne =>
      same_fold h (not_not.1 (Finset.mem_filter.1 hq).2) hne]
    simp only [sq]
  rw [e1, Finset.sum_congr rfl fun p _ => e2 p, Finset.sum_add_distrib, cross_sum h, within_sum h]
  ring

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] in
/-- The deviation of the cross-validation average from the mean risk of the fold models is the mean of the centred losses. -/
lemma cv_dev (hK : 1 ≤ K) (hb : 1 ≤ b) (q : (Fin K × Fin b → Z) × 𝒰) :
    (∑ p, T q.2 ((outFold K b p.1).val.map q.1) (q.1 p)) / (K * b)
        - (∑ k, ∫ ζ, T q.2 ((outFold K b k).val.map q.1) ζ ∂P) / K
      = (∑ p, held T P (outFold K b p.1) p q) / (K * b) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have e : ∑ p : Fin K × Fin b, held T P (outFold K b p.1) p q
      = ∑ p, T q.2 ((outFold K b p.1).val.map q.1) (q.1 p)
        - b * ∑ k, ∫ ζ, T q.2 ((outFold K b k).val.map q.1) ζ ∂P := by
    unfold held gl
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type (f := fun p : Fin K × Fin b =>
      ∫ ζ, T q.2 ((outFold K b p.1).val.map q.1) ζ ∂P)]
    simp [Finset.mul_sum]
  rw [e]; field_simp

/-- The variance of cross-validation, for every learner that is symmetric in its rows. -/
theorem cv_var (h : SqAt T P ν ((K - 1) * b)) (hK : 1 ≤ K) (hb : 1 ≤ b) :
    Var[fun q => √((K : ℝ) * b) * ((∑ p, T q.2 ((outFold K b p.1).val.map q.1) (q.1 p)) / (K * b)
        - (∑ k, ∫ ζ, T q.2 ((outFold K b k).val.map q.1) ζ ∂P) / K); (Measure.pi fun _ : Fin K × Fin b => P).prod ν]
      = ov T P ν ((K - 1) * b) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b) := by
  have hn : (0 : ℝ) < K * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have h2 : ∀ p ∈ (univ : Finset (Fin K × Fin b)), MemLp (held T P (outFold K b p.1) p) 2 ((Measure.pi fun _ => P).prod ν) :=
    fun p _ => (h.held (card_outFold _) (notMem_own p)).2
  have m2 := memLp_finsetSum _ h2
  have e : (fun q : (Fin K × Fin b → Z) × 𝒰 => √((K : ℝ) * b) * ((∑ p, T q.2 ((outFold K b p.1).val.map q.1) (q.1 p)) / (K * b)
        - (∑ k, ∫ ζ, T q.2 ((outFold K b k).val.map q.1) ζ ∂P) / K))
      = fun q => √((K : ℝ) * b) / (K * b) * ∑ p, held T P (outFold K b p.1) p q := by
    funext q; rw [cv_dev hK hb]; ring
  have z : ∫ q, ∑ p, held T P (outFold K b p.1) p q ∂(Measure.pi fun _ : Fin K × Fin b => P).prod ν = 0 := by
    rw [integral_finsetSum _ fun p hp => (h2 p hp).integrable one_le_two]
    exact Finset.sum_eq_zero fun p _ => held_mean h (card_outFold _) (notMem_own p)
  rw [e, variance_of_integral_eq_zero (m2.aestronglyMeasurable.aemeasurable.const_mul _) (by rw [integral_const_mul, z, mul_zero])]
  simp only [mul_pow]
  rw [integral_const_mul, sum_held_sq h, div_pow, Real.sq_sqrt hn.le]
  field_simp

end Folds

end Reciprocity
