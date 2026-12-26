import Reciprocity.Pair
/-! # Any resampling scheme has its variance on the overlap curve

Models are trained on fixed sets of `n` rows and scored on rows outside their training sets, with fixed weights. The second moment of
the weighted sum of centred losses uses only the curve `ov` (one row scored by two models) and `recip` (two rows that lie in each
other's training sets). Every other pair of terms is uncorrelated. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Scheme
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {n : ℕ} {A A' : Finset ι} {i j : ι}

/-- All pairs of centred losses at once. -/
theorem pair_any (h : SqAt T P ν n) (hA : A.card = n) (hA' : A'.card = n) (hi : i ∉ A) (hj : j ∉ A') :
    ∫ q, held T P A i q * held T P A' j q ∂(Measure.pi fun _ : ι => P).prod ν
      = if i = j then ov T P ν n (A ∩ A').card else if j ∈ A ∧ i ∈ A' then recip T P ν n (A ∩ A').card else 0 := by
  split_ifs with h1 h2
  · subst h1
    rw [same_row h h hA hA' hi hj]
    exact ov_sets h hA hA' rfl
  · exact pair_eq h hA hA' hi hj h2.1 h2.2 rfl
  · rcases not_and_or.1 h2 with h3 | h3
    · rw [← zero_row h h hA' hA hj h3 hi h1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => mul_comm _ _)
    · exact zero_row h h hA hA' hi h3 hj (Ne.symm h1)

variable {τ : Type*} [Fintype τ] {W E : τ → Finset ι} {w : τ → ι → ℝ}

omit [Fintype ι] in
/-- The two kinds of pairs that count. -/
lemma split_pairs {E₁ E₂ W₁ W₂ : Finset ι} (h₁ : ∀ i ∈ E₁, i ∉ W₁) (v₁ v₂ : ι → ℝ) (a g : ℝ) :
    ∑ i ∈ E₁, ∑ j ∈ E₂, v₁ i * v₂ j * (if i = j then a else if j ∈ W₁ ∧ i ∈ W₂ then g else 0)
      = (∑ i ∈ E₁ ∩ E₂, v₁ i * v₂ i) * a + (∑ i ∈ E₁ ∩ W₂, ∑ j ∈ E₂ ∩ W₁, v₁ i * v₂ j) * g := by
  have e : ∀ i ∈ E₁, ∑ j ∈ E₂, v₁ i * v₂ j * (if i = j then a else if j ∈ W₁ ∧ i ∈ W₂ then g else 0)
      = (if i ∈ E₂ then v₁ i * v₂ i * a else 0) + if i ∈ W₂ then (∑ j ∈ E₂ ∩ W₁, v₁ i * v₂ j) * g else 0 := fun i hi => by
    have e1 : ∀ j ∈ E₂, v₁ i * v₂ j * (if i = j then a else if j ∈ W₁ ∧ i ∈ W₂ then g else 0)
        = (if i = j then v₁ i * v₂ j * a else 0) + if j ∈ W₁ then (if i ∈ W₂ then v₁ i * v₂ j * g else 0) else 0 := fun j _ => by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (h₁ i hi), add_zero]
      · rw [ite_eq_right hij, ite_eq_right hij, zero_add]
        by_cases h2 : j ∈ W₁ <;> by_cases h3 : i ∈ W₂ <;> simp [h2, h3]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    congr 1
    split_ifs
    · rw [Finset.sum_mul]
    · exact Finset.sum_const_zero
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.filter_mem_eq_inter, Finset.sum_mul, Finset.sum_mul]

omit [DecidableEq ι] [Fintype τ] in
lemma memLp_scheme (h : SqAt T P ν n) (hW : ∀ t, (W t).card = n) (hE : ∀ t, ∀ i ∈ E t, i ∉ W t) (t : τ) :
    MemLp (fun q => ∑ i ∈ E t, w t i * held T P (W t) i q) 2 ((Measure.pi fun _ : ι => P).prod ν) :=
  memLp_finsetSum _ fun i hi => (h.held (hW t) (hE t i hi)).2.const_mul _

/-- The second moment of any weighted sum of centred held-out losses. -/
theorem scheme_sq (h : SqAt T P ν n) (hW : ∀ t, (W t).card = n) (hE : ∀ t, ∀ i ∈ E t, i ∉ W t) :
    ∫ q, (∑ t, ∑ i ∈ E t, w t i * held T P (W t) i q) ^ 2 ∂(Measure.pi fun _ : ι => P).prod ν
      = ∑ t, ∑ t', ((∑ i ∈ E t ∩ E t', w t i * w t' i) * ov T P ν n (W t ∩ W t').card
          + (∑ i ∈ E t ∩ W t', ∑ j ∈ E t' ∩ W t, w t i * w t' j) * recip T P ν n (W t ∩ W t').card) := by
  simp only [sq]
  rw [Ladder.integral_sum_mul_sum univ univ (fun t _ => memLp_scheme h hW hE t) fun t _ => memLp_scheme h hW hE t]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [Ladder.integral_sum_mul_sum (E t) (E t') (fun i hi => (h.held (hW t) (hE t i hi)).2.const_mul _)
    fun i hi => (h.held (hW t') (hE t' i hi)).2.const_mul _, ← split_pairs (hE t)]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [← pair_any h (hW t) (hW t') (hE t i hi) (hE t' j hj), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)

omit [DecidableEq ι] in
/-- The weighted sum has mean zero. -/
theorem scheme_mean (h : SqAt T P ν n) (hW : ∀ t, (W t).card = n) (hE : ∀ t, ∀ i ∈ E t, i ∉ W t) :
    ∫ q, ∑ t, ∑ i ∈ E t, w t i * held T P (W t) i q ∂(Measure.pi fun _ : ι => P).prod ν = 0 := by
  rw [integral_finsetSum _ fun t _ => (memLp_scheme h hW hE t).integrable one_le_two]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_finsetSum _ fun i hi => ((h.held (hW t) (hE t i hi)).2.const_mul _).integrable one_le_two]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [integral_const_mul, held_mean h (hW t) (hE t i hi), mul_zero]

/-- The same with the diagonal written out. -/
theorem scheme_var [DecidableEq τ] (h : SqAt T P ν n) (hW : ∀ t, (W t).card = n) (hE : ∀ t, ∀ i ∈ E t, i ∉ W t) :
    Var[fun q => ∑ t, ∑ i ∈ E t, w t i * held T P (W t) i q; (Measure.pi fun _ : ι => P).prod ν]
      = ov T P ν n n * ∑ t, ∑ i ∈ E t, w t i ^ 2
        + ∑ t, ∑ t' with t' ≠ t, ((∑ i ∈ E t ∩ E t', w t i * w t' i) * ov T P ν n (W t ∩ W t').card
          + (∑ i ∈ E t ∩ W t', ∑ j ∈ E t' ∩ W t, w t i * w t' j) * recip T P ν n (W t ∩ W t').card) := by
  have m := memLp_finsetSum univ fun t (_ : t ∈ univ) => memLp_scheme (w := w) h hW hE t
  rw [variance_of_integral_eq_zero m.aestronglyMeasurable.aemeasurable (scheme_mean h hW hE), scheme_sq h hW hE, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ t), Finset.filter_ne' univ t]
  congr 1
  have e : E t ∩ W t = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_left.2 (hE t))
  rw [Finset.inter_self, Finset.inter_self, hW t, e, Finset.sum_empty, zero_mul, add_zero, mul_comm]
  simp only [sq]

end Scheme

end Reciprocity
