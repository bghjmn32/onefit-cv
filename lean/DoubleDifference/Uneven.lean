import DoubleDifference.OwnRounds
import DoubleDifference.Centre
/-! # Plans that need not be balanced

All folds have `b` rows, and two folds of different rounds may have any number of rows in common. The mean product of two centred losses then depends
on this number, and only on it. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt SqAtL IsMean held ov recip ownD unseenL)

namespace DoubleDifference

section Sizes
variable {K R b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}

/-- All folds have `b` rows. -/
def FoldSize (f : Fin R → ι → Fin K) (b : ℕ) : Prop := ∀ r k, (te f r k).card = b

omit [DecidableEq ι] in
lemma cell_symm (f : Fin R → ι → Fin K) (s r : Fin R) (l k : Fin K) : cell f s r l k = cell f r s k l := by
  ext i; rw [mem_cell, mem_cell, and_comm]

omit [DecidableEq ι] in
lemma cell_own {r : Fin R} {k l : Fin K} (h : k ≠ l) : (cell f r r k l).card = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun _ hi => h ((mem_cell.1 hi).1.symm.trans (mem_cell.1 hi).2))

omit [DecidableEq ι] in
lemma FoldSize.card_rows (h : FoldSize f b) (r : Fin R) : Fintype.card ι = K * b := by
  have e : ∀ k ∈ (univ : Finset (Fin K)), (univ.filter fun i => f r i = k).card = b := fun k _ => h r k
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f r) (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _),
    Finset.sum_congr rfl e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma FoldSize.tr_card (h : FoldSize f b) (r : Fin R) (k : Fin K) : (tr f r k).card = (K - 1) * b := by
  rw [tr_eq, Finset.card_compl, h.card_rows r, h r k, Nat.sub_mul, one_mul]

lemma FoldSize.shared (h : FoldSize f b) (r s : Fin R) (k l : Fin K) :
    (tr f r k ∩ tr f s l).card = (K - 1) * b - (b - (cell f r s k l).card) := by
  have e1 : tr f r k ∩ tr f s l = tr f r k \ (te f s l \ cell f r s k l) := by
    ext i; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_tr, mem_te, mem_cell]; tauto
  have s1 : te f s l \ cell f r s k l ⊆ tr f r k := fun i hi => by
    simp only [Finset.mem_sdiff, mem_te, mem_cell] at hi; exact mem_tr.2 fun e => hi.2 ⟨e, hi.1⟩
  have s2 : cell f r s k l ⊆ te f s l := fun i hi => mem_te.2 (mem_cell.1 hi).2
  rw [e1, Finset.card_sdiff_of_subset s1, Finset.card_sdiff_of_subset s2, h.tr_card, h s l]

omit [DecidableEq ι] in
/-- The rows of a fold are split by the folds of another round. -/
lemma FoldSize.row_sum (h : FoldSize f b) (r s : Fin R) (k : Fin K) : ∑ l, (cell f r s k l).card = b := by
  rw [← h r k, Finset.card_eq_sum_card_fiberwise (f := f s) (t := univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1; ext i; simp [mem_te, mem_cell]

omit [DecidableEq ι] in
/-- The rows of a fold outside a fold of another round. -/
lemma FoldSize.diff_card (h : FoldSize f b) (r s : Fin R) (k l : Fin K) :
    (((univ.filter fun i => f r i = k ∧ f s i ≠ l).card : ℕ) : ℝ) = b - (cell f r s k l).card := by
  have := Finset.card_filter_add_card_filter_not (s := te f r k) (p := fun i => f s i = l)
  have e1 : (te f r k).filter (fun i => f s i = l) = cell f r s k l := by ext i; simp [mem_te, mem_cell]
  have e2 : (te f r k).filter (fun i => ¬ f s i = l) = univ.filter fun i => f r i = k ∧ f s i ≠ l := by ext i; simp [mem_te]
  rw [e1, e2, h r k] at this
  rw [← this]; push_cast; ring

omit [DecidableEq ι] in
/-- A sum over the rows is a sum over the cells. -/
lemma sum_cells (f : Fin R → ι → Fin K) (r s : Fin R) (g : Fin K → Fin K → ℝ) :
    ∑ i, g (f r i) (f s i) = ∑ k, ∑ l, (cell f r s k l).card * g k l := by
  have e : ∀ i, g (f r i) (f s i) = ∑ k, ∑ l, if f r i = k ∧ f s i = l then g k l else 0 := fun i => by
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq ι] in
/-- The pairs of rows that both rounds separate, counted by the fold of the first row in round `r` and that of the second in round `s`. -/
lemma FoldSize.sum_apart (h : FoldSize f b) (r s : Fin R) (g : Fin K → Fin K → ℝ) :
    ∑ i, ∑ j, g (f r i) (f s j) * (apart f i j r * apart f i j s) = ∑ k, ∑ l, (b - (cell f r s k l).card : ℝ) ^ 2 * g k l := by
  have e : ∀ i j, g (f r i) (f s j) * (apart f i j r * apart f i j s)
      = ∑ k, ∑ l, g k l * ((if f r i = k ∧ f s i ≠ l then 1 else 0) * if f s j = l ∧ f r j ≠ k then 1 else 0) := fun i j => by
    rw [Finset.sum_eq_single (f r i), Finset.sum_eq_single (f s j)]
    · unfold apart
      by_cases h1 : f r i = f r j <;> by_cases h2 : f s i = f s j <;> simp [h1, h2, eq_comm]
    · intro l _ hl; rw [ite_eq_right (show ¬(f s j = l ∧ f r j ≠ f r i) from fun hh => hl hh.1.symm), mul_zero, mul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ => by
        rw [ite_eq_right (show ¬(f r i = k ∧ f s i ≠ l) from fun hh => hk hh.1.symm), zero_mul, mul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  simp only [e]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have c1 : ∑ i, (if f r i = k ∧ f s i ≠ l then (1 : ℝ) else 0) = b - (cell f r s k l).card := by
    rw [← h.diff_card r s k l, Finset.card_filter]; push_cast; rfl
  have c2 : ∑ j, (if f s j = l ∧ f r j ≠ k then (1 : ℝ) else 0) = b - (cell f r s k l).card := by
    rw [← cell_symm f s r l k, ← h.diff_card s r l k, Finset.card_filter]; push_cast; rfl
  refine Eq.trans (b := g k l * ((∑ i, if f r i = k ∧ f s i ≠ l then (1 : ℝ) else 0) * ∑ j, if f s j = l ∧ f r j ≠ k then (1 : ℝ) else 0)) ?_ ?_
  · rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  · rw [c1, c2]; ring

end Sizes

section Learner
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K R b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}

/-- The mean products of the centred losses for every plan with folds of one size. -/
lemma any_rounds (h : SqAt T P ν ((K - 1) * b)) (hf : FoldSize f b) (r s : Fin R) (i j : ι) :
    ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f s (f s j)) j ω ∂(Measure.pi fun _ => P).prod ν
      = if i = j then ov T P ν ((K - 1) * b) ((K - 1) * b - (b - (cell f r s (f r i) (f s i)).card)) else
        recip T P ν ((K - 1) * b) ((K - 1) * b - (b - (cell f r s (f r i) (f s j)).card)) * (apart f i j r * apart f i j s) := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Reciprocity.same_row h h (hf.tr_card _ _) (hf.tr_card _ _) notMem_tr notMem_tr]
    exact Reciprocity.ov_sets h (hf.tr_card _ _) (hf.tr_card _ _) (hf.shared _ _ _ _)
  · rw [ite_eq_right hij]
    unfold apart
    by_cases h1 : f r i = f r j
    · rw [ite_eq_left h1, zero_mul, mul_zero]
      have := Reciprocity.zero_row (i := j) (j := i) h h (hf.tr_card s (f s j)) (hf.tr_card r (f r i)) notMem_tr
        (fun hm => mem_tr.1 hm h1.symm) notMem_tr hij
      simp only [mul_comm (held T P (tr f r (f r i)) i _), this]
    · by_cases h2 : f s i = f s j
      · rw [ite_eq_left h2, mul_zero, mul_zero]
        exact Reciprocity.zero_row h h (hf.tr_card _ _) (hf.tr_card _ _) notMem_tr (fun hm => mem_tr.1 hm h2) notMem_tr (Ne.symm hij)
      · rw [ite_eq_right h1, ite_eq_right h2, one_mul, mul_one]
        exact Reciprocity.pair_eq h (hf.tr_card _ _) (hf.tr_card _ _) notMem_tr notMem_tr (mem_tr.2 (Ne.symm h1)) (mem_tr.2 h2)
          (hf.shared _ _ _ _)

end Learner

/-- The mean products of the centred losses when two folds of two rounds may share any number of rows: `Y c` for a row with itself in two rounds and
`γ c` for two rows, where `c` is the number of rows that the two folds have in common. -/
structure PlanProducts {Ω : Type*} [MeasurableSpace Ω] {K R n : ℕ} (μ : Measure Ω) (f : Fin R → Fin n → Fin K) (J : Fin R → Fin n → Ω → ℝ) (X : ℝ)
    (Y γ : ℕ → ℝ) : Prop where
  memLp : ∀ r i, MemLp (J r i) 2 μ
  zero : ∀ r i, ∫ ω, J r i ω ∂μ = 0
  own : ∀ r i, ∫ ω, J r i ω * J r i ω ∂μ = X
  row : ∀ r s i, r ≠ s → ∫ ω, J r i ω * J s i ω ∂μ = Y (cell f r s (f r i) (f s i)).card
  same : ∀ r i j, i ≠ j → ∫ ω, J r i ω * J r j ω ∂μ = γ 0 * apart f i j r
  cross : ∀ r s i j, r ≠ s → i ≠ j → ∫ ω, J r i ω * J s j ω ∂μ = γ (cell f r s (f r i) (f s j)).card * (apart f i j r * apart f i j s)

section Rounds
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {K R b n : ℕ} {f : Fin R → Fin n → Fin K}

/-- **The mean products for every plan** when every fit draws its own seed. -/
theorem plan_products (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hQ : IsMean T κ Q) (hf : FoldSize f b)
    {ord : Finset (Fin n) → List (Fin n)} (hord : ∀ S, (ord S : Multiset (Fin n)) = S.val) :
    PlanProducts ((Measure.pi fun _ => P).prod (seeds ν κ (Fin R × Fin K))) f (ownJ T P f ord) (ownD T P (ν.prod κ) ((K - 1) * b))
      (fun c => ov Q P ν ((K - 1) * b) ((K - 1) * b - (b - c))) (fun c => recip Q P ν ((K - 1) * b) ((K - 1) * b - (b - c))) := by
  have u := fun (r : Fin R) (k : Fin K) => unseenL (B := te f r k) (sq_fit h (r, k)) (hord (tr f r k)) (hf.tr_card r k)
    fun p hp hp' => mem_tr.1 hp' (mem_te.1 hp)
  have mem : ∀ r (i : Fin n), i ∈ te f r (f r i) := fun r i => mem_te.2 rfl
  have hq := h.mean hQ
  refine ⟨fun r i => ((u r (f r i)).atRow_sq (mem r i)).1, fun r i => (u r (f r i)).mean_zero (mem r i), fun r i => ?_, fun r s i hrs => ?_,
    fun r i j hij => ?_, fun r s i j hrs hij => ?_⟩
  · simp only [← sq]
    exact ((u r (f r i)).atRow_sq (mem r i)).2.trans
      (((sq_fit h (r, f r i)).train (hord _) (hf.tr_card _ _)).2.2.trans (ownD_fit h (r, f r i)))
  · refine (two_fits h hQ (hord _) (hord _) (hf.tr_card _ _) (hf.tr_card _ _) notMem_tr notMem_tr
      fun e => hrs (Prod.ext_iff.1 e).1).trans ?_
    rw [any_rounds hq hf, ite_eq_left rfl]
  · by_cases e : f r i = f r j
    · have o := (u r (f r i)).orth (mem r i) (mem_te.2 e.symm) hij
      rw [apart, ite_eq_left e, mul_zero, ← o]
      unfold ownJ
      rw [← e]
    · refine (two_fits h hQ (hord _) (hord _) (hf.tr_card _ _) (hf.tr_card _ _) notMem_tr notMem_tr
        fun e' => e (Prod.ext_iff.1 e').2).trans ?_
      rw [any_rounds hq hf, ite_eq_right hij, cell_own e, apart_sq]
  · refine (two_fits h hQ (hord _) (hord _) (hf.tr_card _ _) (hf.tr_card _ _) notMem_tr notMem_tr
      fun e => hrs (Prod.ext_iff.1 e).1).trans ?_
    rw [any_rounds hq hf, ite_eq_right hij]

end Rounds

end DoubleDifference
