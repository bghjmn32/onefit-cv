import NoSignal.Signs

/-! # Stability of the part of the sum between folds -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- the predictions of a fold do not involve the labels of that fold -/
def FoldBlind (fold : ι → κ) (g : ι → (ι → Bool) → ℝ) : Prop :=
  ∀ i j, fold i = fold j → ∀ s b, g i (Function.update s j b) = g i s

lemma FoldBlind.sub {fold : ι → κ} {g g' : ι → (ι → Bool) → ℝ} (h : FoldBlind fold g)
    (h' : FoldBlind fold g') : FoldBlind fold (fun i s => g i s - g' i s) := by
  intro i j hij s b
  simp only [h i j hij s b, h' i j hij s b]

lemma lin_update {a : ι → ℝ} {j : ι} (hj : a j = 0) (s : ι → Bool) (b : Bool) :
    lin a (Function.update s j b) = lin a s := by
  unfold lin
  refine sum_congr rfl fun l _ => ?_
  rcases eq_or_ne l j with rfl | h
  · simp [hj]
  · rw [Function.update_of_ne h]

/-- signed sum over one fold -/
noncomputable def block (fold : ι → κ) (g : ι → (ι → Bool) → ℝ) (k : κ) (s : ι → Bool) : ℝ :=
  ∑ i with fold i = k, sg (s i) * g i s

lemma avg_within {fold : ι → κ} {g g' : ι → (ι → Bool) → ℝ} (h : FoldBlind fold g)
    (h' : FoldBlind fold g') {i j : ι} (hij : i ≠ j) (hf : fold i = fold j) :
    avg (fun s => (sg (s i) * g i s) * (sg (s j) * g' j s)) = 0 := by
  have := avg_sg_mul_eq_zero i (fun s => g i s * (sg (s j) * g' j s)) (by
    intro s b
    rw [h i i rfl, h' j i hf.symm, Function.update_of_ne hij.symm])
  rw [← this]
  congr 1; funext s; ring

/-- the second moment of a block is the sum of the second moments of the predictions -/
lemma avg_block_sq {fold : ι → κ} {g : ι → (ι → Bool) → ℝ} (h : FoldBlind fold g) (k : κ) :
    avg (fun s => block fold g k s ^ 2) = ∑ i with fold i = k, avg (fun s => g i s ^ 2) := by
  have e : ∀ s, block fold g k s ^ 2 = ∑ i with fold i = k, ∑ j with fold j = k,
      (sg (s i) * g i s) * (sg (s j) * g j s) := by
    intro s; unfold block; rw [sq, sum_mul_sum]
  simp_rw [e]
  rw [avg_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [avg_sum, sum_eq_single i]
  · congr 1; funext s
    calc _ = (sg (s i) * sg (s i)) * g i s ^ 2 := by ring
      _ = _ := by rw [sg_mul_self, one_mul]
  · intro j hj hji
    exact avg_within h h hji.symm (((mem_filter.1 hi).2).trans ((mem_filter.1 hj).2).symm)
  · intro h1; exact absurd hi h1

/-- the cross-fold bilinear form -/
noncomputable def cross (fold : ι → κ) (g g' : ι → (ι → Bool) → ℝ) : ℝ :=
  ∑ i, ∑ j, if fold i = fold j then 0 else avg (fun s => sg (s i) * sg (s j) * (g i s * g' j s))

lemma cross_eq_blocks (fold : ι → κ) (g g' : ι → (ι → Bool) → ℝ) :
    cross fold g g' = ∑ k, ∑ l, if k = l then 0 else
      avg (fun s => block fold g k s * block fold g' l s) := by
  unfold cross
  rw [← sum_fiberwise univ fold]
  refine sum_congr rfl fun k _ => ?_
  calc _ = ∑ i with fold i = k, ∑ l, ∑ j with fold j = l,
        (if fold i = fold j then 0 else avg (fun s => sg (s i) * sg (s j) * (g i s * g' j s))) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_fiberwise univ fold]
    _ = ∑ l, ∑ i with fold i = k, ∑ j with fold j = l,
        (if fold i = fold j then 0 else avg (fun s => sg (s i) * sg (s j) * (g i s * g' j s))) :=
        sum_comm
    _ = _ := by
        refine sum_congr rfl fun l _ => ?_
        split_ifs with hkl
        · refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
          rw [ite_eq_left (((mem_filter.1 hi).2).trans (hkl.trans ((mem_filter.1 hj).2).symm))]
        · have e : ∀ s, block fold g k s * block fold g' l s = ∑ i with fold i = k,
              ∑ j with fold j = l, sg (s i) * sg (s j) * (g i s * g' j s) := by
            intro s; unfold block; rw [sum_mul_sum]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
          simp_rw [e]
          rw [avg_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [avg_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [ite_eq_right]
          rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
          exact hkl

/-- **stability of the cross-fold part** (Cauchy–Schwarz over folds) -/
lemma abs_cross_le {fold : ι → κ} {g g' : ι → (ι → Bool) → ℝ} (h : FoldBlind fold g)
    (h' : FoldBlind fold g') :
    |cross fold g g'| ≤ Fintype.card κ *
      (√(∑ i, avg fun s => g i s ^ 2) * √(∑ i, avg fun s => g' i s ^ 2)) := by
  rw [cross_eq_blocks]
  set a : κ → ℝ := fun k => √(avg fun s => block fold g k s ^ 2) with ha
  set a' : κ → ℝ := fun k => √(avg fun s => block fold g' k s ^ 2) with ha'
  have hsum : ∀ (g : ι → (ι → Bool) → ℝ), FoldBlind fold g →
      ∑ k, √(avg fun s => block fold g k s ^ 2) ≤
        √(Fintype.card κ) * √(∑ i, avg fun s => g i s ^ 2) := by
    intro g hg
    have := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : κ => (1:ℝ))
      (fun k => √(avg fun s => block fold g k s ^ 2))
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    rw [← sum_fiberwise univ fold]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.sq_sqrt (avg_nonneg fun s => sq_nonneg _), avg_block_sq hg]
  calc _ ≤ ∑ k, ∑ l, a k * a' l := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
        split_ifs
        · rw [abs_zero]; positivity
        · exact abs_avg_mul_le _ _
    _ = (∑ k, a k) * ∑ l, a' l := by rw [sum_mul_sum]
    _ ≤ (√(Fintype.card κ) * √(∑ i, avg fun s => g i s ^ 2)) *
        (√(Fintype.card κ) * √(∑ i, avg fun s => g' i s ^ 2)) := by
        gcongr
        · exact hsum g h
        · exact hsum g' h'
    _ = (√(Fintype.card κ) * √(Fintype.card κ)) *
        (√(∑ i, avg fun s => g i s ^ 2) * √(∑ i, avg fun s => g' i s ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

/-- the second moment of the signed sum -/
lemma avg_total_sq {fold : ι → κ} {g : ι → (ι → Bool) → ℝ} (h : FoldBlind fold g) :
    avg (fun s => (∑ i, sg (s i) * g i s) ^ 2) =
      ∑ i, avg (fun s => g i s ^ 2) + cross fold g g := by
  have e : ∀ s, (∑ i, sg (s i) * g i s) ^ 2 = ∑ i, ∑ j,
      (sg (s i) * g i s) * (sg (s j) * g j s) := by
    intro s; rw [sq, sum_mul_sum]
  simp_rw [e]
  rw [avg_sum]
  unfold cross
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j =>
    if fold i = fold j then 0 else avg (fun s => sg (s i) * sg (s j) * (g i s * g j s))) (mem_univ i)]
  simp only [ite_true, zero_add]
  congr 1
  · congr 1; funext s
    calc _ = (sg (s i) * sg (s i)) * g i s ^ 2 := by ring
      _ = _ := by rw [sg_mul_self, one_mul]
  · refine sum_congr rfl fun j hj => ?_
    split_ifs with hf
    · exact avg_within h h (mem_erase.1 hj).1.symm hf
    · congr 1; funext s; ring

lemma cross_sub_cross {fold : ι → κ} (g p : ι → (ι → Bool) → ℝ) :
    cross fold g g - cross fold p p =
      cross fold (fun i s => g i s - p i s) g + cross fold p (fun i s => g i s - p i s) := by
  unfold cross
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rw [← avg_sub, ← avg_add]
    congr 1; funext s; ring

end NoSignal
