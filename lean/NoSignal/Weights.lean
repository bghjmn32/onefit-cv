import NoSignal.Defs

/-! # Sums over the normalized weights -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- squared weight that row `i` puts on fold `l` -/
noncomputable def share (fold : ι → κ) (w : ι → ι → ℝ) (i : ι) (l : κ) : ℝ :=
  ∑ m with fold m = l, w i m ^ 2

/-- correlation of the scores of `i` and `j` over the labels -/
noncomputable def corr (w : ι → ι → ℝ) (i j : ι) : ℝ := ∑ m, w i m * w j m

lemma corr_comm (w : ι → ι → ℝ) (i j : ι) : corr w i j = corr w j i := by
  unfold corr; exact sum_congr rfl fun m _ => mul_comm _ _

lemma share_nonneg (fold : ι → κ) (w : ι → ι → ℝ) (i : ι) (l : κ) : 0 ≤ share fold w i l :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_share (fold : ι → κ) (w : ι → ι → ℝ) (i j : ι) : w i j ^ 2 ≤ share fold w i (fold j) :=
  single_le_sum (f := fun m => w i m ^ 2) (fun _ _ => sq_nonneg _) (by simp)

/-- **share inequality**: points that train on each other cannot have scores that are too correlated -/
lemma share_le_one_sub_corr_sq {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0) (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) (i j : ι) :
    share fold w i (fold j) ≤ 1 - corr w i j ^ 2 := by
  have h1 : corr w i j = ∑ m with ¬ fold m = fold j, w i m * w j m := by
    unfold corr
    rw [← sum_filter_add_sum_filter_not univ (fun m => fold m = fold j)]
    rw [sum_eq_zero (s := {m | fold m = fold j}), zero_add]
    intro m hm
    rw [hw j m (by simpa using (mem_filter.1 hm).2.symm), mul_zero]
  have h2 : corr w i j ^ 2 ≤ (∑ m with ¬ fold m = fold j, w i m ^ 2) *
      ∑ m with ¬ fold m = fold j, w j m ^ 2 := by
    rw [h1]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ m with ¬ fold m = fold j, w j m ^ 2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans (hle j)
  have h4 : share fold w i (fold j) + ∑ m with ¬ fold m = fold j, w i m ^ 2 ≤ 1 := by
    unfold share
    rw [sum_filter_add_sum_filter_not]
    exact hle i
  have h5 : 0 ≤ ∑ m with ¬ fold m = fold j, w i m ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

lemma corr_sq_lt_one {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0) (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) {i j : ι}
    (h : w i j ≠ 0) : corr w i j ^ 2 < 1 := by
  have h1 := share_le_one_sub_corr_sq hw hle i j
  have h2 := sq_le_share fold w i j
  have h3 : 0 < w i j ^ 2 := by positivity
  linarith

/-- the share-normalized squared weights of a row sum to at most the number of folds -/
lemma sum_sq_div_share_le (fold : ι → κ) (w : ι → ι → ℝ) (i : ι) :
    ∑ j, w i j ^ 2 / share fold w i (fold j) ≤ Fintype.card κ := by
  rw [← sum_fiberwise univ fold]
  calc _ ≤ ∑ l : κ, (1 : ℝ) := by
        refine sum_le_sum fun l _ => ?_
        have : ∑ j with fold j = l, w i j ^ 2 / share fold w i (fold j) =
            share fold w i l / share fold w i l := by
          unfold share
          rw [sum_div]
          refine sum_congr rfl fun j hj => ?_
          rw [(mem_filter.1 hj).2]
        rw [this]
        exact div_self_le_one _
    _ = _ := by simp

lemma sq_div_le {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0) (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) (i j : ι) :
    w i j ^ 2 / (1 - corr w i j ^ 2) ≤ w i j ^ 2 / share fold w i (fold j) := by
  rcases eq_or_ne (w i j) 0 with h | h
  · simp [h]
  · have h1 := share_le_one_sub_corr_sq hw hle i j
    have h2 : 0 < share fold w i (fold j) :=
      lt_of_lt_of_le (by positivity) (sq_le_share fold w i j)
    exact div_le_div_of_nonneg_left (sq_nonneg _) h2 h1

/-- the reciprocal weights are summable against `1/(1-ρ²)`, with no condition on the correlations -/
lemma sum_abs_mul_div_le {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0) (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) :
    ∑ i, ∑ j, |w i j * w j i| / (1 - corr w i j ^ 2) ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) := by
  have key : ∀ i j, |w i j * w j i| / (1 - corr w i j ^ 2) ≤
      (w i j ^ 2 / share fold w i (fold j) + w j i ^ 2 / share fold w j (fold i)) / 2 := by
    intro i j
    have h1 := sq_div_le hw hle i j
    have h2 := sq_div_le hw hle j i
    rw [corr_comm w j i] at h2
    have h0 : 0 ≤ 1 - corr w i j ^ 2 :=
      (share_nonneg fold w i (fold j)).trans (share_le_one_sub_corr_sq hw hle i j)
    have h3 : |w i j * w j i| ≤ (w i j ^ 2 + w j i ^ 2) / 2 := by
      rw [abs_mul, ← sq_abs (w i j), ← sq_abs (w j i)]
      nlinarith [sq_nonneg (|w i j| - |w j i|)]
    calc _ ≤ ((w i j ^ 2 + w j i ^ 2) / 2) / (1 - corr w i j ^ 2) := by gcongr
      _ = (w i j ^ 2 / (1 - corr w i j ^ 2) + w j i ^ 2 / (1 - corr w i j ^ 2)) / 2 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ i, ∑ j, (w i j ^ 2 / share fold w i (fold j) +
        w j i ^ 2 / share fold w j (fold i)) / 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => key i j
    _ = ((∑ i, ∑ j, w i j ^ 2 / share fold w i (fold j)) +
        ∑ i, ∑ j, w j i ^ 2 / share fold w j (fold i)) / 2 := by
        simp_rw [← sum_div, sum_add_distrib]
    _ = ∑ i, ∑ j, w i j ^ 2 / share fold w i (fold j) := by
        rw [sum_comm (f := fun i j => w j i ^ 2 / share fold w j (fold i))]; ring
    _ ≤ ∑ i : ι, (Fintype.card κ : ℝ) := sum_le_sum fun i _ => sum_sq_div_share_le fold w i
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) := by simp

lemma sum_abs_mul_le {w : ι → ι → ℝ} (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) :
    ∑ i, ∑ j, |w i j * w j i| ≤ (Fintype.card ι : ℝ) := by
  calc _ ≤ ∑ i, ∑ j, (w i j ^ 2 + w j i ^ 2) / 2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [abs_mul, ← sq_abs (w i j), ← sq_abs (w j i)]
        nlinarith [sq_nonneg (|w i j| - |w j i|)]
    _ = ((∑ i, ∑ j, w i j ^ 2) + ∑ i, ∑ j, w j i ^ 2) / 2 := by
        simp_rw [← sum_div, sum_add_distrib]
    _ = ∑ i, ∑ j, w i j ^ 2 := by rw [sum_comm (f := fun i j => w j i ^ 2)]; ring
    _ ≤ ∑ i : ι, (1 : ℝ) := sum_le_sum fun i _ => hle i
    _ = _ := by simp

/-- weighted Cauchy–Schwarz over reciprocal pairs whose first index lies in `T`: the factor
`g i j` multiplies the reciprocal weight -/
lemma sum_div_sqrt_le {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0) (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1)
    (T : Finset (ι × ι)) (S : Finset ι) (hT : ∀ q ∈ T, q.1 ∈ S) (g : ι → ι → ℝ) :
    ∑ q ∈ T, |w q.1 q.2 * w q.2 q.1| * |g q.1 q.2| / √(1 - corr w q.1 q.2 ^ 2) ≤
      √(#S * Fintype.card κ) * √(∑ q ∈ T, (w q.2 q.1 * g q.1 q.2) ^ 2) := by
  have h1 : ∀ q : ι × ι, |w q.1 q.2 * w q.2 q.1| * |g q.1 q.2| / √(1 - corr w q.1 q.2 ^ 2) =
      (|w q.1 q.2| / √(1 - corr w q.1 q.2 ^ 2)) * |w q.2 q.1 * g q.1 q.2| := by
    intro q; rw [abs_mul, abs_mul]; ring
  simp_rw [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt T _ _).trans ?_
  have h2 : ∑ q ∈ T, (|w q.1 q.2| / √(1 - corr w q.1 q.2 ^ 2)) ^ 2 ≤ #S * Fintype.card κ := by
    calc _ ≤ ∑ q ∈ T, w q.1 q.2 ^ 2 / share fold w q.1 (fold q.2) := by
          refine sum_le_sum fun q _ => ?_
          have h0 : 0 ≤ 1 - corr w q.1 q.2 ^ 2 :=
            (share_nonneg fold w q.1 (fold q.2)).trans (share_le_one_sub_corr_sq hw hle q.1 q.2)
          rw [div_pow, sq_abs, Real.sq_sqrt h0]
          exact sq_div_le hw hle q.1 q.2
      _ ≤ ∑ q ∈ S ×ˢ (univ : Finset ι), w q.1 q.2 ^ 2 / share fold w q.1 (fold q.2) := by
          refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => ?_
          · exact mem_product.2 ⟨hT q hq, mem_univ _⟩
          · exact div_nonneg (sq_nonneg _) (share_nonneg _ _ _ _)
      _ = ∑ i ∈ S, ∑ j, w i j ^ 2 / share fold w i (fold j) := by rw [sum_product]
      _ ≤ ∑ i ∈ S, (Fintype.card κ : ℝ) := sum_le_sum fun i _ => sum_sq_div_share_le fold w i
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h3 : ∑ q ∈ T, |w q.2 q.1 * g q.1 q.2| ^ 2 = ∑ q ∈ T, (w q.2 q.1 * g q.1 q.2) ^ 2 :=
    sum_congr rfl fun q _ => sq_abs _
  rw [h3]
  gcongr

/-- pairs with a bad first index contribute little to `A` -/
lemma sum_bad_le {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0) (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1)
    (T : Finset (ι × ι)) (S : Finset ι) (hT : ∀ q ∈ T, q.1 ∈ S) :
    ∑ q ∈ T, |w q.1 q.2 * w q.2 q.1| / √(1 - corr w q.1 q.2 ^ 2) ≤
      √(#S * Fintype.card κ) * √(Fintype.card ι) := by
  have h := sum_div_sqrt_le hw hle T S hT (fun _ _ => 1)
  simp only [abs_one, mul_one] at h
  refine h.trans ?_
  gcongr
  calc ∑ q ∈ T, w q.2 q.1 ^ 2 ≤ ∑ q : ι × ι, w q.2 q.1 ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ∑ i, ∑ j, w j i ^ 2 := by rw [Fintype.sum_prod_type]
    _ = ∑ j, ∑ i, w j i ^ 2 := sum_comm
    _ ≤ ∑ j : ι, (1 : ℝ) := sum_le_sum fun j _ => hle j
    _ = _ := by simp

end NoSignal
