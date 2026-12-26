import EchoFit.CPsi
/-! # The mean of the odd function `gf` of a linear statistic is small

The signs of the coefficients are flipped one at a time. Each flip changes the mean by a third-order term, and after all
flips the mean has changed its sign. -/

open Finset

namespace EchoFit.BlkC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear statistic whose coefficients have the sign flipped on `A`. -/
noncomputable def flip (x : ι → ℝ) (t : ℝ) (A G : Finset ι) : ℝ := ∑ m, (if m ∈ A then -1 else 1) * x m * dev t G m

/-- The part of the statistic that does not contain the coordinate `l`. -/
noncomputable def rest (x : ι → ℝ) (t : ℝ) (l : ι) (A G : Finset ι) : ℝ :=
  ∑ m ∈ univ.erase l, (if m ∈ A then -1 else 1) * x m * dev t G m

theorem flip_eq (x : ι → ℝ) (t : ℝ) {l : ι} {A : Finset ι} (hl : l ∉ A) (G : Finset ι) :
    flip x t A G = rest x t l A G + x l * dev t G l := by
  unfold flip rest
  rw [← Finset.sum_erase_add univ _ (Finset.mem_univ l)]
  simp [hl]

theorem flip_insert_eq (x : ι → ℝ) (t : ℝ) (l : ι) (A G : Finset ι) :
    flip x t (insert l A) G = rest x t l A G - x l * dev t G l := by
  unfold flip rest
  rw [← Finset.sum_erase_add univ _ (Finset.mem_univ l), sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    simp [Finset.mem_insert, Finset.ne_of_mem_erase hm]
  · simp

theorem rest_insert (x : ι → ℝ) (t : ℝ) (l : ι) (A G : Finset ι) : rest x t l A (insert l G) = rest x t l A G :=
  Finset.sum_congr rfl fun m hm => by rw [dev_insert_ne t G (Finset.ne_of_mem_erase hm)]

theorem rest_erase (x : ι → ℝ) (t : ℝ) (l : ι) (A G : Finset ι) : rest x t l A (G.erase l) = rest x t l A G :=
  Finset.sum_congr rfl fun m hm => by rw [dev_erase_ne t G (Finset.ne_of_mem_erase hm)]

/-- Mean of `gf` of the statistic with the signs flipped on `A`. -/
noncomputable def meanFlip (x : ι → ℝ) (t τ : ℝ) (A : Finset ι) : ℝ :=
  Ex (fun _ : ι => t) (fun G => gf (flip x t A G / τ))

/-- One flip. -/
theorem meanFlip_step {t τ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hτ : 0 < τ) (x : ι → ℝ) {l : ι} {A : Finset ι} (hl : l ∉ A) :
    |meanFlip x t τ (insert l A) - meanFlip x t τ A| ≤ 36 * (t / τ ^ 3) * |x l| ^ 3 := by
  unfold meanFlip
  rw [abs_sub_comm, ← Ex_sub, Ex_split _ l]
  refine (abs_Ex_le (fun _ => h0) (fun _ => h1) _).trans ?_
  rw [← Ex_const (fun _ : ι => t) (36 * (t / τ ^ 3) * |x l| ^ 3)]
  refine Ex_mono (fun _ => h0) (fun _ => h1) fun G => ?_
  simp only [flip_eq x t hl, flip_insert_eq, rest_insert, rest_erase, dev_insert_self, dev_erase_self]
  set U := rest x t l A G
  have h2 := gf_third_scaled hτ U (x l * (1 - t))
  have h3 := gf_third_scaled hτ U (x l * -t)
  set w := qf (U / τ) ^ 3
  set D1 := gf ((U + x l * (1 - t)) / τ) - gf ((U - x l * (1 - t)) / τ)
  set D2 := gf ((U + x l * -t) / τ) - gf ((U - x l * -t) / τ)
  have h1t : 0 ≤ 1 - t := by linarith
  have e : t * D1 + (1 - t) * D2 = t * (D1 - 2 * (x l * (1 - t) / τ) * w) + (1 - t) * (D2 - 2 * (x l * -t / τ) * w) := by
    ring
  rw [abs_mul, abs_of_nonneg h1t, mul_pow] at h2
  rw [abs_mul, abs_neg, abs_of_nonneg h0, mul_pow] at h3
  have hB : 0 ≤ |x l| ^ 3 / τ ^ 3 := by positivity
  rw [e]
  calc _ ≤ t * |D1 - 2 * (x l * (1 - t) / τ) * w| + (1 - t) * |D2 - 2 * (x l * -t / τ) * w| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1t]
    _ ≤ t * (36 * (|x l| ^ 3 * (1 - t) ^ 3 / τ ^ 3)) + (1 - t) * (36 * (|x l| ^ 3 * t ^ 3 / τ ^ 3)) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 h0) (mul_le_mul_of_nonneg_left h3 h1t)
    _ = 36 * (|x l| ^ 3 / τ ^ 3) * (t * ((1 - t) * ((1 - t) ^ 2 + t ^ 2))) := by ring
    _ ≤ 36 * (|x l| ^ 3 / τ ^ 3) * (t * 1) := by
        have h4 : (1 - t) * ((1 - t) ^ 2 + t ^ 2) ≤ 1 := by
          have : (1 - t) ^ 2 + t ^ 2 ≤ 1 := by nlinarith
          have h5 : 0 ≤ (1 - t) ^ 2 + t ^ 2 := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h0) (by positivity)
    _ = _ := by ring

theorem meanFlip_diff {t τ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hτ : 0 < τ) (x : ι → ℝ) (A : Finset ι) :
    |meanFlip x t τ A - meanFlip x t τ ∅| ≤ ∑ l ∈ A, 36 * (t / τ ^ 3) * |x l| ^ 3 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert l A hl ih =>
    rw [Finset.sum_insert hl]
    calc _ = |(meanFlip x t τ (insert l A) - meanFlip x t τ A) + (meanFlip x t τ A - meanFlip x t τ ∅)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (meanFlip_step h0 h1 hτ x hl) ih)

theorem meanFlip_univ (x : ι → ℝ) (t τ : ℝ) : meanFlip x t τ univ = - meanFlip x t τ ∅ := by
  unfold meanFlip
  rw [← Ex_neg]
  refine Ex_congr fun G => ?_
  have : flip x t univ G = - flip x t ∅ G := by
    unfold flip
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by simp
  rw [this, neg_div, gf_neg]

/-- **The odd mean is small.** -/
theorem abs_Ex_gf_le {t τ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hτ : 0 < τ) (x : ι → ℝ) :
    |Ex (fun _ : ι => t) (fun G => gf ((∑ m, x m * dev t G m) / τ))| ≤ 18 * (t / τ ^ 3) * ∑ l, |x l| ^ 3 := by
  have h2 := meanFlip_diff h0 h1 hτ x univ
  rw [meanFlip_univ, ← Finset.mul_sum] at h2
  have e : meanFlip x t τ ∅ = Ex (fun _ : ι => t) (fun G => gf ((∑ m, x m * dev t G m) / τ)) := by
    unfold meanFlip flip; simp
  rw [e] at h2
  set M := Ex (fun _ : ι => t) (fun G => gf ((∑ m, x m * dev t G m) / τ))
  rw [show -M - M = -(2 * M) by ring, abs_neg, abs_mul, abs_two] at h2
  linarith

end EchoFit.BlkC
