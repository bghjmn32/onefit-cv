import CVNet.Comb
/-! # The subtracted terms are the means -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem dsg_srcMean_fold_unbiased {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (k : Fin K) (w : Fin b → ℝ) :
    srcMean h (fun a : Fin K → Finset (Fin b) => (b : ℝ) / h * ∑ i ∈ a k, w i) = ∑ i, w i := by
  rw [dsg_srcMean_one hb k fun s => (b : ℝ) / h * ∑ i ∈ s, w i]
  exact dsg_fold_unbiased hh hb w

theorem dsg_srcMean_sum_srcPts {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (f : Pt K b → ℝ) :
    srcMean h (fun a => ∑ p ∈ srcPts a, f p) = (h : ℝ) / b * ∑ p, f p := by
  simp only [dsg_sum_srcPts]
  rw [dsg_srcMean_sum, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [dsg_srcMean_one hb k fun s => ∑ i ∈ s, f (k, i)]
  exact dsg_fold_sum hh hb fun i => f (k, i)

theorem dsg_src_unbiased {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (q : Pt K b → Pt K b → ℝ) :
    srcMean h (fun a => ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else q i j))
      = ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j := by
  have hsplit : ∀ a : Fin K → Finset (Fin b),
      ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else q i j)
        = ∑ k, ∑ l, ((b : ℝ) / h) ^ 2 * ∑ i ∈ a k, ∑ j ∈ a l, (if k = l then 0 else q (k, i) (l, j)) := by
    intro a
    rw [dsg_src_split]
    simp only [mul_sum]
  simp only [hsplit]
  rw [dsg_full_split, dsg_srcMean_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [dsg_srcMean_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp only [hkl, ite_true, sum_const_zero, mul_zero]
    exact dsg_srcMean_const hb 0
  · rw [dsg_srcMean_two hb hkl fun s t =>
      ((b : ℝ) / h) ^ 2 * ∑ i ∈ s, ∑ j ∈ t, (if k = l then 0 else q (k, i) (l, j))]
    exact dsg_pair_unbiased hh hb fun i j => if k = l then 0 else q (k, i) (l, j)

theorem dsg_sign_mean (A : Finset (Pt K b)) (M : Pt K b → Pt K b → ℝ) :
    signMean (fun e => ∑ i ∈ A, (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i))
      = ∑ i ∈ A, ∑ j ∈ A, M i j * M j i := by
  have h0 : signMean (fun e => (∑ i ∈ A, (∑ j ∈ A, sg (e j) * M i j) * (∑ j ∈ A, sg (e j) * M j i))
      - ∑ i ∈ A, ∑ j ∈ A, M i j * M j i) = 0 := by
    rw [dsg_signMean_congr (dsg_sign_expand A M), dsg_signMean_sum]
    refine sum_eq_zero fun p hp => ?_
    rw [dsg_signMean_mul_const, dsg_signMean_sg2 (mem_offDiag.1 hp).2.2, zero_mul]
  rw [dsg_signMean_sub, dsg_signMean_const] at h0
  linarith

end CVNet
