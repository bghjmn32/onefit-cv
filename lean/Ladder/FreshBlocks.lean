import PolyPrice.GramC
/-! # Linear forms in blocks

`blk φ (k, j)` is the linear form with coefficients `φ k j` on the `j`-th block of the noise and zero elsewhere: the prediction of model `k`
at the `j`-th fresh input, which has its own noise. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Ladder.Fresh
open PriceOfTable NetPrice PolyPrice

variable {ι σ τ τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype τ] [Fintype τ'] {q : ℕ}

/-- Coefficients `φ k j` on block `j`. -/
def blk (φ : ι → Fin q → τ → ℝ) (a : ι × Fin q) (n : Fin q × τ) : ℝ := if n.1 = a.2 then φ a.1 a.2 n.2 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma dot_blk (φ : ι → Fin q → τ → ℝ) (y : Fin q × τ → ℝ) (a : ι × Fin q) : dot (blk φ a) y = ∑ t, φ a.1 a.2 t * y (a.2, t) := by
  unfold NetPrice.dot blk
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a.2]
  · simp
  · intro i _ hi; simp [hi]
  · simp

omit [Fintype ι] [DecidableEq ι] in
lemma dot_blk_blk (φ : ι → Fin q → τ → ℝ) (a a' : ι × Fin q) :
    dot (blk φ a) (blk φ a') = if a.2 = a'.2 then ∑ t, φ a.1 a.2 t * φ a'.1 a.2 t else 0 := by
  rw [dot_blk]
  unfold blk
  by_cases h : a.2 = a'.2
  · simp only [h, ite_true]
  · simp [h]

omit [DecidableEq ι] in
lemma gramD_blk (φ : ι → Fin q → τ → ℝ) (ψ : ι → Fin q → τ' → ℝ) :
    gramD (blk φ) (blk ψ) = ∑ j, ∑ k, ∑ l, (∑ t, φ k j t * φ l j t - ∑ t, ψ k j t * ψ l j t) ^ 2 := by
  unfold gramD
  simp only [dot_blk_blk]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj; simp [Ne.symm hj]
  · simp

/-- The reference coefficients: `√w` times an independent coordinate of each model, plus a common part `B`. -/
noncomputable def refC (w : ℝ) (B : σ → ι → ℝ) (k : ι) (_ : Fin q) : ι ⊕ σ → ℝ := Sum.elim (fun i => if i = k then √w else 0) fun i => B i k

lemma refC_gram {w : ℝ} (hw : 0 ≤ w) (B : σ → ι → ℝ) (j : Fin q) (k l : ι) :
    ∑ t, refC w B k j t * refC w B l j t = (if k = l then w else 0) + ∑ i, B i k * B i l := by
  rw [Fintype.sum_sum_type]
  unfold refC
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [Finset.sum_eq_single k]
  · by_cases h : k = l
    · simp [h, Real.mul_self_sqrt hw]
    · simp [h]
  · intro i _ hi; simp [hi]
  · simp

lemma refC_lower {w : ℝ} (hw : 0 ≤ w) (B : σ → ι → ℝ) (c : ι × Fin q → ℝ) :
    w * ∑ a, c a ^ 2 ≤ dot (fun i => ∑ a, c a * blk (refC (q := q) w B) a i) (fun i => ∑ a, c a * blk (refC (q := q) w B) a i) := by
  have e : ∀ n : Fin q × (ι ⊕ σ), ∑ a, c a * blk (refC (q := q) w B) a n = ∑ k, c (k, n.1) * refC w B k n.1 n.2 := by
    intro n
    unfold blk
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single n.1]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  unfold NetPrice.dot
  simp only [e]
  have l1 : ∑ a : ι × Fin q, c a ^ 2 = ∑ j, ∑ k, c (k, j) ^ 2 := Fintype.sum_prod_type_right _
  rw [l1, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  have h1 : ∀ i : ι, (∑ k, c (k, j) * refC (q := q) w B k j (Sum.inl i)) * (∑ k, c (k, j) * refC (q := q) w B k j (Sum.inl i)) = w * c (i, j) ^ 2 := by
    intro i
    have h2 : ∑ k, c (k, j) * refC (q := q) w B k j (Sum.inl i) = c (i, j) * √w := by
      unfold refC
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    rw [h2, mul_mul_mul_comm, Real.mul_self_sqrt hw]; ring
  simp only [h1]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
end Ladder.Fresh
