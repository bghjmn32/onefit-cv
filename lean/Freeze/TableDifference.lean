import CVNet.AnyLearner.Main
import Freeze.Contractive
/-! # The two-way product sum of two tables that differ by a gradient times a displacement

`X` is a deletion table whose blocks have bounded operator norm, and `Y p q` is, up to a small remainder, the inner
product of a vector `g p` that depends on the row and a displacement `ξ k q` that depends on the fold of the row and on
the column. The displacements have total squared length `λ² / n` in each fold. Then `Q(X + Y)` and `Q(X)` differ by
`O(1 / n)`: the cross term pairs an operator with bounded norm with a table that factors through the displacements. The
vectors may lie in any real inner product space; its dimension does not enter. -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze

section Vector
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bound for the operator norm of a real matrix is also a bound for its action on tuples of vectors. -/
theorem sum_norm_sq_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : κ → ι → ℝ) {α : ℝ}
    (hM : ∀ c : ι → ℝ, ∑ j, (∑ i, c i * M j i) ^ 2 ≤ α ^ 2 * ∑ i, c i ^ 2) (g : ι → H) :
    ∑ j, ‖∑ i, M j i • g i‖ ^ 2 ≤ α ^ 2 * ∑ i, ‖g i‖ ^ 2 := by
  set V := Submodule.span ℝ (Set.range g) with hV
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  set e := stdOrthonormalBasis ℝ V with he
  set v : ι → V := fun i => ⟨g i, Submodule.subset_span (Set.mem_range_self i)⟩ with hv
  have h1 : ∀ u : V, ‖u‖ ^ 2 = ∑ a, ⟪e a, u⟫ ^ 2 := by
    intro u
    rw [← e.sum_sq_norm_inner_right u]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
  have h2 : ∀ j, ‖∑ i, M j i • g i‖ ^ 2 = ∑ a, (∑ i, ⟪e a, v i⟫ * M j i) ^ 2 := by
    intro j
    have h3 : ∑ i, M j i • g i = ((∑ i, M j i • v i : V) : H) := by simp [hv]
    rw [h3]
    refine (show _ = ‖∑ i, M j i • v i‖ ^ 2 from rfl).trans ?_
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, mul_comm]
  have h4 : ∀ i, ‖g i‖ ^ 2 = ∑ a, ⟪e a, v i⟫ ^ 2 := fun i => by rw [← h1]; rfl
  simp only [h2, h4]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset ι)), Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hM fun i => ⟪e a, v i⟫

end Vector

section Table
variable {K b : ℕ}

/-- For each fold, the table restricted to rows in the fold and columns outside it has operator norm at most `α`. -/
def RowBound (X : Pt K b → Pt K b → ℝ) (α : ℝ) : Prop :=
  ∀ (k : Fin K) (c : Pt K b → ℝ),
    ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * X (k, i) r) ^ 2
      ≤ α ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2

/-- Centring inside the folds at most doubles the bound. -/
theorem RowBound.center {X : Pt K b → Pt K b → ℝ} {α : ℝ} (hb : 2 ≤ b) (h : RowBound X α) :
    RowBound (center X) (2 * α) := by
  intro k c
  set w : Fin b → ℝ := fun i => ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * X (k, i) r with hw
  have e : ∀ i, ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * CVNet.center X (k, i) r
      = w i - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), w u) / ((b : ℝ) - 1) := by
    intro i
    simp only [hw, CVNet.center]
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; ring
  simp only [e]
  refine (center_col_sq_le hb w).trans ?_
  have := h k c
  calc 4 * ∑ i, w i ^ 2 ≤ 4 * (α ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by ring

/-- Each row has squared length at most `α²`. -/
theorem RowBound.row_sq_le {X : Pt K b → Pt K b → ℝ} {α : ℝ} (h : RowBound X α) (p : Pt K b) :
    ∑ q : Pt K b, (if q.1 = p.1 then 0 else X p q ^ 2) ≤ α ^ 2 := by
  have h1 := h p.1 (fun r => X p r)
  set s := ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1), X p r ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : s ^ 2 ≤ α ^ 2 * s := by
    refine le_trans ?_ h1
    have h3 : (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1), X p r * X (p.1, p.2) r) ^ 2 = s ^ 2 := by
      rw [hs]; congr 1; exact Finset.sum_congr rfl fun r _ => (sq _).symm
    rw [← h3]
    exact Finset.single_le_sum (f := fun i : Fin b => (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1),
      X p r * X (p.1, i) r) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ p.2)
  have e : ∑ q : Pt K b, (if q.1 = p.1 then 0 else X p q ^ 2) = s := by
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1 = p.1 <;> simp [hq]
  rw [e]
  rcases hs0.eq_or_lt with h4 | h4
  · rw [← h4]; exact sq_nonneg _
  · rw [sq s] at h2; exact le_of_mul_le_mul_right h2 h4

/-- The block with rows in fold `l` and columns in another fold `k`. -/
theorem RowBound.block {X : Pt K b → Pt K b → ℝ} {α : ℝ} (h : RowBound X α) {k l : Fin K} (hkl : l ≠ k) (c : Fin b → ℝ) :
    ∑ j : Fin b, (∑ i : Fin b, c i * X (l, j) (k, i)) ^ 2 ≤ α ^ 2 * ∑ i : Fin b, c i ^ 2 := by
  have h1 := h l (fun r => if r.1 = k then c r.2 else 0)
  have e : ∀ F : Pt K b → ℝ, (∀ r, r.1 ≠ k → F r = 0) →
      ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ l), F r = ∑ i : Fin b, F (k, i) := by
    intro F hF
    rw [Finset.sum_filter, Fintype.sum_prod_type (γ := ℝ) (α₁ := Fin K) (α₂ := Fin b),
      Finset.sum_eq_single k (fun m _ hm => Finset.sum_eq_zero fun i _ => ?_) (fun hk => absurd (mem_univ k) hk)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (show (k, i).1 ≠ l from fun e => hkl e.symm)]
    · rw [hF (m, i) hm, ite_self]
  have e1 : ∀ j : Fin b, ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ l), (if r.1 = k then c r.2 else 0) * X (l, j) r
      = ∑ i : Fin b, c i * X (l, j) (k, i) := by
    intro j
    rw [e _ fun r hr => by rw [ite_eq_right hr, zero_mul]]
    exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left (show ((k, i) : Pt K b).1 = k from rfl)]
  have e2 : ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ l), (if r.1 = k then c r.2 else 0) ^ 2 = ∑ i : Fin b, c i ^ 2 := by
    rw [e _ fun r hr => by rw [ite_eq_right hr]; norm_num]
    exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left (show ((k, i) : Pt K b).1 = k from rfl)]
  rw [e2] at h1
  simp only [e1] at h1
  exact h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pairing the columns of the table with the displacements of one fold. -/
theorem abs_pair_fold_le (hn : 0 < (K : ℝ) * b) {X : Pt K b → Pt K b → ℝ} {g : Pt K b → H} {ξ : Pt K b → H} {α γ L : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hX : RowBound X α) (hg : ∀ p, ‖g p‖ ≤ γ) (k : Fin K)
    (hξ : ∑ q : Pt K b, (if q.1 = k then 0 else ‖ξ q‖ ^ 2) ≤ L ^ 2 / ((K : ℝ) * b)) :
    |∑ q : Pt K b, if q.1 = k then 0 else ⟪∑ i : Fin b, X q (k, i) • g (k, i), ξ q⟫| ≤ α * γ * L := by
  have hne := hn.ne'
  set w : Pt K b → H := fun q => ∑ i : Fin b, X q (k, i) • g (k, i) with hw
  set a : Pt K b → ℝ := fun q => if q.1 = k then 0 else ‖w q‖ with ha
  set c : Pt K b → ℝ := fun q => if q.1 = k then 0 else ‖ξ q‖ with hc
  have h1 : |∑ q : Pt K b, if q.1 = k then 0 else ⟪w q, ξ q⟫| ≤ ∑ q, a q * c q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    by_cases h : q.1 = k
    · simp [ha, hc, h]
    · simp only [ha, hc, h, ite_false]; exact abs_real_inner_le_norm _ _
  refine h1.trans ?_
  have ha2 : ∑ q, a q ^ 2 ≤ ((K : ℝ) * b) * (α * γ) ^ 2 := by
    rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Fin K) (α₂ := Fin b)]
    have h2 : ∀ l ∈ (univ : Finset (Fin K)), ∑ j : Fin b, a (l, j) ^ 2 ≤ b * (α * γ) ^ 2 := by
      intro l _
      by_cases h : l = k
      · simp only [ha, h, ite_true]
        have : 0 ≤ (b : ℝ) * (α * γ) ^ 2 := by positivity
        simpa using this
      · simp only [ha, h, ite_false, hw]
        refine (sum_norm_sq_smul_le (fun j i => X (l, j) (k, i)) (hX.block h) fun i => g (k, i)).trans ?_
        have h3 : ∑ i : Fin b, ‖g (k, i)‖ ^ 2 ≤ b * γ ^ 2 := by
          refine (Finset.sum_le_card_nsmul _ _ (γ ^ 2) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hg _) 2).trans ?_
          simp
        calc α ^ 2 * ∑ i : Fin b, ‖g (k, i)‖ ^ 2 ≤ α ^ 2 * (b * γ ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = _ := by ring
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hc2 : ∑ q, c q ^ 2 ≤ L ^ 2 / ((K : ℝ) * b) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) hξ
    by_cases h : q.1 = k <;> simp [hc, h]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (Finset.sum_mul_sq_le_sq_mul_sq univ a c).trans ?_
  refine (mul_le_mul ha2 hc2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_div_assoc', mul_assoc, mul_div_cancel_left₀ _ hne]; ring

/-- **The two-way product sums of `X + Y` and of `X` are close.** -/
theorem abs_Qform_add_sub_le (hn : 0 < (K : ℝ) * b) {X Y : Pt K b → Pt K b → ℝ} {g : Pt K b → H}
    {ξ : Fin K → Pt K b → H} {α γ ρ L : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hX : RowBound X α) (hg : ∀ p, ‖g p‖ ≤ γ)
    (hY : ∀ p q : Pt K b, p.1 ≠ q.1 → |Y p q| ≤ γ * ‖ξ p.1 q‖)
    (hYg : ∀ p q : Pt K b, p.1 ≠ q.1 → |Y p q - ⟪g p, ξ p.1 q⟫| ≤ ρ / √((K : ℝ) * b) * ‖ξ p.1 q‖)
    (hξ : ∀ k, ∑ q : Pt K b, (if q.1 = k then 0 else ‖ξ k q‖ ^ 2) ≤ L ^ 2 / ((K : ℝ) * b)) :
    |Qform (fun p q => X p q + Y p q) - Qform X|
      ≤ (2 * K * (α * γ * L) + 2 * (ρ * α * L) + γ ^ 2 * L ^ 2) / ((K : ℝ) * b) := by
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  set n : ℝ := (K : ℝ) * b with hnd
  -- total squared length of the displacements, rows included
  have hΞ : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else ‖ξ p.1 q‖ ^ 2) ≤ L ^ 2 := by
    have h1 : ∀ p ∈ (univ : Finset (Pt K b)), ∑ q : Pt K b, (if p.1 = q.1 then 0 else ‖ξ p.1 q‖ ^ 2) ≤ L ^ 2 / n := by
      intro p _
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) (hξ p.1)
      simp only [eq_comm]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← hnd]
    field_simp
  -- squared entries of `X`, transposed
  have hXF : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X q p ^ 2) ≤ n * α ^ 2 := by
    rw [Finset.sum_comm]
    have h1 : ∀ q ∈ (univ : Finset (Pt K b)), ∑ p : Pt K b, (if p.1 = q.1 then 0 else X q p ^ 2) ≤ α ^ 2 := fun q _ =>
      hX.row_sq_le q
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  set M := ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X q p * ⟪g p, ξ p.1 q⟫) with hM
  set Rr := ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X q p * (Y p q - ⟪g p, ξ p.1 q⟫)) with hR
  set S := ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else Y p q * Y q p) with hS
  have split : Qform (fun p q => X p q + Y p q) - Qform X = (2 * (M + Rr) + S) / n := by
    have e1 : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X p q * Y q p)
        = ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X q p * Y p q) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp only [eq_comm]
    have e2 : M + Rr = ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X q p * Y p q) := by
      rw [hM, hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : p.1 = q.1
      · simp [h]
      · simp only [h, ite_false]; ring
    have e3 : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else (X p q + Y p q) * (X q p + Y q p))
        = ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X p q * X q p)
          + ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X p q * Y q p)
          + ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else X q p * Y p q) + S := by
      rw [hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : p.1 = q.1
      · simp [h]
      · simp only [h, ite_false]; ring
    unfold Qform
    rw [← sub_div]
    congr 1
    rw [e3, e1, ← e2]; ring
  have bM : |M| ≤ K * (α * γ * L) := by
    have e : M = ∑ k : Fin K, ∑ q : Pt K b, if q.1 = k then 0 else ⟪∑ i : Fin b, X q (k, i) • g (k, i), ξ k q⟫ := by
      rw [hM, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : q.1 = k
      · simp [h]
      · have h' : ¬ k = q.1 := fun e => h e.symm
        simp only [h, h', ite_false]
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      abs_pair_fold_le hn hα hγ hL hX hg k (hξ k)).trans (le_of_eq ?_))
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have bR : |Rr| ≤ ρ * α * L := by
    have h1 : |Rr| ≤ ρ / √n * ∑ s : Pt K b × Pt K b, (if s.1.1 = s.2.1 then 0 else |X s.2 s.1|)
        * (if s.1.1 = s.2.1 then 0 else ‖ξ s.1.1 s.2‖) := by
      rw [hR, Finset.mul_sum, Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      by_cases h : p.1 = q.1
      · simp [h]
      · simp only [h, ite_false]
        rw [abs_mul]
        calc |X q p| * |Y p q - ⟪g p, ξ p.1 q⟫| ≤ |X q p| * (ρ / √n * ‖ξ p.1 q‖) :=
              mul_le_mul_of_nonneg_left (hYg p q h) (abs_nonneg _)
          _ = _ := by ring
    have h2 : ∑ s : Pt K b × Pt K b, (if s.1.1 = s.2.1 then 0 else |X s.2 s.1|)
        * (if s.1.1 = s.2.1 then 0 else ‖ξ s.1.1 s.2‖) ≤ √n * α * L := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      refine (Finset.sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
      have h3 : ∑ s : Pt K b × Pt K b, (if s.1.1 = s.2.1 then 0 else |X s.2 s.1|) ^ 2 ≤ n * α ^ 2 := by
        refine le_trans (le_of_eq ?_) hXF
        rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h : p.1 = q.1 <;> simp [h]
      have h4 : ∑ s : Pt K b × Pt K b, (if s.1.1 = s.2.1 then 0 else ‖ξ s.1.1 s.2‖) ^ 2 ≤ L ^ 2 := by
        refine le_trans (le_of_eq ?_) hΞ
        rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h : p.1 = q.1 <;> simp [h]
      refine (mul_le_mul h3 h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, hs2]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    field_simp
  have bS : |S| ≤ γ ^ 2 * L ^ 2 := by
    have h1 : |S| ≤ ∑ p : Pt K b, ∑ q : Pt K b,
        ((if p.1 = q.1 then 0 else Y p q ^ 2) + (if p.1 = q.1 then 0 else Y q p ^ 2)) / 2 := by
      rw [hS]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      by_cases h : p.1 = q.1
      · simp [h]
      · simp only [h, ite_false]
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Y p q - Y q p), sq_nonneg (Y p q + Y q p)]
    have h2 : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else Y p q ^ 2) ≤ γ ^ 2 * L ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hΞ (sq_nonneg γ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases h : p.1 = q.1
      · simp [h]
      · simp only [h, ite_false]
        rw [← mul_pow, ← sq_abs (Y p q)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY p q h) 2
    have h3 : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else Y q p ^ 2)
        = ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else Y p q ^ 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp only [eq_comm]
    simp only [← Finset.sum_div, Finset.sum_add_distrib] at h1
    rw [h3] at h1
    linarith
  rw [split, abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h5 := abs_add_le (2 * (M + Rr)) S
  have h6 := abs_add_le M Rr
  rw [abs_mul, abs_two] at h5
  linarith

end Table

end Freeze
