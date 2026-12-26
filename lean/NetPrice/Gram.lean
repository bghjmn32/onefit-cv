import NetPrice.Scale
/-! # Total variation of finitely many inner products with a Gaussian vector -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix

namespace NetPrice
open PriceOfTable

variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]

/-- Squared distance from the Gram matrix to the identity. -/
noncomputable def gramErr (u : m → ι → ℝ) : ℝ := ∑ l, ∑ l', (dot (u l) (u l') - if l = l' then 1 else 0) ^ 2

/-- Gram matrix. -/
def gram (u : m → ι → ℝ) : Matrix m m ℝ := Matrix.of fun l l' => dot (u l) (u l')

omit [Fintype m] [DecidableEq m] in
lemma gram_herm (u : m → ι → ℝ) : (gram u).IsHermitian := by
  ext l l'; simp [gram, dot_comm]

omit [DecidableEq m] in
lemma dot_comb (u : m → ι → ℝ) (a a' : m → ℝ) :
    dot (fun i => ∑ l, a l * u l i) (fun i => ∑ l, a' l * u l i) = ∑ l, ∑ l', a l * dot (u l) (u l') * a' l' := by
  rw [dot_sum_left]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dot_sum_right]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [dot_smul_left, dot_smul_right]; ring

theorem tvLe_gram (u : m → ι → ℝ) :
    TVLe ((gs ι).map (fun y l => dot (u l) y)) (gs m) (√(2 * gramErr u)) := by
  set Γ := gram u with hΓ
  have hH : Γ.IsHermitian := gram_herm u
  set U : Matrix m m ℝ := (hH.eigenvectorUnitary : Matrix m m ℝ) with hU
  set lam : m → ℝ := hH.eigenvalues with hlam
  have hUU : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hdiag : Uᵀ * Γ * U = Matrix.diagonal lam := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  set r : m → ι → ℝ := fun j i => ∑ l, U l j * u l i with hr
  have hrr : ∀ j j', dot (r j) (r j') = if j = j' then lam j else 0 := by
    intro j j'
    have h1 : dot (r j) (r j') = (Uᵀ * Γ * U) j j' := by
      rw [hr, dot_comb, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      rfl
    rw [h1, hdiag, Matrix.diagonal_apply]
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => by
    have := hrr j j; rw [ite_eq_left rfl] at this; rw [← this]; exact dot_self_nonneg _
  have hlaw : (gs ι).map (fun y j => dot (r j) y) = (gs m).map (fun z j => √(lam j) * z j) := by
    have h := map_dot_eq r (fun j i => if i = j then √(lam j) else 0) (fun j j' => by
      rw [hrr]
      by_cases hj : j = j'
      · subst hj; simp [dot, Real.mul_self_sqrt (hlam0 j)]
      · have hj' : ¬ j' = j := fun h => hj h.symm
        simp [dot, hj, hj'])
    rw [h]; congr 1; funext z j; simp [dot]
  have h1 := tvLe_scale (fun j => √(lam j)) fun j => Real.sqrt_nonneg _
  rw [← hlaw] at h1
  have mR : Measurable (fun (x : m → ℝ) l => dot (U l) x) := Measurable.of_eval fun l => measurable_dot _
  have mr : Measurable (fun (y : ι → ℝ) j => dot (r j) y) := Measurable.of_eval fun j => measurable_dot _
  have h2 := h1.map mR
  have e1 : ((gs ι).map (fun y j => dot (r j) y)).map (fun (x : m → ℝ) l => dot (U l) x)
      = (gs ι).map (fun y l => dot (u l) y) := by
    rw [Measure.map_map mR mr]
    congr 1; funext y l
    simp only [Function.comp]
    have : dot (U l) (fun j => dot (r j) y) = ∑ l', (U * Uᵀ) l l' * dot (u l') y := by
      simp only [hr, dot_sum_left, dot_smul_left]
      simp only [dot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hUU]; simp [Matrix.one_apply]
  have e2 : (gs m).map (fun (x : m → ℝ) l => dot (U l) x) = gs m := by
    have h := map_dot_eq (fun l => U l) (fun l i => if i = l then (1 : ℝ) else 0) (fun l l' => by
      have : dot (U l) (U l') = (U * Uᵀ) l l' := by simp [dot, Matrix.mul_apply]
      rw [this, hUU, Matrix.one_apply]
      by_cases hl : l = l'
      · subst hl; simp [dot]
      · have hl' : ¬ l' = l := fun h => hl h.symm
        simp [dot, hl, hl'])
    rw [h]
    have : (fun (x : m → ℝ) l => dot (fun i => if i = l then (1 : ℝ) else 0) x) = id := by
      funext x l; exact dot_single l x
    rw [this, Measure.map_id]
  rw [e1, e2] at h2
  refine h2.mono (Real.sqrt_le_sqrt (le_of_eq ?_))
  congr 1
  simp only [Real.sq_sqrt (hlam0 _)]
  have t1 : ∑ j, (lam j - 1) ^ 2 = Matrix.trace ((Matrix.diagonal lam - 1) * (Matrix.diagonal lam - 1)) := by
    have : Matrix.diagonal lam - 1 = Matrix.diagonal fun j => lam j - 1 := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [this, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun j _ => sq _
  have t2 : Matrix.diagonal lam - 1 = Uᵀ * (Γ - 1) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.mul_one, hUU']
  have t3 : (Uᵀ * (Γ - 1) * U) * (Uᵀ * (Γ - 1) * U) = Uᵀ * ((Γ - 1) * (Γ - 1)) * U := by
    calc (Uᵀ * (Γ - 1) * U) * (Uᵀ * (Γ - 1) * U) = Uᵀ * (Γ - 1) * (U * Uᵀ) * (Γ - 1) * U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [t1, t2, t3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gramErr]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  have h3 : ∀ a c, (Γ - 1) a c = dot (u a) (u c) - if a = c then 1 else 0 := by
    intro a c; simp [hΓ, gram, Matrix.one_apply]
  rw [h3, h3, dot_comm (u l') (u l), sq]
  simp only [eq_comm (a := l') (b := l)]

end NetPrice
