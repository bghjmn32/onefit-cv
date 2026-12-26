import PolyPrice.Defs
/-! # Total variation between two families of Gaussian linear forms -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Matrix

namespace PolyPrice
open PriceOfTable NetPrice CVNet

variable {ι ι₀ l : Type*} [Fintype ι] [Fintype ι₀] [Fintype l] [DecidableEq l]

/-- Squared distance between the Gram matrices of two families of linear forms. -/
noncomputable def gramD (u : l → ι → ℝ) (u₀ : l → ι₀ → ℝ) : ℝ :=
  ∑ a, ∑ a', (dot (u a) (u a') - dot (u₀ a) (u₀ a')) ^ 2

omit [DecidableEq l] in
lemma gramD_nonneg (u : l → ι → ℝ) (u₀ : l → ι₀ → ℝ) : 0 ≤ gramD u u₀ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq l] in
lemma sum_sq_eq_trace (M : Matrix l l ℝ) : ∑ a, ∑ a', M a a' ^ 2 = Matrix.trace (M * Mᵀ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma sum_sq_conj (U E : Matrix l l ℝ) (hU : U * Uᵀ = 1) :
    ∑ a, ∑ a', (Uᵀ * E * U) a a' ^ 2 = ∑ a, ∑ a', E a a' ^ 2 := by
  rw [sum_sq_eq_trace, sum_sq_eq_trace]
  have : (Uᵀ * E * U) * (Uᵀ * E * U)ᵀ = Uᵀ * (E * Eᵀ) * U := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Uᵀ * E * U * (Uᵀ * (Eᵀ * U)) = Uᵀ * E * (U * Uᵀ) * (Eᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

omit [DecidableEq l] in
lemma dot_col {κ : Type*} [Fintype κ] (u : l → κ → ℝ) (U : Matrix l l ℝ) (j j' : l) :
    dot (fun i => ∑ a, U a j * u a i) (fun i => ∑ a, U a j' * u a i) = (Uᵀ * gram u * U) j j' := by
  rw [dot_comb, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

theorem tvLe_gramC (u : l → ι → ℝ) (u₀ : l → ι₀ → ℝ) {w : ℝ} (hw : 0 < w)
    (h : ∀ c : l → ℝ, w * ∑ a, c a ^ 2 ≤ dot (fun i => ∑ a, c a * u₀ a i) (fun i => ∑ a, c a * u₀ a i)) :
    TVLe ((gs ι).map fun x a => dot (u a) x) ((gs ι₀).map fun x a => dot (u₀ a) x)
      (√(2 * (w⁻¹ ^ 2 * gramD u u₀))) := by
  set Γ := gram u with hΓ
  set Γ₀ := gram u₀ with hΓ₀
  have hH : Γ₀.IsHermitian := gram_herm u₀
  set U : Matrix l l ℝ := (hH.eigenvectorUnitary : Matrix l l ℝ) with hU
  set lam : l → ℝ := hH.eigenvalues with hlam
  have hUU : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hdiag : Uᵀ * Γ₀ * U = Matrix.diagonal lam := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hlw : ∀ j, w ≤ lam j := by
    intro j
    have h1 := h fun a => U a j
    rw [dot_col u₀ U j j, ← hΓ₀, hdiag, Matrix.diagonal_apply_eq] at h1
    have h2 : ∑ a, U a j ^ 2 = 1 := by
      have := congrFun (congrFun hUU' j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      rw [← this]
      exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply, sq]
    rwa [h2, mul_one] at h1
  have hl0 : ∀ j, 0 < lam j := fun j => hw.trans_le (hlw j)
  have hs0 : ∀ j, 0 < √(lam j) := fun j => Real.sqrt_pos.2 (hl0 j)
  set v : l → ι → ℝ := fun j i => (√(lam j))⁻¹ * ∑ a, U a j * u a i with hv
  have hvv : ∀ j j', dot (v j) (v j') - (if j = j' then 1 else 0)
      = (√(lam j))⁻¹ * (√(lam j'))⁻¹ * (Uᵀ * (Γ - Γ₀) * U) j j' := by
    intro j j'
    rw [hv]
    simp only
    rw [dot_smul_left, dot_smul_right, dot_col u U j j', ← hΓ, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hdiag,
      Matrix.diagonal_apply]
    by_cases hj : j = j'
    · subst hj
      have := (hs0 j).ne'
      have h3 : (√(lam j))⁻¹ * (√(lam j))⁻¹ * lam j = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (hl0 j).le, inv_mul_cancel₀ (hl0 j).ne']
      simp only [ite_true]
      linear_combination h3
    · simp only [hj, ite_false]; ring
  have h1 := tvLe_gram v
  set R : l → l → ℝ := fun a j => U a j * √(lam j) with hR
  have mR : Measurable (fun (x : l → ℝ) a => dot (R a) x) := Measurable.of_eval fun a => measurable_dot _
  have mv : Measurable (fun (y : ι → ℝ) j => dot (v j) y) := Measurable.of_eval fun j => measurable_dot _
  have h2 := h1.map mR
  have e1 : ((gs ι).map (fun y j => dot (v j) y)).map (fun (x : l → ℝ) a => dot (R a) x)
      = (gs ι).map (fun y a => dot (u a) y) := by
    rw [Measure.map_map mR mv]
    congr 1; funext y a
    simp only [Function.comp]
    have : dot (R a) (fun j => dot (v j) y) = ∑ a', (U * Uᵀ) a a' * dot (u a') y := by
      have e : ∀ j, R a j * dot (v j) y = ∑ a', U a j * U a' j * dot (u a') y := by
        intro j
        rw [hv, hR]
        simp only
        rw [dot_smul_left, dot_sum_left]
        simp only [dot_smul_left]
        have : U a j * √(lam j) * ((√(lam j))⁻¹ * ∑ a', U a' j * dot (u a') y)
            = U a j * ∑ a', U a' j * dot (u a') y := by
          have := (hs0 j).ne'
          field_simp
        rw [this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ => by ring
      have e0 : dot (R a) (fun j => dot (v j) y) = ∑ j, R a j * dot (v j) y := rfl
      rw [e0]
      simp only [e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    rw [this, hUU]; simp [Matrix.one_apply]
  have e2 : (gs l).map (fun (x : l → ℝ) a => dot (R a) x) = (gs ι₀).map (fun y a => dot (u₀ a) y) := by
    refine map_dot_eq R u₀ fun a a' => ?_
    have h3 : Γ₀ = U * Matrix.diagonal lam * Uᵀ := by
      rw [← hdiag]
      calc Γ₀ = (U * Uᵀ) * Γ₀ * (U * Uᵀ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h4 : dot (u₀ a) (u₀ a') = Γ₀ a a' := rfl
    rw [h4, h3, Matrix.mul_apply]
    unfold NetPrice.dot
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, hR]
    simp only
    have := Real.mul_self_sqrt (hl0 j).le
    linear_combination (U a j * U a' j) * this
  rw [e1, e2] at h2
  refine h2.mono (Real.sqrt_le_sqrt ?_)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have h5 : gramErr v ≤ ∑ j, ∑ j', w⁻¹ ^ 2 * (Uᵀ * (Γ - Γ₀) * U) j j' ^ 2 := by
    unfold gramErr
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
    rw [hvv, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (hl0 j).le, Real.sq_sqrt (hl0 j').le]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (inv_anti₀ hw (hlw j)) (inv_anti₀ hw (hlw j')) (inv_nonneg.2 (hl0 j').le) (inv_nonneg.2 hw.le)
  refine h5.trans (le_of_eq ?_)
  simp only [← Finset.mul_sum]
  rw [sum_sq_conj U (Γ - Γ₀) hUU]
  rfl

end PolyPrice
