import Mathlib
import Stein.PilotLattice

/-! # Ridge regression in proportional dimension: an identity and second moments -/

open Matrix Finset MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace CVBasics.Ridge

section Deletion

variable {d : ℕ} {ι : Type*} [DecidableEq ι]

/-- The Gram matrix `G_T = λI + X_TᵀX_T/L`. The denominator is always `L`, also after deleting
rows and for an empty training set. -/
noncomputable def gram (lam L : ℝ) (x : ι → Fin d → ℝ) (T : Finset ι) : Matrix (Fin d) (Fin d) ℝ :=
  lam • (1 : Matrix (Fin d) (Fin d) ℝ) + L⁻¹ • ∑ a ∈ T, vecMulVec (x a) (x a)

/-- `M_T = G_T⁻¹`. -/
noncomputable def Mmat (lam L : ℝ) (x : ι → Fin d → ℝ) (T : Finset ι) : Matrix (Fin d) (Fin d) ℝ :=
  (gram lam L x T)⁻¹

/-- The right-hand side `X_Tᵀ y_T / L`. -/
noncomputable def rhs (L : ℝ) (x : ι → Fin d → ℝ) (y : ι → ℝ) (T : Finset ι) : Fin d → ℝ :=
  L⁻¹ • ∑ a ∈ T, y a • x a

/-- The ridge solution `ŵ(T) = M_T X_Tᵀ y_T / L`. -/
noncomputable def ridge (lam L : ℝ) (x : ι → Fin d → ℝ) (y : ι → ℝ) (T : Finset ι) : Fin d → ℝ :=
  Mmat lam L x T *ᵥ rhs L x y T

/-- The residual `y_i − x_iᵀ ŵ(T)`. -/
noncomputable def resid (lam L : ℝ) (x : ι → Fin d → ℝ) (y : ι → ℝ) (T : Finset ι) (i : ι) : ℝ :=
  y i - x i ⬝ᵥ ridge lam L x y T

variable {lam L : ℝ} {x : ι → Fin d → ℝ} {y : ι → ℝ}

lemma vecMulVec_self_mulVec (u w : Fin d → ℝ) : vecMulVec u u *ᵥ w = (u ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma dot_self_nonneg (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

omit [DecidableEq ι] in
lemma gram_mulVec (lam L : ℝ) (x : ι → Fin d → ℝ) (T : Finset ι) (v : Fin d → ℝ) :
    gram lam L x T *ᵥ v = lam • v + L⁻¹ • ∑ a ∈ T, (x a ⬝ᵥ v) • x a := by
  simp only [gram, add_mulVec, smul_mulVec, one_mulVec, sum_mulVec, vecMulVec_self_mulVec]

omit [DecidableEq ι] in
lemma dot_gram (lam L : ℝ) (x : ι → Fin d → ℝ) (T : Finset ι) (v : Fin d → ℝ) :
    v ⬝ᵥ (gram lam L x T *ᵥ v) = lam * (v ⬝ᵥ v) + L⁻¹ * ∑ a ∈ T, (x a ⬝ᵥ v) ^ 2 := by
  rw [gram_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sum, smul_eq_mul,
    smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v (x a)]
  ring

omit [DecidableEq ι] in
lemma gram_isUnit (hlam : 0 < lam) (hL : 0 < L) (T : Finset ι) : IsUnit (gram lam L x T) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : gram lam L x T *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hq := dot_gram lam L x T (v - w)
  rw [h0, dotProduct_zero] at hq
  have hs : 0 ≤ L⁻¹ * ∑ a ∈ T, (x a ⬝ᵥ (v - w)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hL.le) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hvv := dot_self_nonneg (v - w)
  have h00 : (v - w) ⬝ᵥ (v - w) = 0 := by nlinarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h00)

omit [DecidableEq ι] in
lemma gram_mul_M (hlam : 0 < lam) (hL : 0 < L) (T : Finset ι) :
    gram lam L x T * Mmat lam L x T = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_isUnit hlam hL T))

omit [DecidableEq ι] in
lemma M_mul_gram (hlam : 0 < lam) (hL : 0 < L) (T : Finset ι) :
    Mmat lam L x T * gram lam L x T = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_isUnit hlam hL T))

lemma gram_M_mulVec (hlam : 0 < lam) (hL : 0 < L) (T : Finset ι) (v : Fin d → ℝ) :
    gram lam L x T *ᵥ (Mmat lam L x T *ᵥ v) = v := by
  rw [mulVec_mulVec, gram_mul_M hlam hL, one_mulVec]

lemma M_gram_mulVec (hlam : 0 < lam) (hL : 0 < L) (T : Finset ι) (v : Fin d → ℝ) :
    Mmat lam L x T *ᵥ (gram lam L x T *ᵥ v) = v := by
  rw [mulVec_mulVec, M_mul_gram hlam hL, one_mulVec]

lemma gram_insert_mulVec {T : Finset ι} {j : ι} (hj : j ∉ T) (v : Fin d → ℝ) :
    gram lam L x (insert j T) *ᵥ v = gram lam L x T *ᵥ v + L⁻¹ • ((x j ⬝ᵥ v) • x j) := by
  rw [gram_mulVec, gram_mulVec, Finset.sum_insert hj, smul_add]
  abel

lemma rhs_insert {T : Finset ι} {j : ι} (hj : j ∉ T) :
    rhs L x y (insert j T) = rhs L x y T + L⁻¹ • (y j • x j) := by
  rw [rhs, rhs, Finset.sum_insert hj, smul_add]
  abel

theorem ridge_normal_eq (hlam : 0 < lam) (hL : 0 < L) (T : Finset ι) :
    gram lam L x T *ᵥ ridge lam L x y T = rhs L x y T ∧
      ∀ w, gram lam L x T *ᵥ w = rhs L x y T → w = ridge lam L x y T := by
  refine ⟨gram_M_mulVec hlam hL T _, fun w hw => ?_⟩
  rw [ridge, ← hw, M_gram_mulVec hlam hL]

theorem u_eq (hlam : 0 < lam) (hL : 0 < L) (β : Fin d → ℝ) (ε : ι → ℝ)
    (hy : ∀ a, y a = x a ⬝ᵥ β + ε a) (T : Finset ι) :
    β - ridge lam L x y T = Mmat lam L x T *ᵥ (lam • β - L⁻¹ • ∑ a ∈ T, ε a • x a) := by
  calc β - ridge lam L x y T
      = Mmat lam L x T *ᵥ (gram lam L x T *ᵥ β) - Mmat lam L x T *ᵥ rhs L x y T := by
        rw [ridge, M_gram_mulVec hlam hL]
    _ = Mmat lam L x T *ᵥ (gram lam L x T *ᵥ β - rhs L x y T) := (mulVec_sub _ _ _).symm
    _ = Mmat lam L x T *ᵥ (lam • β - L⁻¹ • ∑ a ∈ T, ε a • x a) := by
        congr 1
        rw [gram_mulVec, rhs]
        simp only [hy, add_smul, Finset.sum_add_distrib, smul_add]
        abel

theorem empty_case (hlam : 0 < lam) :
    Mmat lam L x ∅ = lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ ridge lam L x y ∅ = 0 := by
  have hg : gram lam L x (∅ : Finset ι) = lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [gram]
  refine ⟨?_, by simp [ridge, rhs]⟩
  rw [Mmat, hg]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]

theorem quadM_nonneg (hlam : 0 < lam) (hL : 0 < L) (T : Finset ι) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (Mmat lam L x T *ᵥ v) := by
  have key : v ⬝ᵥ (Mmat lam L x T *ᵥ v) =
      (Mmat lam L x T *ᵥ v) ⬝ᵥ (gram lam L x T *ᵥ (Mmat lam L x T *ᵥ v)) := by
    rw [gram_M_mulVec hlam hL, dotProduct_comm]
  rw [key, dot_gram]
  exact add_nonneg (mul_nonneg hlam.le (dot_self_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hL.le) (Finset.sum_nonneg fun a _ => sq_nonneg _))

theorem ridge_insert_sub (hlam : 0 < lam) (hL : 0 < L) {T : Finset ι} {j : ι} (hj : j ∉ T) :
    ridge lam L x y (insert j T) - ridge lam L x y T =
      ((y j - x j ⬝ᵥ ridge lam L x y T) / (L * (1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L))) •
        (Mmat lam L x T *ᵥ x j) := by
  have hq : 0 ≤ x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) := quadM_nonneg hlam hL T (x j)
  have h1 : 0 < 1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L := by
    have := div_nonneg hq hL.le; linarith
  have hGm : gram lam L x T *ᵥ (Mmat lam L x T *ᵥ x j) = x j := gram_M_mulVec hlam hL T (x j)
  have hGw : gram lam L x T *ᵥ ridge lam L x y T = rhs L x y T := (ridge_normal_eq hlam hL T).1
  generalize hm : Mmat lam L x T *ᵥ x j = m at hq h1 hGm ⊢
  generalize hw : ridge lam L x y T = w at hGw ⊢
  generalize hc : (y j - x j ⬝ᵥ w) / (L * (1 + x j ⬝ᵥ m / L)) = c
  have hL0 : L ≠ 0 := hL.ne'
  have hLA : L * (1 + x j ⬝ᵥ m / L) = L + x j ⬝ᵥ m := by field_simp
  have hcm : c * (L + x j ⬝ᵥ m) = y j - x j ⬝ᵥ w := by
    rw [← hc, ← hLA]; exact div_mul_cancel₀ _ (mul_ne_zero hL0 h1.ne')
  have hLinv : L⁻¹ * L = 1 := inv_mul_cancel₀ hL0
  have key : c + L⁻¹ * (x j ⬝ᵥ w) + L⁻¹ * (c * (x j ⬝ᵥ m)) = L⁻¹ * y j := by
    linear_combination L⁻¹ * hcm - c * hLinv
  have hsol : gram lam L x (insert j T) *ᵥ (w + c • m) = rhs L x y (insert j T) := by
    rw [gram_insert_mulVec hj, mulVec_add, mulVec_smul, hGw, hGm, rhs_insert hj, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x j k) * key
  have := (ridge_normal_eq hlam hL (insert j T)).2 _ hsol
  rw [← this]
  abel

theorem ridge_insert_sub_full (hlam : 0 < lam) (hL : 0 < L) {T : Finset ι} {j : ι} (hj : j ∉ T) :
    1 - x j ⬝ᵥ (Mmat lam L x (insert j T) *ᵥ x j) / L =
        (1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L)⁻¹ ∧
      0 < 1 - x j ⬝ᵥ (Mmat lam L x (insert j T) *ᵥ x j) / L ∧
      ridge lam L x y (insert j T) - ridge lam L x y T =
        ((y j - x j ⬝ᵥ ridge lam L x y (insert j T)) /
            (L * (1 - x j ⬝ᵥ (Mmat lam L x (insert j T) *ᵥ x j) / L))) •
          (Mmat lam L x (insert j T) *ᵥ x j) := by
  have hsub := ridge_insert_sub (x := x) (y := y) hlam hL hj
  have hq : 0 ≤ x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) := quadM_nonneg hlam hL T (x j)
  have h1 : 0 < 1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L := by
    have := div_nonneg hq hL.le; linarith
  have hMS : Mmat lam L x (insert j T) *ᵥ x j =
      (1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L)⁻¹ • (Mmat lam L x T *ᵥ x j) := by
    have hG : gram lam L x (insert j T) *ᵥ (Mmat lam L x T *ᵥ x j) =
        (1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L) • x j := by
      rw [gram_insert_mulVec hj, gram_M_mulVec hlam hL]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have := congrArg (fun v => (1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L)⁻¹ •
      (Mmat lam L x (insert j T) *ᵥ v)) hG
    simp only [M_gram_mulVec hlam hL, mulVec_smul, smul_smul, inv_mul_cancel₀ h1.ne',
      one_smul] at this
    exact this.symm
  have hS : ridge lam L x y (insert j T) = ridge lam L x y T +
      ((y j - x j ⬝ᵥ ridge lam L x y T) / (L * (1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L))) •
        (Mmat lam L x T *ᵥ x j) := by
    rw [← hsub]; abel
  have ha : 1 - x j ⬝ᵥ (Mmat lam L x (insert j T) *ᵥ x j) / L =
      (1 + x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) / L)⁻¹ := by
    rw [hMS, dotProduct_smul, smul_eq_mul]
    generalize x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) = A at h1 hq ⊢
    have hL0 : L ≠ 0 := hL.ne'
    have h1' : 1 + A / L ≠ 0 := h1.ne'
    have hAL1 : L + A ≠ 0 := (by linarith : 0 < L + A).ne'
    have hAL2 : A + L ≠ 0 := (by linarith : 0 < A + L).ne'
    field_simp
    ring
  refine ⟨ha, by rw [ha]; exact inv_pos.mpr h1, ?_⟩
  rw [ha, hMS, hsub, hS, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_smul]
  congr 1
  generalize x j ⬝ᵥ (Mmat lam L x T *ᵥ x j) = A at h1 hq ⊢
  generalize x j ⬝ᵥ ridge lam L x y T = Bw
  have hL0 : L ≠ 0 := hL.ne'
  have h1' : 1 + A / L ≠ 0 := h1.ne'
  have hAL1 : L + A ≠ 0 := (by linarith : 0 < L + A).ne'
  have hAL2 : A + L ≠ 0 := (by linarith : 0 < A + L).ne'
  field_simp
  ring

theorem residual_identities (T : Finset ι) (i j : ι) :
    resid lam L x y T i - resid lam L x y (insert j T) i =
        x i ⬝ᵥ (ridge lam L x y (insert j T) - ridge lam L x y T) ∧
      2 * resid lam L x y (insert j T) i *
          (resid lam L x y (insert j T) i - resid lam L x y T i) =
        -2 * resid lam L x y (insert j T) i *
          (resid lam L x y T i - resid lam L x y (insert j T) i) ∧
      resid lam L x y (insert j T) i ^ 2 - resid lam L x y T i ^ 2 =
        2 * resid lam L x y (insert j T) i *
            (resid lam L x y (insert j T) i - resid lam L x y T i) -
          (resid lam L x y T i - resid lam L x y (insert j T) i) ^ 2 := by
  refine ⟨?_, by ring, by ring⟩
  simp only [resid, dotProduct_sub]
  ring

end Deletion

section Quad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `N(0, I)`: independent standard normal coordinates. -/
noncomputable def stdPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The quadratic form `zᵀBz = Σ_{ij} B_ij z_i z_j`. -/
def quad (B : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := ∑ i, ∑ j, B i j * z i * z j

instance isProbabilityMeasure_stdPi : IsProbabilityMeasure (stdPi ι) := by
  unfold stdPi; infer_instance

/-- The Kronecker symbol. -/
noncomputable def δ (a b : ι) : ℝ := if a = b then 1 else 0

lemma gauss_moments :
    ∫ x, x ^ 0 ∂(gaussianReal 0 1) = 1 ∧ ∫ x, x ^ 1 ∂(gaussianReal 0 1) = 0 ∧
      ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 ∧ ∫ x, x ^ 3 ∂(gaussianReal 0 1) = 0 ∧
      ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  obtain ⟨h2, h4⟩ := CVBasics.Lattice.gaussian_moment_two_four
  have hsym : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h3 : ∫ x, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
    have e1 : ∫ x, x ^ 3 ∂(gaussianReal 0 1) = ∫ x, (-x) ^ 3 ∂(gaussianReal 0 1) := by
      conv_lhs => rw [← hsym]
      exact integral_map measurable_neg.aemeasurable (by fun_prop)
    have e2 : ∫ x, (-x) ^ 3 ∂(gaussianReal 0 1) = -∫ x, x ^ 3 ∂(gaussianReal 0 1) := by
      rw [← integral_neg]; congr 1; funext x; ring
    linarith
  refine ⟨by simp, ?_, h2, h3, h4⟩
  simp

omit [DecidableEq ι] in
lemma integral_monomial (c : ι → ℕ) :
    ∫ z, ∏ m, z m ^ c m ∂(stdPi ι) = ∏ m, ∫ x, x ^ c m ∂(gaussianReal 0 1) :=
  integral_fintype_prod_eq_prod (fun m (x : ℝ) => x ^ c m)

omit [DecidableEq ι] in
lemma integrable_monomial (c : ι → ℕ) :
    Integrable (fun z : ι → ℝ => ∏ m, z m ^ c m) (stdPi ι) :=
  Integrable.fintype_prod (f := fun m (x : ℝ) => x ^ c m)
    fun m => CVBasics.Lattice.gaussian_integrable_pow (c m)

omit [DecidableEq ι] in
lemma prod_pow_ind [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    ∏ m, z m ^ (if m = i then 1 else 0) = z i := by
  simp [pow_ite]

lemma prod4 (z : ι → ℝ) (i j k l : ι) :
    z i * z j * z k * z l = ∏ m, z m ^ ((if m = i then 1 else 0) + (if m = j then 1 else 0) +
      (if m = k then 1 else 0) + (if m = l then 1 else 0)) := by
  simp only [pow_add, Finset.prod_mul_distrib, prod_pow_ind]

lemma prod2 (z : ι → ℝ) (i j : ι) :
    z i * z j = ∏ m, z m ^ ((if m = i then 1 else 0) + (if m = j then 1 else 0)) := by
  simp only [pow_add, Finset.prod_mul_distrib, prod_pow_ind]

lemma prod_mom4 (mom : ℕ → ℝ) (h0 : mom 0 = 1) (h1 : mom 1 = 0) (h2 : mom 2 = 1)
    (h3 : mom 3 = 0) (h4 : mom 4 = 3) (i j k l : ι) :
    ∏ m, mom ((if m = i then 1 else 0) + (if m = j then 1 else 0) + (if m = k then 1 else 0) +
      (if m = l then 1 else 0)) = δ i j * δ k l + δ i k * δ j l + δ i l * δ j k := by
  rw [← Finset.prod_subset (Finset.subset_univ {i, j, k, l}) (fun m _ hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, h0])]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    subst_vars <;> simp_all [δ, eq_comm, Finset.prod_insert]; norm_num

lemma prod_mom2 (mom : ℕ → ℝ) (h0 : mom 0 = 1) (h1 : mom 1 = 0) (h2 : mom 2 = 1) (i j : ι) :
    ∏ m, mom ((if m = i then 1 else 0) + (if m = j then 1 else 0)) = δ i j := by
  rw [← Finset.prod_subset (Finset.subset_univ {i, j}) (fun m _ hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2, h0])]
  by_cases hij : i = j <;> subst_vars <;> simp_all [δ, eq_comm, Finset.prod_insert]

lemma wick4 (i j k l : ι) :
    ∫ z, z i * z j * z k * z l ∂(stdPi ι) = δ i j * δ k l + δ i k * δ j l + δ i l * δ j k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := gauss_moments
  rw [show (fun z : ι → ℝ => z i * z j * z k * z l) = fun z => ∏ m, z m ^ ((if m = i then 1 else 0) +
      (if m = j then 1 else 0) + (if m = k then 1 else 0) + (if m = l then 1 else 0)) from
      funext fun z => prod4 z i j k l, integral_monomial]
  exact prod_mom4 (fun n => ∫ x, x ^ n ∂(gaussianReal 0 1)) h0 h1 h2 h3 h4 i j k l

lemma wick2 (i j : ι) : ∫ z, z i * z j ∂(stdPi ι) = δ i j := by
  obtain ⟨h0, h1, h2, -, -⟩ := gauss_moments
  rw [show (fun z : ι → ℝ => z i * z j) = fun z => ∏ m, z m ^ ((if m = i then 1 else 0) +
      (if m = j then 1 else 0)) from funext fun z => prod2 z i j, integral_monomial]
  exact prod_mom2 (fun n => ∫ x, x ^ n ∂(gaussianReal 0 1)) h0 h1 h2 i j

lemma integrable_quartic (i j k l : ι) :
    Integrable (fun z : ι → ℝ => z i * z j * z k * z l) (stdPi ι) := by
  rw [show (fun z : ι → ℝ => z i * z j * z k * z l) = fun z => ∏ m, z m ^ ((if m = i then 1 else 0) +
      (if m = j then 1 else 0) + (if m = k then 1 else 0) + (if m = l then 1 else 0)) from
      funext fun z => prod4 z i j k l]
  exact integrable_monomial _

lemma integrable_quadratic (i j : ι) : Integrable (fun z : ι → ℝ => z i * z j) (stdPi ι) := by
  rw [show (fun z : ι → ℝ => z i * z j) = fun z => ∏ m, z m ^ ((if m = i then 1 else 0) +
      (if m = j then 1 else 0)) from funext fun z => prod2 z i j]
  exact integrable_monomial _

lemma W_expand (i j k l : ι) :
    (fun z : ι → ℝ => (z i * z j - δ i j) * (z k * z l - δ k l)) =
      fun z => z i * z j * z k * z l - δ k l * (z i * z j) - δ i j * (z k * z l) + δ i j * δ k l := by
  funext z; ring

lemma integrable_W (i j k l : ι) :
    Integrable (fun z : ι → ℝ => (z i * z j - δ i j) * (z k * z l - δ k l)) (stdPi ι) := by
  rw [W_expand]
  exact (((integrable_quartic i j k l).sub ((integrable_quadratic i j).const_mul _)).sub
    ((integrable_quadratic k l).const_mul _)).add (integrable_const _)

lemma centered_pair (i j k l : ι) :
    ∫ z, (z i * z j - δ i j) * (z k * z l - δ k l) ∂(stdPi ι) = δ i k * δ j l + δ i l * δ j k := by
  have hA : Integrable (fun z : ι → ℝ => z i * z j * z k * z l - δ k l * (z i * z j)) (stdPi ι) :=
    (integrable_quartic i j k l).sub ((integrable_quadratic i j).const_mul _)
  have hB : Integrable (fun z : ι → ℝ =>
      z i * z j * z k * z l - δ k l * (z i * z j) - δ i j * (z k * z l)) (stdPi ι) :=
    hA.sub ((integrable_quadratic k l).const_mul _)
  rw [W_expand, integral_add hB (integrable_const _),
    integral_sub hA ((integrable_quadratic k l).const_mul _),
    integral_sub (integrable_quartic i j k l) ((integrable_quadratic i j).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, wick4, wick2, wick2]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

omit [DecidableEq ι] in
lemma integral_sum4 (F : ι → ι → ι → ι → (ι → ℝ) → ℝ)
    (hF : ∀ a b c e, Integrable (F a b c e) (stdPi ι)) :
    ∫ z, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e z ∂(stdPi ι) =
      ∑ a, ∑ b, ∑ c, ∑ e, ∫ z, F a b c e z ∂(stdPi ι) := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun e _ => hF a b c e]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
    integrable_finsetSum _ fun e _ => hF a b c e]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun e _ => hF a b c e]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun e _ => hF a b c e]

lemma delta_sum (B : Matrix ι ι ℝ) :
    ∑ i, ∑ k, ∑ j, ∑ l, B i j * B k l * (δ i k * δ j l + δ i l * δ j k) =
      ∑ i, ∑ j, B i j ^ 2 + ∑ i, ∑ j, B i j * B j i := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [δ, Ne.symm hk]) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [δ, Ne.symm hl]) (by simp)]
    simp [δ, sq]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [δ, Ne.symm hk]) (by simp)]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [δ, Ne.symm hl]) (by simp)]
    simp [δ]

theorem quad_centered_sq (B : Matrix ι ι ℝ) :
    ∫ z, (quad B z - B.trace) ^ 2 ∂(stdPi ι) = ∑ i, ∑ j, B i j ^ 2 + ∑ i, ∑ j, B i j * B j i := by
  have hW : ∀ z : ι → ℝ, quad B z - B.trace = ∑ i, ∑ j, B i j * (z i * z j - δ i j) := by
    intro z
    have hd : ∀ i, ∑ j, B i j * δ i j = B i i := fun i => by simp [δ]
    simp only [quad, Matrix.trace, Matrix.diag_apply, mul_sub, Finset.sum_sub_distrib, hd, mul_assoc]
  have hsq : ∀ z : ι → ℝ, (quad B z - B.trace) ^ 2 =
      ∑ i, ∑ k, ∑ j, ∑ l, B i j * B k l * ((z i * z j - δ i j) * (z k * z l - δ k l)) := by
    intro z
    rw [hW, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [hsq]
  rw [integral_sum4 (fun i k j l z => B i j * B k l * ((z i * z j - δ i j) * (z k * z l - δ k l)))
    (fun i k j l => (integrable_W i j k l).const_mul (B i j * B k l))]
  simp only [integral_const_mul, centered_pair]
  exact delta_sum B

theorem quad_centered_sq_le (B : Matrix ι ι ℝ) :
    ∫ z, (quad B z - B.trace) ^ 2 ∂(stdPi ι) ≤ 2 * ∑ i, ∑ j, B i j ^ 2 := by
  rw [quad_centered_sq]
  have h0 : 0 ≤ ∑ i, ∑ j, (B i j - B j i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc : ∑ i, ∑ j, B j i ^ 2 = ∑ i, ∑ j, B i j ^ 2 := Finset.sum_comm
  have hexp : ∑ i, ∑ j, (B i j - B j i) ^ 2 =
      ∑ i, ∑ j, B i j ^ 2 + ∑ i, ∑ j, B j i ^ 2 - 2 * ∑ i, ∑ j, B i j * B j i := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  linarith

theorem quad_scaled (B : Matrix ι ι ℝ) {κ γ L : ℝ} (hL : 0 < L)
    (hF : ∑ i, ∑ j, B i j ^ 2 ≤ (Fintype.card ι : ℝ) * κ ^ 2)
    (hd : (Fintype.card ι : ℝ) ≤ γ * L) :
    ∫ z, ((quad B z - B.trace) / L) ^ 2 ∂(stdPi ι) ≤ 2 * γ * κ ^ 2 / L := by
  have h := quad_centered_sq_le B
  have hfun : (fun z => ((quad B z - B.trace) / L) ^ 2) =
      fun z => (quad B z - B.trace) ^ 2 / L ^ 2 := by
    funext z; rw [div_pow]
  rw [hfun, integral_div, div_le_iff₀ (by positivity)]
  have hk : (Fintype.card ι : ℝ) * κ ^ 2 ≤ γ * L * κ ^ 2 :=
    mul_le_mul_of_nonneg_right hd (sq_nonneg κ)
  have hL0 : L ≠ 0 := hL.ne'
  calc ∫ z, (quad B z - B.trace) ^ 2 ∂(stdPi ι) ≤ 2 * ∑ i, ∑ j, B i j ^ 2 := h
    _ ≤ 2 * (γ * L * κ ^ 2) := by linarith
    _ = 2 * γ * κ ^ 2 / L * L ^ 2 := by field_simp

end Quad

end CVBasics.Ridge
