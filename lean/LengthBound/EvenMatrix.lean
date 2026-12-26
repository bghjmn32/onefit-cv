import LengthBound.EvenAlgebra
import LengthBound.EvenClasses
import LengthBound.EvenEntries
import Mathlib.Analysis.Matrix.Order
/-! # From 2,200 dimensions to three

The covariance matrix of the 2,200 observations is `1 + r W + E Q F`, where `W` pairs the two observations of one row, `E` maps the 30 classes
to the observations, `F = Eᵀ / 20` and `Q` treats all folds alike (`evenCov_eq`). So the matrix is positive definite (`evenCov_posDef`), the
traces of the powers of `1 - S₁⁻¹ S₀` are a sum over 190 pairs, nine copies of one block of size three and one other block
(`evenCov_trace_pow`), and the quadratic form of `S₁⁻¹` at the covariances of the error is a quadratic form of size three
(`evenCov_quadratic`). -/

open Matrix
open scoped Kronecker

namespace LengthBound

/-- The covariance matrix of the 2,200 observations. -/
def evenCov (row : Fin 10 → Fin 20 → Fin 200) (r c₀ c₁ : ℝ) : Matrix Obs Obs ℝ
  | .inl (k, i), .inl (l, j) => if k = l then 1000 + (if i = j then 1 else 0) else c₀
  | .inl (k, i), .inr (l, j) => if k = l then (if i = row l j then r else 0) else if ∃ j', row k j' = i then 0 else c₁
  | .inr (l, j), .inl (k, i) => if k = l then (if i = row l j then r else 0) else if ∃ j', row k j' = i then 0 else c₁
  | .inr (k, i), .inr (l, j) => 1000 + (if (k, i) = (l, j) then 1 else 0)

/-- The common offset of the observations of one model. -/
def baseBlock : Matrix (Fin 3) (Fin 3) ℝ := !![180 * 1000, 60 * 1000, 0; 60 * 1000, 20 * 1000, 0; 0, 0, 20 * 1000]

/-- The pairing of the second and the third class. -/
def swapBlock : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]

lemma foldBlock_eq (r : ℝ) : foldBlock r = 1 + r • swapBlock + baseBlock := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [foldBlock, swapBlock, baseBlock]

lemma swapBlock_transpose : swapBlockᵀ = swapBlock := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapBlock]

lemma swapBlock_cube : swapBlock * swapBlock * swapBlock = swapBlock := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapBlock, Matrix.mul_apply, Fin.sum_univ_three]

lemma trace_swapBlock : swapBlock.trace = 0 ∧ (swapBlock * swapBlock).trace = 2 := by
  constructor
  · simp [swapBlock, Matrix.trace_fin_three]
  · simp [swapBlock, Matrix.trace_fin_three]; norm_num

section
variable {row : Fin 10 → Fin 20 → Fin 200}

lemma clsMat_mul_apply {κ : Type*} (M : Matrix (Fin 3 × Fin 10) κ ℝ) (x : Obs) (c : κ) :
    (clsMat row * M) x c = wt row x * M (cls row x) c := by
  simp [Matrix.mul_apply, clsMat]

lemma clsMat_conj_apply (M : Matrix (Fin 3 × Fin 10) (Fin 3 × Fin 10) ℝ) (x y : Obs) :
    (clsMat row * M * ((1 / 20 : ℝ) • (clsMat row)ᵀ)) x y = wt row x * M (cls row x) (cls row y) * wt row y / 20 := by
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_congr rfl fun m _ => by rw [clsMat_mul_apply M x m]]
  simp only [Matrix.transpose_apply, clsMat, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul]
  ring

lemma swapFold_apply (x y : Fin 3 × Fin 10) : foldMat swapBlock swapBlock x y = if x.2 = y.2 then swapBlock x.1 y.1 else 0 := by
  have h := foldMat_apply swapBlock 0 x y
  simpa using h

lemma swapFold_cube : foldMat swapBlock swapBlock * foldMat swapBlock swapBlock * foldMat swapBlock swapBlock = foldMat swapBlock swapBlock := by
  rw [foldMat_mul, foldMat_mul, swapBlock_cube]

lemma pairMat_mul_clsMat (hrow : ∀ k, Function.Injective (row k)) :
    pairMat row * clsMat row = clsMat row * foldMat swapBlock swapBlock := by
  ext x ⟨s, l⟩
  rw [clsMat_mul_apply, swapFold_apply]
  rcases x with ⟨k, i⟩ | ⟨k, j⟩
  · by_cases h : ∃ j, row k j = i
    · rw [cls_in h, wt_in h]
      obtain ⟨j, rfl⟩ := h
      rw [pairMat_mul_in hrow]
      fin_cases s <;> simp [clsMat, cls, wt, swapBlock]
    · rw [cls_out h, wt_out h, pairMat_mul_out _ h]
      fin_cases s <;> simp [swapBlock]
  · rw [pairMat_mul_new]
    have h : ∃ j', row k j' = row k j := ⟨j, rfl⟩
    have e : clsMat row (.inl (k, row k j)) (s, l) = if ((1 : Fin 3), k) = (s, l) then 1 else 0 := by
      simp only [clsMat, Matrix.of_apply, cls_in h, wt_in h]
    rw [e]
    fin_cases s <;> simp [cls, wt, swapBlock]

/-- What the class part of the covariance matrix adds up to, for each kind of pair of observations. -/
lemma clsCov_old_old (c₀ c₁ : ℝ) (k l : Fin 10) (i i' : Fin 200) :
    wt row (.inl (k, i)) * (if (cls row (.inl (k, i))).2 = (cls row (.inl (l, i'))).2
      then baseBlock (cls row (.inl (k, i))).1 (cls row (.inl (l, i'))).1
      else crossBlock c₀ c₁ (cls row (.inl (k, i))).1 (cls row (.inl (l, i'))).1) * wt row (.inl (l, i')) / 20 = if k = l then 1000 else c₀ := by
  by_cases h : ∃ j, row k j = i <;> by_cases h' : ∃ j, row l j = i'
  · rw [cls_in h, cls_in h', wt_in h, wt_in h']; dsimp only; split_ifs <;> simp [baseBlock, crossBlock]
  · rw [cls_in h, cls_out h', wt_in h, wt_out h']; dsimp only; split_ifs <;> simp [baseBlock, crossBlock] <;> ring
  · rw [cls_out h, cls_in h', wt_out h, wt_in h']; dsimp only; split_ifs <;> simp [baseBlock, crossBlock] <;> ring
  · rw [cls_out h, cls_out h', wt_out h, wt_out h']; dsimp only; split_ifs <;> simp [baseBlock, crossBlock] <;> ring

lemma clsCov_old_new (c₀ c₁ : ℝ) (k l : Fin 10) (i : Fin 200) (j : Fin 20) :
    wt row (.inl (k, i)) * (if (cls row (.inl (k, i))).2 = (cls row (.inr (l, j))).2
      then baseBlock (cls row (.inl (k, i))).1 (cls row (.inr (l, j))).1
      else crossBlock c₀ c₁ (cls row (.inl (k, i))).1 (cls row (.inr (l, j))).1) * wt row (.inr (l, j)) / 20
      = if k = l then 0 else if ∃ j', row k j' = i then 0 else c₁ := by
  by_cases h : ∃ j, row k j = i
  · rw [cls_in h, wt_in h, ite_eq_left h]; simp [cls, wt, baseBlock, crossBlock]
  · rw [cls_out h, wt_out h, ite_eq_right h]; simp only [cls, wt]
    by_cases hkl : k = l
    · subst hkl; simp [baseBlock]
    · simp [hkl, crossBlock]; ring

lemma clsCov_new_old (c₀ c₁ : ℝ) (k l : Fin 10) (i : Fin 200) (j : Fin 20) :
    wt row (.inr (l, j)) * (if (cls row (.inr (l, j))).2 = (cls row (.inl (k, i))).2
      then baseBlock (cls row (.inr (l, j))).1 (cls row (.inl (k, i))).1
      else crossBlock c₀ c₁ (cls row (.inr (l, j))).1 (cls row (.inl (k, i))).1) * wt row (.inl (k, i)) / 20
      = if k = l then 0 else if ∃ j', row k j' = i then 0 else c₁ := by
  rw [← clsCov_old_new c₀ c₁ k l i j, mul_right_comm, mul_comm (wt row (.inr (l, j))), mul_right_comm]
  have b : baseBlockᵀ = baseBlock := by ext i j; fin_cases i <;> fin_cases j <;> simp [baseBlock]
  have c : (crossBlock c₀ c₁)ᵀ = crossBlock c₀ c₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [crossBlock]
  congr 3
  rw [← Matrix.transpose_apply baseBlock, b, ← Matrix.transpose_apply (crossBlock c₀ c₁), c]
  exact if_congr eq_comm rfl rfl

lemma clsCov_new_new (c₀ c₁ : ℝ) (k l : Fin 10) (i j : Fin 20) :
    wt row (.inr (k, i)) * (if (cls row (.inr (k, i))).2 = (cls row (.inr (l, j))).2
      then baseBlock (cls row (.inr (k, i))).1 (cls row (.inr (l, j))).1
      else crossBlock c₀ c₁ (cls row (.inr (k, i))).1 (cls row (.inr (l, j))).1) * wt row (.inr (l, j)) / 20 = 1000 := by
  simp only [cls, wt]; split_ifs <;> simp [baseBlock, crossBlock]

/-- The covariance matrix as an identity, a pairing and a part that only depends on the classes. -/
lemma evenCov_eq (r c₀ c₁ : ℝ) : evenCov row r c₀ c₁ = 1 + r • pairMat row
    + clsMat row * foldMat (baseBlock - crossBlock c₀ c₁) (baseBlock + (9 : ℝ) • crossBlock c₀ c₁) * ((1 / 20 : ℝ) • (clsMat row)ᵀ) := by
  ext x y
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, clsMat_conj_apply, foldMat_apply, Matrix.one_apply, smul_eq_mul]
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ <;> rcases y with ⟨l, j⟩ | ⟨l, j⟩
  · rw [clsCov_old_old]
    simp only [evenCov, pairMat, Sum.inl.injEq, Prod.mk.injEq]
    split_ifs <;> simp_all
    ring
  · rw [clsCov_old_new]
    simp only [evenCov, pairMat, reduceCtorEq, ite_false]
    split_ifs <;> simp_all
  · rw [clsCov_new_old]
    simp only [evenCov, pairMat, reduceCtorEq, ite_false]
    split_ifs <;> simp_all
  · rw [clsCov_new_new]
    simp only [evenCov, pairMat, Sum.inr.injEq, mul_zero, add_zero]
    ring

end

/-! ### Positive definiteness -/

lemma one_add_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} (hW : W * W * W = W) (hWt : Wᵀ = W) :
    (1 + W).PosSemidef := by
  have h3 : W * (W * W) = W := by rw [← Matrix.mul_assoc, hW]
  have e : 1 + W = (1 - W * W)ᵀ * (1 - W * W) + (1 / 2 : ℝ) • ((W * W + W)ᵀ * (W * W + W)) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, hWt, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h3]
    module
  rw [e, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).add ((Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num))

lemma foldMat_posSemidef {u t : Matrix (Fin 3) (Fin 3) ℝ} (hu : u.PosSemidef) (ht : t.PosSemidef) : (foldMat u t).PosSemidef := by
  have hb : (Matrix.blockDiagonal fun _ : Fin 10 => u).PosSemidef := by
    have h := hu.kronecker (Matrix.PosSemidef.one (n := Fin 10) (R := ℝ))
    rwa [Matrix.kronecker_one] at h
  have h2 : ∀ z : Matrix (Fin 3) (Fin 3 × Fin 10) ℝ, ((1 / 10 : ℝ) • repᵀ) * (rep * z) = z := fun z => by
    rw [← Matrix.mul_assoc, repT_mul_rep, Matrix.one_mul]
  have e : foldMat u t = (1 - rep * ((1 / 10 : ℝ) • repᵀ)) * Matrix.blockDiagonal (fun _ : Fin 10 => u) * (1 - rep * ((1 / 10 : ℝ) • repᵀ))ᵀ
      + (1 / 10 : ℝ) • (rep * t * repᵀ) := by
    have h1 : ∀ z : Matrix (Fin 3) (Fin 3 × Fin 10) ℝ, Matrix.blockDiagonal (fun _ : Fin 10 => u) * (rep * z) = rep * (u * z) := fun z => by
      rw [← Matrix.mul_assoc, blockDiagonal_mul_rep, Matrix.mul_assoc]
    have h3 : ((1 / 10 : ℝ) • repᵀ) * Matrix.blockDiagonal (fun _ : Fin 10 => u) = u * ((1 / 10 : ℝ) • repᵀ) := by
      rw [Matrix.smul_mul, repT_mul_blockDiagonal, Matrix.mul_smul]
    have h4 : (1 - rep * ((1 / 10 : ℝ) • repᵀ))ᵀ = 1 - rep * ((1 / 10 : ℝ) • repᵀ) := by
      simp [Matrix.transpose_mul, Matrix.mul_smul]
    rw [h4]
    unfold foldMat
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1, h2, h3, Matrix.sub_mul]
    simp only [Matrix.mul_smul]
    module
  have a := hb.mul_mul_conjTranspose_same (1 - rep * ((1 / 10 : ℝ) • repᵀ))
  have b := ht.mul_mul_conjTranspose_same rep
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at a b
  rw [e]
  exact a.add (b.smul (by norm_num))

/-- The two blocks of size three are positive semidefinite after adding `κ ≥ 0.44` times the identity. -/
lemma blocks_posSemidef {κ c₀ c₁ : ℝ} (hκ : 0.44 ≤ κ) (hc0 : 0 ≤ c₀) (hc0' : c₀ ≤ 0.002) (hc1 : 0 ≤ c₁) (hc1' : c₁ ≤ 0.002) :
    (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (baseBlock - crossBlock c₀ c₁)).PosSemidef ∧
    (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (baseBlock + (9 : ℝ) • crossBlock c₀ c₁)).PosSemidef := by
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [baseBlock, crossBlock]
    · have e : star x ⬝ᵥ (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (baseBlock - crossBlock c₀ c₁)) *ᵥ x = (κ - 60 * c₁) * (x 0 ^ 2 + x 2 ^ 2)
          + κ * x 1 ^ 2 + 60 * c₁ * (x 0 - x 2) ^ 2 + 20 * (1000 - c₀) * (3 * x 0 + x 1) ^ 2 := by
        simp [baseBlock, crossBlock, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.one_apply]; ring
      rw [e]
      have h1 : 0 ≤ κ - 60 * c₁ := by linarith
      have h2 : 0 ≤ 1000 - c₀ := by linarith
      have h3 : 0 ≤ κ := by linarith
      positivity
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [baseBlock, crossBlock]
    · have e : star x ⬝ᵥ (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (baseBlock + (9 : ℝ) • crossBlock c₀ c₁)) *ᵥ x = (κ - 108 * c₁) * x 0 ^ 2
          + κ * x 1 ^ 2 + (κ + 200000 - 2700 * c₁) * x 2 ^ 2 + 108 * c₁ * (x 0 + 5 * x 2) ^ 2 + 20 * (1000 + 9 * c₀) * (3 * x 0 + x 1) ^ 2 := by
        simp [baseBlock, crossBlock, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.one_apply]; ring
      rw [e]
      have h1 : 0 ≤ κ - 108 * c₁ := by linarith
      have h2 : 0 ≤ κ + 200000 - 2700 * c₁ := by linarith
      have h3 : 0 ≤ κ := by linarith
      positivity

/-- The blocks of size three of the covariance matrix are positive definite, so they are invertible. -/
lemma foldBlock_posDef {r c₀ c₁ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 0.55) (hc0 : 0 ≤ c₀) (hc0' : c₀ ≤ 0.002) (hc1 : 0 ≤ c₁) (hc1' : c₁ ≤ 0.002) :
    (foldBlock r - crossBlock c₀ c₁).PosDef ∧ (foldBlock r + (9 : ℝ) • crossBlock c₀ c₁).PosDef := by
  obtain ⟨h1, h2⟩ := blocks_posSemidef (κ := 0.99 - r) (by linarith) hc0 hc0' hc1 hc1'
  have h3 := (one_add_posSemidef swapBlock_cube swapBlock_transpose).smul hr0
  have h4 : ((0.01 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  constructor
  · rw [show foldBlock r - crossBlock c₀ c₁ = (0.01 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + r • (1 + swapBlock)
      + ((0.99 - r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (baseBlock - crossBlock c₀ c₁)) by rw [foldBlock_eq]; module]
    exact (h4.add_posSemidef h3).add_posSemidef h1
  · rw [show foldBlock r + (9 : ℝ) • crossBlock c₀ c₁ = (0.01 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + r • (1 + swapBlock)
      + ((0.99 - r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (baseBlock + (9 : ℝ) • crossBlock c₀ c₁)) by rw [foldBlock_eq]; module]
    exact (h4.add_posSemidef h3).add_posSemidef h2

/-- **The covariance matrix of the 2,200 observations is positive definite.** -/
theorem evenCov_posDef (row : Fin 10 → Fin 20 → Fin 200) (hrow : ∀ k, Function.Injective (row k)) (r c₀ c₁ : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 0.55) (hc0 : 0 ≤ c₀) (hc0' : c₀ ≤ 0.002) (hc1 : 0 ≤ c₁) (hc1' : c₁ ≤ 0.002) :
    (evenCov row r c₀ c₁).PosDef := by
  obtain ⟨h1, h2⟩ := blocks_posSemidef (κ := 0.99 - r) (by linarith) hc0 hc0' hc1 hc1'
  have hQ := foldMat_posSemidef h1 h2
  rw [← foldMat_add, ← foldMat_smul, foldMat_one] at hQ
  set Q := foldMat (baseBlock - crossBlock c₀ c₁) (baseBlock + (9 : ℝ) • crossBlock c₀ c₁) with hQd
  have hFE := clsMat_gram hrow
  set E := clsMat row with hE
  have h2 : ∀ z : Matrix (Fin 3 × Fin 10) Obs ℝ, ((1 / 20 : ℝ) • Eᵀ) * (E * z) = z := fun z => by
    rw [← Matrix.mul_assoc, hFE, Matrix.one_mul]
  -- the projection on the orthogonal complement of the classes
  have hP : (1 - E * ((1 / 20 : ℝ) • Eᵀ)).PosSemidef := by
    have h4 : (1 - E * ((1 / 20 : ℝ) • Eᵀ))ᵀ = 1 - E * ((1 / 20 : ℝ) • Eᵀ) := by simp [Matrix.transpose_mul, Matrix.mul_smul]
    have h5 := Matrix.posSemidef_conjTranspose_mul_self (1 - E * ((1 / 20 : ℝ) • Eᵀ))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h4] at h5
    convert h5 using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h2]
    abel
  have e : evenCov row r c₀ c₁ = (0.01 : ℝ) • (1 : Matrix Obs Obs ℝ) + r • (1 + pairMat row) + (0.99 - r) • (1 - E * ((1 / 20 : ℝ) • Eᵀ))
      + (1 / 20 : ℝ) • (E * ((0.99 - r) • (1 : Matrix (Fin 3 × Fin 10) (Fin 3 × Fin 10) ℝ) + Q) * Eᴴ) := by
    rw [evenCov_eq, ← hQd, ← hE, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    module
  rw [e]
  exact ((((Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 0.01)).add_posSemidef
    ((one_add_posSemidef (pairMat_cube hrow) pairMat_transpose).smul hr0)).add_posSemidef (hP.smul (by linarith))).add_posSemidef
    ((hQ.mul_mul_conjTranspose_same E).smul (by norm_num)))

/-! ### Traces and the quadratic form -/

lemma trace_foldMat (u t : Matrix (Fin 3) (Fin 3) ℝ) : (foldMat u t).trace = 9 * u.trace + t.trace := by
  unfold foldMat
  rw [Matrix.trace_add, Matrix.trace_blockDiagonal, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, repT_mul_rep, Matrix.mul_one,
    Matrix.trace_sub]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma foldMat_pow (u t : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) : foldMat u t ^ n = foldMat (u ^ n) (t ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, foldMat_one]
  | succ n ih => rw [pow_succ, ih, foldMat_mul, ← pow_succ, ← pow_succ]

/-- The matrix `H = 1 - S₁⁻¹ S₀` is a pairing plus a part that only depends on the classes: `H = G + E (h - g) F`, where `G` and `g` are the
pairing on the observations and on the classes, and `h` treats all folds alike, with blocks `u` and `t`. -/
lemma evenCov_structure (row : Fin 10 → Fin 20 → Fin 200) (hrow : ∀ k, Function.Injective (row k)) (r₀ c₀ c₁ r₁ d₀ d₁ : ℝ)
    (hr0 : 0 ≤ r₁) (hr1 : r₁ ≤ 0.55) (hd0 : 0 ≤ d₀) (hd0' : d₀ ≤ 0.002) (hd1 : 0 ≤ d₁) (hd1' : d₁ ≤ 0.002)
    (H : Matrix Obs Obs ℝ) (hH : H = 1 - (evenCov row r₁ d₀ d₁)⁻¹ * evenCov row r₀ c₀ c₁)
    (t u : Matrix (Fin 3) (Fin 3) ℝ) (ht : t = 1 - (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ + (9 : ℝ) • crossBlock c₀ c₁))
    (hu : u = 1 - (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ - crossBlock c₀ c₁)) :
    H = pairPart (pairMat row) (1 - (1 + r₀) / (1 + r₁)) (1 - (1 - r₀) / (1 - r₁)) + clsMat row
      * (foldMat u t - pairPart (foldMat swapBlock swapBlock) (1 - (1 + r₀) / (1 + r₁)) (1 - (1 - r₀) / (1 - r₁)))
      * ((1 / 20 : ℝ) • (clsMat row)ᵀ) := by
  obtain ⟨hU, hT⟩ := foldBlock_posDef hr0 hr1 hd0 hd0' hd1 hd1'
  have iU := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU.isUnit)
  have iT := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT.isUnit)
  have iS := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (evenCov_posDef row hrow r₁ d₀ d₁ hr0 hr1 hd0 hd0' hd1 hd1').isUnit)
  have hWE := pairMat_mul_clsMat hrow
  have n1 : 1 + r₁ ≠ 0 := by linarith
  have n2 : 1 - r₁ ≠ 0 := by linarith
  -- the equation for the two blocks of size three
  have hh : (1 + r₁ • foldMat swapBlock swapBlock + foldMat (baseBlock - crossBlock d₀ d₁) (baseBlock + (9 : ℝ) • crossBlock d₀ d₁)) * foldMat u t
      = (r₁ - r₀) • foldMat swapBlock swapBlock + (foldMat (baseBlock - crossBlock d₀ d₁) (baseBlock + (9 : ℝ) • crossBlock d₀ d₁)
        - foldMat (baseBlock - crossBlock c₀ c₁) (baseBlock + (9 : ℝ) • crossBlock c₀ c₁)) := by
    rw [← foldMat_one, foldMat_smul, foldMat_add, foldMat_add, foldMat_mul, foldMat_smul, foldMat_sub, foldMat_add]
    congr 1
    · rw [show 1 + r₁ • swapBlock + (baseBlock - crossBlock d₀ d₁) = foldBlock r₁ - crossBlock d₀ d₁ by rw [foldBlock_eq]; abel, hu,
        Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, iU, Matrix.one_mul, foldBlock_eq, foldBlock_eq]
      module
    · rw [show 1 + r₁ • swapBlock + (baseBlock + (9 : ℝ) • crossBlock d₀ d₁) = foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁ by
          rw [foldBlock_eq]; abel, ht, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, iT, Matrix.one_mul, foldBlock_eq, foldBlock_eq]
      module
  -- so the matrix `H` has the same structure
  have sol := structured_solution (clsMat_gram hrow) hWE
    (transpose_pairPart_mul pairMat_transpose (by rw [foldMat_transpose, swapBlock_transpose]) hWE _ _)
    (one_add_mul_pairPart (r₀ := r₀) (pairMat_cube hrow) n1 n2) (one_add_mul_pairPart swapFold_cube n1 n2)
    (evenCov_eq r₀ c₀ c₁) (evenCov_eq r₁ d₀ d₁) hh
  have eH := hH.trans (show _ = (evenCov row r₁ d₀ d₁)⁻¹ * (evenCov row r₁ d₀ d₁ - evenCov row r₀ c₀ c₁) by rw [Matrix.mul_sub, iS])
  rwa [← sol, ← Matrix.mul_assoc, iS, Matrix.one_mul] at eH

/-- **The traces.** For the covariance matrices of two learners, the trace of every power of `1 - S₁⁻¹ S₀` is a sum over 190 pairs of
directions, nine copies of the standard block `u` and one trivial block `t`. -/
theorem evenCov_trace_pow (row : Fin 10 → Fin 20 → Fin 200) (hrow : ∀ k, Function.Injective (row k)) (r₀ c₀ c₁ r₁ d₀ d₁ : ℝ)
    (hr0 : 0 ≤ r₁) (hr1 : r₁ ≤ 0.55) (hd0 : 0 ≤ d₀) (hd0' : d₀ ≤ 0.002) (hd1 : 0 ≤ d₁) (hd1' : d₁ ≤ 0.002)
    (H : Matrix Obs Obs ℝ) (hH : H = 1 - (evenCov row r₁ d₀ d₁)⁻¹ * evenCov row r₀ c₀ c₁)
    (t u : Matrix (Fin 3) (Fin 3) ℝ) (ht : t = 1 - (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ + (9 : ℝ) • crossBlock c₀ c₁))
    (hu : u = 1 - (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ - crossBlock c₀ c₁)) (n : ℕ) (hn : 1 ≤ n) :
    (H ^ n).trace = 190 * ((1 - (1 + r₀) / (1 + r₁)) ^ n + (1 - (1 - r₀) / (1 - r₁)) ^ n) + 9 * (u ^ n).trace + (t ^ n).trace := by
  have tr := trace_pow_add (pairPart_mul (pairMat_mul_clsMat hrow) _ _) (clsMat_gram hrow)
    (evenCov_structure row hrow r₀ c₀ c₁ r₁ d₀ d₁ hr0 hr1 hd0 hd0' hd1 hd1' H hH t u ht hu) n
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pairPart_pow (pairMat_cube hrow), pairPart_pow swapFold_cube, trace_pairPart, trace_pairPart, trace_pairMat, trace_pairMat_sq hrow, foldMat_mul,
    trace_foldMat, trace_foldMat, trace_swapBlock.1, trace_swapBlock.2, foldMat_pow, trace_foldMat] at tr
  linarith

/-- **The quadratic form.** For a vector that is constant on the old observations and on the new ones, the quadratic form of the inverse
covariance matrix is a quadratic form of size three. -/
theorem evenCov_quadratic (row : Fin 10 → Fin 20 → Fin 200) (hrow : ∀ k, Function.Injective (row k)) (r₁ d₀ d₁ : ℝ)
    (hr0 : 0 ≤ r₁) (hr1 : r₁ ≤ 0.55) (hd0 : 0 ≤ d₀) (hd0' : d₀ ≤ 0.002) (hd1 : 0 ≤ d₁) (hd1' : d₁ ≤ 0.002) (e g : ℝ)
    (c : Obs → ℝ) (hc : c = Sum.elim (fun _ => e / √2000) (fun _ => g / √2000)) (w : Fin 3 → ℝ) (hw : w = ![3 * e, e, g]) :
    c ⬝ᵥ (evenCov row r₁ d₀ d₁)⁻¹ *ᵥ c = w ⬝ᵥ (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ *ᵥ w / 10 := by
  obtain ⟨-, hT⟩ := foldBlock_posDef hr0 hr1 hd0 hd0' hd1 hd1'
  have iT := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hT.isUnit)
  have iS := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (evenCov_posDef row hrow r₁ d₀ d₁ hr0 hr1 hd0 hd0' hd1 hd1').isUnit)
  -- the vector is a combination of the classes
  have hcE : c = (√2000)⁻¹ • ((clsMat row * rep) *ᵥ w) := by
    have h : ∀ x, ((clsMat row * rep) *ᵥ w) x = wt row x * w (cls row x).1 := fun x => by
      simp [Matrix.mulVec, dotProduct, clsMat_mul_apply, rep_apply]
    funext x
    rw [Pi.smul_apply, h, hc, hw, smul_eq_mul]
    rcases x with ⟨k, i⟩ | ⟨k, j⟩
    · by_cases h : ∃ j, row k j = i
      · rw [cls_in h, wt_in h]; simp [div_eq_mul_inv]; ring
      · rw [cls_out h, wt_out h]; simp [div_eq_mul_inv]; ring
    · simp [cls, wt, div_eq_mul_inv]; ring
  -- the matrix maps combinations of the classes to combinations of the classes
  have hSE : evenCov row r₁ d₀ d₁ * (clsMat row * rep) = clsMat row * rep * (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁) := by
    rw [← Matrix.mul_assoc, structured_mul (clsMat_gram hrow) (pairMat_mul_clsMat hrow) (evenCov_eq r₁ d₀ d₁), ← foldMat_one, foldMat_smul,
      foldMat_add, foldMat_add, Matrix.mul_assoc, foldMat_mul_rep, ← Matrix.mul_assoc, foldBlock_eq,
      add_assoc (1 + r₁ • swapBlock) baseBlock]
  have hz : (evenCov row r₁ d₀ d₁)⁻¹ *ᵥ c = (√2000)⁻¹ • ((clsMat row * rep) *ᵥ ((foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ *ᵥ w)) := by
    have h : c = evenCov row r₁ d₀ d₁ *ᵥ ((√2000)⁻¹ • ((clsMat row * rep) *ᵥ ((foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ *ᵥ w))) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSE, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec w, iT, Matrix.one_mulVec, ← hcE]
    nth_rw 1 [h]
    rw [Matrix.mulVec_mulVec, iS, Matrix.one_mulVec]
  have gram : (clsMat row * rep)ᵀ * (clsMat row * rep) = (200 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have g1 : (clsMat row)ᵀ * clsMat row = (20 : ℝ) • (1 : Matrix (Fin 3 × Fin 10) (Fin 3 × Fin 10) ℝ) := by
      rw [← clsMat_gram hrow, Matrix.smul_mul, smul_smul]; norm_num
    have g2 : repᵀ * rep = (10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [← repT_mul_rep, Matrix.smul_mul, smul_smul]; norm_num
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (clsMat row)ᵀ, g1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, g2,
      smul_smul]
    norm_num
  have hs : (√2000)⁻¹ * (√2000)⁻¹ = (1 / 2000 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hz]
  nth_rw 1 [hcE]
  rw [smul_dotProduct, dotProduct_smul, smul_smul, hs, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gram,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_smul, smul_eq_mul]
  ring

end LengthBound
