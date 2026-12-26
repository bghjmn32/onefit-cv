import LengthBound.EvenMatrix
/-! # The relative entropy, with multiplicities

The main theorem needs only an upper bound on the first of the four quantities, `(-tr H - log det (1 - H)) / 2`, and `entropy_le_of_traces` gives
one from the traces. Here this quantity is computed exactly: like the traces, it is a sum over 190 pairs of directions, nine copies of the
standard block and one trivial block (`evenCov_entropy`). Nothing else depends on this file. -/

open Matrix

namespace LengthBound

section
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Determinants under an intertwining.** The companion of `trace_pow_add`. Both sides are equal up to a sign to one determinant of size
`n + m` times `det (1 - g) det (1 - h)`. -/
lemma det_one_sub_mul {G H : Matrix n n ℝ} {E : Matrix n m ℝ} {F : Matrix m n ℝ} {g h : Matrix m m ℝ} (hG : G * E = E * g) (hF : F * E = 1)
    (hH : H = G + E * (h - g) * F) : (1 - H).det * (1 - g).det = (1 - G).det * (1 - h).det := by
  obtain ⟨D, hD⟩ : ∃ D : Matrix (n ⊕ m) (n ⊕ m) ℝ, D = Matrix.fromBlocks 1 E 0 (-1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (n ⊕ m) (n ⊕ m) ℝ, B = Matrix.fromBlocks (1 - G) E F 0 := ⟨_, rfl⟩
  have key : ∀ (H : Matrix n n ℝ) (h : Matrix m m ℝ), H = G + E * (h - g) * F → (1 - H).det * D.det = B.det * (1 - h).det := by
    intro H h hH
    have h1 : (Matrix.fromBlocks (1 - G) (E * (h - g)) F 1).det = (1 - H).det := by
      rw [Matrix.det_fromBlocks_one₂₂, hH, sub_sub]
    have h2 : (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (1 - h)).det = (1 - h).det := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    rw [← h1, ← h2, ← Matrix.det_mul, ← Matrix.det_mul, hD, hB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have e : (1 - G) * E + -(E * (h - g)) = E * (1 - h) := by
      rw [Matrix.sub_mul, Matrix.one_mul, hG, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]; abel
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hF, e, Matrix.mul_neg, add_neg_cancel]
  have hD0 : D.det ≠ 0 := by
    rw [hD, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  have k1 := key H h hH
  have k2 := key G g (by simp)
  refine mul_right_cancel₀ hD0 ?_
  linear_combination (1 - g).det * k1 - (1 - h).det * k2

/-- The determinant of `1 - pairPart W p q`, when the symmetric matrix `W` has `N` eigenvalues `1`, `N` eigenvalues `-1` and otherwise `0`. -/
lemma det_one_sub_pairPart {W : Matrix n n ℝ} (hW : W * W * W = W) (hWt : Wᵀ = W) {N : ℕ} (h1 : W.trace = 0) (h2 : (W * W).trace = 2 * N)
    (p q : ℝ) : (1 - pairPart W p q).det = ((1 - p) * (1 - q)) ^ N := by
  have hH : W.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hWt]
  obtain ⟨U, V, l, hUV, hVU, hl⟩ : ∃ (U V : Matrix n n ℝ) (l : n → ℝ), U * V = 1 ∧ V * U = 1 ∧ W = U * Matrix.diagonal l * V := by
    have hU := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hU
    exact ⟨_, _, _, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2, Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, hU⟩
  have c1 : ∀ z : Matrix n n ℝ, V * (U * z) = z := fun z => by rw [← Matrix.mul_assoc, hVU, Matrix.one_mul]
  have t1 : ∀ z : Matrix n n ℝ, (U * z * V).trace = z.trace := fun z => by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  have hWW : W * W = U * Matrix.diagonal (fun i => l i * l i) * V := by
    rw [hl]; simp only [Matrix.mul_assoc, c1]; rw [← Matrix.mul_assoc (Matrix.diagonal l), Matrix.diagonal_mul_diagonal]
  -- the eigenvalues are `0`, `1` and `-1`
  have h3 : ∀ i, l i * l i * l i = l i := fun i => by
    have h : Matrix.diagonal (fun i => l i * l i * l i) = Matrix.diagonal l := by
      have e : W * W * W = U * Matrix.diagonal (fun i => l i * l i * l i) * V := by
        rw [hWW, hl]; simp only [Matrix.mul_assoc, c1]; rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have e2 := congrArg (fun z => V * z * U) (e.symm.trans (hW.trans hl))
      simpa only [Matrix.mul_assoc, c1, hVU, Matrix.mul_one] using e2
    simpa using congrFun (Matrix.diagonal_injective h) i
  have h4 : ∀ i, l i = 0 ∨ l i = 1 ∨ l i = -1 := fun i => by
    have h : l i * (l i - 1) * (l i + 1) = 0 := by linear_combination h3 i
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  -- how often
  have n1 : ((Finset.univ.filter fun i => l i = 1).card : ℝ) - (Finset.univ.filter fun i => l i = -1).card = 0 := by
    rw [← h1, hl, t1, Matrix.trace_diagonal, Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h4 i with h | h | h <;> rw [h] <;> norm_num
  have n2 : ((Finset.univ.filter fun i => l i = 1).card : ℝ) + (Finset.univ.filter fun i => l i = -1).card = 2 * N := by
    rw [← h2, hWW, t1, Matrix.trace_diagonal, Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h4 i with h | h | h <;> rw [h] <;> norm_num
  have n3 : (Finset.univ.filter fun i => l i = 1).card = N := by exact_mod_cast (by linarith : ((Finset.univ.filter fun i => l i = 1).card : ℝ) = N)
  have n4 : (Finset.univ.filter fun i => l i = -1).card = N := by exact_mod_cast (by linarith : ((Finset.univ.filter fun i => l i = -1).card : ℝ) = N)
  have e : 1 - pairPart W p q = U * Matrix.diagonal (fun i => 1 - ((p + q) / 2 * (l i * l i) + (p - q) / 2 * l i)) * V := by
    have d : Matrix.diagonal (fun i => 1 - ((p + q) / 2 * (l i * l i) + (p - q) / 2 * l i))
        = 1 - (((p + q) / 2) • Matrix.diagonal (fun i => l i * l i) + ((p - q) / 2) • Matrix.diagonal l) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [d, pairPart, hWW, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUV, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← hl]
  have f : ∀ i, 1 - ((p + q) / 2 * (l i * l i) + (p - q) / 2 * l i) = (if l i = 1 then 1 - p else 1) * (if l i = -1 then 1 - q else 1) := fun i => by
    rcases h4 i with h | h | h <;> rw [h] <;> norm_num <;> ring
  rw [e, Matrix.det_mul_right_comm, hUV, Matrix.one_mul, Matrix.det_diagonal, Finset.prod_congr rfl fun i _ => f i, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite, Finset.prod_const, n3, n4, one_pow, mul_one, mul_pow]

end

/-- The determinant of `1 - foldMat u t`: nine standard blocks and one trivial block. -/
lemma det_one_sub_foldMat (u t : Matrix (Fin 3) (Fin 3) ℝ) (hu : (1 - u).det ≠ 0) : (1 - foldMat u t).det = (1 - u).det ^ 9 * (1 - t).det := by
  have h := det_one_sub_mul (blockDiagonal_mul_rep u) repT_mul_rep (show foldMat u t = _ from rfl)
  rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub, show (1 : Fin 10 → Matrix (Fin 3) (Fin 3) ℝ) - (fun _ => u) = fun _ => 1 - u from rfl,
    Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.blockDiagonal_one] at h
  refine mul_right_cancel₀ hu ?_
  linear_combination h

/-- **The relative entropy.** The quantity `(-tr H - log det (1 - H)) / 2` of `H = 1 - S₁⁻¹ S₀` is the sum of the same quantity over 190 pairs of
directions, nine copies of the standard block `u` and one trivial block `t`. -/
theorem evenCov_entropy (row : Fin 10 → Fin 20 → Fin 200) (hrow : ∀ k, Function.Injective (row k)) (r₀ c₀ c₁ r₁ d₀ d₁ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀' : r₀ ≤ 0.55) (hc0 : 0 ≤ c₀) (hc0' : c₀ ≤ 0.002) (hc1 : 0 ≤ c₁) (hc1' : c₁ ≤ 0.002)
    (hr0 : 0 ≤ r₁) (hr1 : r₁ ≤ 0.55) (hd0 : 0 ≤ d₀) (hd0' : d₀ ≤ 0.002) (hd1 : 0 ≤ d₁) (hd1' : d₁ ≤ 0.002)
    (H : Matrix Obs Obs ℝ) (hH : H = 1 - (evenCov row r₁ d₀ d₁)⁻¹ * evenCov row r₀ c₀ c₁)
    (t u : Matrix (Fin 3) (Fin 3) ℝ) (ht : t = 1 - (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ + (9 : ℝ) • crossBlock c₀ c₁))
    (hu : u = 1 - (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ - crossBlock c₀ c₁)) :
    (-H.trace - Real.log (1 - H).det) / 2
      = 190 * ((-(1 - (1 + r₀) / (1 + r₁)) - Real.log ((1 + r₀) / (1 + r₁))) / 2 + (-(1 - (1 - r₀) / (1 - r₁)) - Real.log ((1 - r₀) / (1 - r₁))) / 2)
        + 9 * ((-u.trace - Real.log (1 - u).det) / 2) + (-t.trace - Real.log (1 - t).det) / 2 := by
  obtain ⟨hU₀, hT₀⟩ := foldBlock_posDef hr₀ hr₀' hc0 hc0' hc1 hc1'
  obtain ⟨hU₁, hT₁⟩ := foldBlock_posDef hr0 hr1 hd0 hd0' hd1 hd1'
  have pos : ∀ {A B : Matrix (Fin 3) (Fin 3) ℝ}, A.PosDef → B.PosDef → 0 < (1 - (1 - B⁻¹ * A)).det := fun hA hB => by
    rw [sub_sub_cancel, Matrix.det_mul]; exact mul_pos hB.inv.det_pos hA.det_pos
  have pu : 0 < (1 - u).det := by rw [hu]; exact pos hU₀ hU₁
  have pt : 0 < (1 - t).det := by rw [ht]; exact pos hT₀ hT₁
  have a1 : 0 < (1 + r₀) / (1 + r₁) := div_pos (by linarith) (by linarith)
  have a2 : 0 < (1 - r₀) / (1 - r₁) := div_pos (by linarith) (by linarith)
  have d := det_one_sub_mul (pairPart_mul (pairMat_mul_clsMat hrow) _ _) (clsMat_gram hrow)
    (evenCov_structure row hrow r₀ c₀ c₁ r₁ d₀ d₁ hr0 hr1 hd0 hd0' hd1 hd1' H hH t u ht hu)
  rw [det_one_sub_pairPart (N := 200) (pairMat_cube hrow) pairMat_transpose trace_pairMat (by rw [trace_pairMat_sq hrow]; norm_num),
    det_one_sub_pairPart (N := 10) swapFold_cube (by rw [foldMat_transpose, swapBlock_transpose]) (by rw [trace_foldMat, trace_swapBlock.1]; norm_num)
      (by rw [foldMat_mul, trace_foldMat, trace_swapBlock.2]; norm_num), det_one_sub_foldMat u t pu.ne', sub_sub_cancel, sub_sub_cancel] at d
  have tr := evenCov_trace_pow row hrow r₀ c₀ c₁ r₁ d₀ d₁ hr0 hr1 hd0 hd0' hd1 hd1' H hH t u ht hu 1 le_rfl
  simp only [pow_one] at tr
  generalize (1 + r₀) / (1 + r₁) = a at *
  generalize (1 - r₀) / (1 - r₁) = b at *
  have d' : (1 - H).det = (a * b) ^ 190 * ((1 - u).det ^ 9 * (1 - t).det) := by
    refine mul_right_cancel₀ (pow_pos (mul_pos a1 a2) 10).ne' (d.trans ?_)
    ring
  rw [d', tr, Real.log_mul (pow_pos (mul_pos a1 a2) _).ne' (mul_pos (pow_pos pu _) pt).ne', Real.log_mul (pow_pos pu _).ne' pt.ne', Real.log_pow,
    Real.log_pow, Real.log_mul a1.ne' a2.ne']
  push_cast
  ring

end LengthBound
