import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
/-! # Traces of powers under an intertwining, and matrices on ten folds

Three facts of matrix algebra are used to bring a matrix of size 2,200 down to size three.
* `trace_pow_add`: if `G E = E g` and `H = G + E (h - g) F` with `F E = 1`, the traces of the powers satisfy
  `tr H ^ k + tr g ^ k = tr G ^ k + tr h ^ k`.
* `structured_solution`: for `S₀` and `S₁` of the form `1 + r W + E Q F` with `W ^ 3 = W`, the solution of `S₁ H = S₁ - S₀` has that form.
* `foldMat u t`: the matrices on ten folds that treat all folds alike are determined by a block `u` on the contrasts between folds and a block
  `t` on their mean, and multiply block by block (`foldMat_mul`). -/

open Matrix

namespace LengthBound

section trace
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Traces under an intertwining.** If `G E = E g`, `F E = 1` and `H = G + E (h - g) F`, the traces of the powers of `H` and of `G` differ by
those of the powers of `h` and of `g`. -/
lemma trace_pow_add {G H : Matrix n n ℝ} {E : Matrix n m ℝ} {F : Matrix m n ℝ} {g h : Matrix m m ℝ} (hG : G * E = E * g) (hF : F * E = 1)
    (hH : H = G + E * (h - g) * F) (k : ℕ) : (H ^ k).trace + (g ^ k).trace = (G ^ k).trace + (h ^ k).trace := by
  have hHE : H * E = E * h := by
    rw [hH, Matrix.add_mul, hG, Matrix.mul_assoc _ F E, hF, Matrix.mul_one, ← Matrix.mul_add, add_sub_cancel]
  have key : ∀ k : ℕ, ∃ C : Matrix m n ℝ, H ^ k = G ^ k + E * C ∧ C * E = h ^ k - g ^ k := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨C, h1, h2⟩ := ih
      have hHk : ∀ k : ℕ, H ^ k * E = E * h ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Matrix.mul_assoc, hHE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
      refine ⟨h ^ k * (h - g) * F + C * G, ?_, ?_⟩
      · calc H ^ (k + 1) = H ^ k * G + H ^ k * E * ((h - g) * F) := by
              rw [pow_succ]; nth_rw 2 [hH]; rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
          _ = (G ^ k + E * C) * G + E * h ^ k * ((h - g) * F) := by rw [h1, ← hHk k, h1]
          _ = _ := by rw [pow_succ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      · rw [Matrix.add_mul, Matrix.mul_assoc _ F E, hF, Matrix.mul_one, Matrix.mul_assoc C G E, hG, ← Matrix.mul_assoc, h2, pow_succ, pow_succ,
          Matrix.mul_sub, Matrix.sub_mul]
        abel
  obtain ⟨C, h1, h2⟩ := key k
  rw [h1, Matrix.trace_add, Matrix.trace_mul_comm, h2, Matrix.trace_sub]
  ring

/-- The matrix with eigenvalue `p` on the vectors that `W` keeps, `q` on those it negates and `0` on its kernel, when `W ^ 3 = W`. -/
noncomputable def pairPart (W : Matrix n n ℝ) (p q : ℝ) : Matrix n n ℝ := ((p + q) / 2) • (W * W) + ((p - q) / 2) • W

lemma pairPart_pow {W : Matrix n n ℝ} (hW : W * W * W = W) (p q : ℝ) (k : ℕ) : pairPart W p q ^ (k + 1) = pairPart W (p ^ (k + 1)) (q ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : W * W * (W * W) = W * W := by rw [← Matrix.mul_assoc, hW]
    have h3 : W * (W * W) = W := by rw [← Matrix.mul_assoc, hW]
    rw [pow_succ, ih]
    unfold pairPart
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h4, h3, hW]
    module

omit [DecidableEq n] in
lemma trace_pairPart (W : Matrix n n ℝ) (p q : ℝ) : (pairPart W p q).trace = (p + q) / 2 * (W * W).trace + (p - q) / 2 * W.trace := by
  simp [pairPart, Matrix.trace_add, Matrix.trace_smul]

omit [DecidableEq n] [DecidableEq m] in
lemma pairPart_mul {W : Matrix n n ℝ} {w : Matrix m m ℝ} {E : Matrix n m ℝ} (h : W * E = E * w) (p q : ℝ) :
    pairPart W p q * E = E * pairPart w p q := by
  unfold pairPart
  have h2 : W * W * E = E * (w * w) := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h2, h]

/-- `(1 + r₁ W) · pairPart = (r₁ - r₀) W` for the two eigenvalues `1 - (1 ± r₀) / (1 ± r₁)`. -/
lemma one_add_mul_pairPart {W : Matrix n n ℝ} (hW : W * W * W = W) {r₀ r₁ : ℝ} (h1 : 1 + r₁ ≠ 0) (h2 : 1 - r₁ ≠ 0) :
    (1 + r₁ • W) * pairPart W (1 - (1 + r₀) / (1 + r₁)) (1 - (1 - r₀) / (1 - r₁)) = (r₁ - r₀) • W := by
  have h3 : W * (W * W) = W := by rw [← Matrix.mul_assoc, hW]
  unfold pairPart
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, h3]
  have e1 : (1 - (1 + r₀) / (1 + r₁) + (1 - (1 - r₀) / (1 - r₁))) / 2 + r₁ * ((1 - (1 + r₀) / (1 + r₁) - (1 - (1 - r₀) / (1 - r₁))) / 2) = 0 := by
    field_simp; ring
  have e2 : (1 - (1 + r₀) / (1 + r₁) - (1 - (1 - r₀) / (1 - r₁))) / 2
      + r₁ * ((1 - (1 + r₀) / (1 + r₁) + (1 - (1 - r₀) / (1 - r₁))) / 2) = r₁ - r₀ := by
    field_simp; ring
  calc _ = ((1 - (1 + r₀) / (1 + r₁) + (1 - (1 - r₀) / (1 - r₁))) / 2 + r₁ * ((1 - (1 + r₀) / (1 + r₁) - (1 - (1 - r₀) / (1 - r₁))) / 2)) • (W * W)
      + ((1 - (1 + r₀) / (1 + r₁) - (1 - (1 - r₀) / (1 - r₁))) / 2 + r₁ * ((1 - (1 + r₀) / (1 + r₁) + (1 - (1 - r₀) / (1 - r₁))) / 2)) • W := by
        module
    _ = _ := by rw [e1, e2, zero_smul, zero_add]

omit [DecidableEq n] [DecidableEq m] in
/-- The same relation on the left, for symmetric `W` and `w`. -/
lemma transpose_pairPart_mul {W : Matrix n n ℝ} {w : Matrix m m ℝ} {E : Matrix n m ℝ} (hW : Wᵀ = W) (hw : wᵀ = w) (h : W * E = E * w)
    (p q : ℝ) : ((1 / 20 : ℝ) • Eᵀ) * pairPart W p q = pairPart w p q * ((1 / 20 : ℝ) • Eᵀ) := by
  have e := congrArg Matrix.transpose (pairPart_mul h p q)
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at e
  rw [show (pairPart W p q)ᵀ = pairPart W p q by unfold pairPart; rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_mul, hW], show (pairPart w p q)ᵀ = pairPart w p q by unfold pairPart; rw [Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_mul, hw]] at e
  rw [Matrix.smul_mul, e, Matrix.mul_smul]

/-- A matrix of the form `1 + r W + E Q F` maps the classes to themselves. -/
lemma structured_mul {W S : Matrix n n ℝ} {E : Matrix n m ℝ} {F : Matrix m n ℝ} {w Q : Matrix m m ℝ} {r : ℝ}
    (hFE : F * E = 1) (hWE : W * E = E * w) (h : S = 1 + r • W + E * Q * F) : S * E = E * (1 + r • w + Q) := by
  rw [h, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hWE, Matrix.mul_assoc _ F E, hFE, Matrix.mul_one,
    Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

/-- The solution of `S₁ H = S₁ - S₀` for matrices of the form `1 + r W + E Q F`. -/
lemma structured_solution {W S₀ S₁ G : Matrix n n ℝ} {E : Matrix n m ℝ} {F : Matrix m n ℝ} {w g h Q₀ Q₁ : Matrix m m ℝ} {r₀ r₁ : ℝ}
    (hFE : F * E = 1) (hWE : W * E = E * w) (hFG : F * G = g * F)
    (hG : (1 + r₁ • W) * G = (r₁ - r₀) • W) (hg : (1 + r₁ • w) * g = (r₁ - r₀) • w)
    (h₀ : S₀ = 1 + r₀ • W + E * Q₀ * F) (h₁ : S₁ = 1 + r₁ • W + E * Q₁ * F)
    (hh : (1 + r₁ • w + Q₁) * h = (r₁ - r₀) • w + (Q₁ - Q₀)) :
    S₁ * (G + E * (h - g) * F) = S₁ - S₀ := by
  have a1 := structured_mul hFE hWE h₁
  have a2 : S₁ * G = (r₁ - r₀) • W + E * (Q₁ * g) * F := by
    rw [h₁, Matrix.add_mul, hG, Matrix.mul_assoc _ F G, hFG]; simp only [Matrix.mul_assoc]
  have a3 : (1 + r₁ • w + Q₁) * (h - g) = (Q₁ - Q₀) - Q₁ * g := by
    rw [Matrix.mul_sub, hh, Matrix.add_mul, hg]; abel
  calc S₁ * (G + E * (h - g) * F) = S₁ * G + S₁ * E * (h - g) * F := by simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = (r₁ - r₀) • W + E * (Q₁ * g) * F + E * ((Q₁ - Q₀) - Q₁ * g) * F := by
      rw [a2, a1, Matrix.mul_assoc E (1 + r₁ • w + Q₁) (h - g), a3]
    _ = (r₁ - r₀) • W + E * (Q₁ - Q₀) * F := by rw [add_assoc, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
    _ = S₁ - S₀ := by
      rw [h₀, h₁, Matrix.mul_sub, Matrix.sub_mul, sub_smul]; abel

end trace

/-! ### Ten folds -/

/-- The three classes, repeated for ten folds. -/
def rep : Matrix (Fin 3 × Fin 10) (Fin 3) ℝ := Matrix.of fun x t => if x.1 = t then 1 else 0

/-- The matrix on ten folds with standard part `u` and trivial part `t`. -/
noncomputable def foldMat (u t : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3 × Fin 10) (Fin 3 × Fin 10) ℝ :=
  Matrix.blockDiagonal (fun _ => u) + rep * (t - u) * ((1 / 10 : ℝ) • repᵀ)

lemma rep_apply (x : Fin 3 × Fin 10) (t : Fin 3) : rep x t = if x.1 = t then 1 else 0 := rfl

lemma repT_mul_rep : ((1 / 10 : ℝ) • repᵀ) * rep = 1 := by
  ext i j
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, rep_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma rep_conj_apply (b : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 × Fin 10) : (rep * b * repᵀ) x y = b x.1 y.1 := by
  simp [Matrix.mul_apply, rep_apply]

lemma blockDiagonal_mul_rep (u : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.blockDiagonal (fun _ : Fin 10 => u) * rep = rep * u := by
  ext x t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, rep_apply, Matrix.blockDiagonal_apply]

lemma repT_mul_blockDiagonal (u : Matrix (Fin 3) (Fin 3) ℝ) : repᵀ * Matrix.blockDiagonal (fun _ : Fin 10 => u) = u * repᵀ := by
  have h := congrArg Matrix.transpose (blockDiagonal_mul_rep uᵀ)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.blockDiagonal_transpose] at h

lemma foldMat_apply (a b : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 × Fin 10) :
    foldMat (a - b) (a + (9 : ℝ) • b) x y = if x.2 = y.2 then a x.1 y.1 else b x.1 y.1 := by
  have h : a + (9 : ℝ) • b - (a - b) = (10 : ℝ) • b := by module
  rw [foldMat, h, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.add_apply, Matrix.smul_apply, rep_conj_apply,
    Matrix.blockDiagonal_apply]
  split_ifs with h1 <;> norm_num

lemma foldMat_mul (u t u' t' : Matrix (Fin 3) (Fin 3) ℝ) : foldMat u t * foldMat u' t' = foldMat (u * u') (t * t') := by
  have h1 : ∀ z : Matrix (Fin 3) (Fin 3 × Fin 10) ℝ, Matrix.blockDiagonal (fun _ : Fin 10 => u) * (rep * z) = rep * (u * z) := fun z => by
    rw [← Matrix.mul_assoc, blockDiagonal_mul_rep, Matrix.mul_assoc]
  have h2 : ∀ z : Matrix (Fin 3) (Fin 3 × Fin 10) ℝ, ((1 / 10 : ℝ) • repᵀ) * (rep * z) = z := fun z => by
    rw [← Matrix.mul_assoc, repT_mul_rep, Matrix.one_mul]
  have h3 : ((1 / 10 : ℝ) • repᵀ) * Matrix.blockDiagonal (fun _ : Fin 10 => u') = u' * ((1 / 10 : ℝ) • repᵀ) := by
    rw [Matrix.smul_mul, repT_mul_blockDiagonal, Matrix.mul_smul]
  have h4 : Matrix.blockDiagonal (fun _ : Fin 10 => u) * Matrix.blockDiagonal (fun _ : Fin 10 => u')
      = Matrix.blockDiagonal fun _ : Fin 10 => u * u' := by
    rw [← Matrix.blockDiagonal_mul]
  unfold foldMat
  calc _ = Matrix.blockDiagonal (fun _ : Fin 10 => u * u')
        + rep * ((u * (t' - u') + (t - u) * u' + (t - u) * (t' - u')) * ((1 / 10 : ℝ) • repᵀ)) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h1, h2, h3, h4]; abel
    _ = _ := by
        rw [show u * (t' - u') + (t - u) * u' + (t - u) * (t' - u') = t * t' - u * u' by noncomm_ring, Matrix.mul_assoc]

lemma foldMat_one : foldMat 1 1 = 1 := by
  rw [foldMat, show (fun _ : Fin 10 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 from rfl, Matrix.blockDiagonal_one]
  simp

lemma foldMat_add (u t u' t' : Matrix (Fin 3) (Fin 3) ℝ) : foldMat u t + foldMat u' t' = foldMat (u + u') (t + t') := by
  unfold foldMat
  rw [show (fun _ : Fin 10 => u + u') = (fun _ => u) + fun _ => u' from rfl, Matrix.blockDiagonal_add,
    show t + t' - (u + u') = (t - u) + (t' - u') by abel, Matrix.mul_add, Matrix.add_mul]
  abel

lemma foldMat_smul (c : ℝ) (u t : Matrix (Fin 3) (Fin 3) ℝ) : c • foldMat u t = foldMat (c • u) (c • t) := by
  unfold foldMat
  rw [show (fun _ : Fin 10 => c • u) = c • fun _ => u from rfl, Matrix.blockDiagonal_smul, ← smul_sub, Matrix.mul_smul rep c (t - u),
    Matrix.smul_mul c (rep * (t - u)), smul_add]

lemma foldMat_sub (u t u' t' : Matrix (Fin 3) (Fin 3) ℝ) : foldMat u t - foldMat u' t' = foldMat (u - u') (t - t') := by
  have h := foldMat_add u t ((-1 : ℝ) • u') ((-1 : ℝ) • t')
  rw [← foldMat_smul] at h
  simpa [sub_eq_add_neg] using h

lemma foldMat_transpose (u t : Matrix (Fin 3) (Fin 3) ℝ) : (foldMat u t)ᵀ = foldMat uᵀ tᵀ := by
  unfold foldMat
  simp only [Matrix.transpose_add, Matrix.blockDiagonal_transpose, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.transpose_sub, Matrix.mul_smul, Matrix.mul_assoc]

lemma foldMat_mul_rep (u t : Matrix (Fin 3) (Fin 3) ℝ) : foldMat u t * rep = rep * t := by
  unfold foldMat
  rw [Matrix.add_mul, blockDiagonal_mul_rep, Matrix.mul_assoc _ _ rep, repT_mul_rep, Matrix.mul_one, ← Matrix.mul_add, add_sub_cancel]

end LengthBound
