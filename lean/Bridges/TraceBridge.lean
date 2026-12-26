module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Perturbation of `tr((P H)²)` in the Frobenius norm -/

open Matrix Finset
@[expose] public section
noncomputable section
namespace Bridges
variable {ι : Type} [Fintype ι]
abbrev Mat (ι : Type) := Matrix ι ι ℝ

def fro (A : Mat ι) : ℝ := Real.sqrt (∑ p : ι × ι, (A p.1 p.2)^2)

theorem fro_nonneg (A : Mat ι) : 0 ≤ fro A := Real.sqrt_nonneg _

theorem fro_sq (A : Mat ι) : fro A ^ 2 = (A * Aᵀ).trace := by
  unfold fro
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

theorem trace_bound (A B : Mat ι) : |(A * B).trace| ≤ fro A * fro B := by
  have he : (A * B).trace = ∑ p : ι × ι, A p.1 p.2 * B p.2 p.1 := by
    simp [Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]
  have hs : (∑ p : ι × ι, (B p.2 p.1)^2) = ∑ p : ι × ι, (B p.1 p.2)^2 := by
    simp only [Fintype.sum_prod_type]
    exact sum_comm
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun p : ι × ι => |A p.1 p.2|) (fun p => |B p.2 p.1|)
  simpa only [abs_mul, sq_abs, hs, fro] using h

theorem project_contraction (P A : Mat ι) (ht : Pᵀ = P) (hi : P * P = P) :
    fro (P * A) ≤ fro A := by
  have he : fro (P * A) ^ 2 = ((P * A) * Aᵀ).trace := by
    rw [fro_sq, transpose_mul, ht, ← Matrix.mul_assoc, trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi]
  have htr : fro Aᵀ = fro A := by
    have hh : fro Aᵀ ^ 2 = fro A ^ 2 := by
      rw [fro_sq, fro_sq, transpose_transpose, trace_mul_comm]
    nlinarith [fro_nonneg A, fro_nonneg Aᵀ]
  have h := (le_abs_self _).trans (trace_bound (P * A) Aᵀ)
  rw [← he, htr] at h
  nlinarith [fro_nonneg A]

variable [DecidableEq ι]

theorem trace_perturbation (P D H : Mat ι) :
    |((P * H)^2).trace - ((P * D)^2).trace| ≤
      2 * fro (P * D) * fro (P * (H - D)) + fro (P * (H - D)) ^ 2 := by
  let X := P * D
  let Y := P * (H - D)
  have he : P * H = X + Y := by simp [X, Y, mul_sub]
  rw [he]
  change |((X + Y)^2).trace - (X^2).trace| ≤ 2 * fro X * fro Y + fro Y ^ 2
  have hex : ((X + Y)^2).trace - (X^2).trace =
      2 * (X * Y).trace + (Y * Y).trace := by
    simp only [pow_two, add_mul, mul_add, trace_add, trace_mul_comm Y X]
    ring
  rw [hex]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [trace_bound X Y, trace_bound Y Y]

theorem conditionI (P D H : Mat ι) (ht : Pᵀ = P) (hi : P * P = P) :
    |((P * H)^2).trace - ((P * D)^2).trace| ≤
      fro (H - D) * (2 * fro D + fro (H - D)) := by
  refine (trace_perturbation P D H).trans ?_
  have hd := project_contraction P D ht hi
  have he := project_contraction P (H - D) ht hi
  have h := mul_le_mul he (add_le_add (mul_le_mul_of_nonneg_left hd
    (by norm_num : (0:ℝ) ≤ 2)) he)
    (by have := fro_nonneg (P * D); have := fro_nonneg (P * (H-D)); positivity)
    (fro_nonneg _)
  linarith
end Bridges

namespace Bridges
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scaled_conditionI (a : ℝ) (P D H : Mat ι) (ht : Pᵀ = P) (hi : P * P = P) :
    |(((a • P) * H)^2).trace - (((a • P) * D)^2).trace| ≤
      a^2 * (fro (H - D) * (2 * fro D + fro (H - D))) := by
  simp only [pow_two, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
  rw [← mul_sub, ← mul_sub, ← mul_assoc, abs_mul, abs_of_nonneg (mul_self_nonneg a)]
  simpa only [pow_two] using mul_le_mul_of_nonneg_left (conditionI P D H ht hi)
    (mul_self_nonneg a)
end Bridges
