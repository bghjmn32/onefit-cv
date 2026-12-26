import FiniteCV.OrderedAlgebra

/-! # Variance of fold means, and expectation of the naive variance estimate -/
namespace FiniteCV

open Lean.Grind
variable {F : Type} [OrderedField F] {Ω : Type} {K : Nat}

/-- The covariance matrix with compound symmetry: diagonal entries `v`, all other entries `c`. -/
def compound (v c : F) (i j : Fin K) : F := if i = j then v else c

def quad (A : Fin K → Fin K → F) (w : Fin K → F) : F :=
  finSum K (fun i => finSum K (fun j => w i * w j * A i j))

omit [OrderedField F] in
theorem compound_symm (v c : F) (i j : Fin K) : compound v c i j = compound v c j i := by
  simp only [compound, eq_comm]

theorem compound_row (v c : F) (i : Fin K) (w : Fin K → F) :
    finSum K (fun j => w j * compound v c i j) = (v - c) * w i + c * finSum K w := by
  have e (j : Fin K) : w j * compound v c i j =
      (v - c) * (if i = j then w j else 0) + c * w j := by
    unfold compound
    split <;> grind only
  simp only [e, finSum_add, finSum_mul, finSum_pick]

theorem compound_row_sum (v c : F) (i : Fin K) :
    finSum K (fun j => compound v c i j) = v + ((K : F) - 1) * c := by
  have h := compound_row v c i (fun _ => 1)
  simp only [Semiring.one_mul, finSum_const, Semiring.mul_one] at h
  grind only

theorem quad_compound (v c : F) (w : Fin K → F) :
    quad (compound v c) w = (v - c) * finSum K (fun i => w i ^ 2) + c * (finSum K w)^2 := by
  have row (i : Fin K) : finSum K (fun j => w i * w j * compound v c i j) =
      (v - c) * (w i)^2 + (c * finSum K w) * w i := by
    simp only [Semiring.mul_assoc, finSum_mul, compound_row]
    grind only
  simp only [quad, row, finSum_add, finSum_mul]
  grind only

theorem quad_ones (K : Nat) (v c : F) :
    quad (compound v c) (fun _ : Fin K => 1) = (K : F) * (v + ((K : F) - 1) * c) := by
  simp only [quad, Semiring.one_mul, compound_row_sum, finSum_const]

def weighted (w : Fin K → F) (X : Fin K → Ω → F) (t : Ω) : F :=
  finSum K (fun i => w i * X i t)

def avgRV (X : Fin K → Ω → F) (t : Ω) : F := mean (fun i => X i t)

namespace Law
variable (P : Law Ω F)

theorem E_avg (X : Fin K → Ω → F) :
    P.E (avgRV X) = mean (fun i => P.E (X i)) := by
  unfold avgRV mean
  rw [E_div, E_sum]

theorem weighted_second (w : Fin K → F) (X : Fin K → Ω → F) :
    P.E (fun t => (weighted w X t)^2) =
      quad (fun i j => P.E (fun t => X i t * X j t)) w := by
  have e (t : Ω) : (weighted w X t)^2 =
      finSum K (fun i => finSum K (fun j => w i * w j * (X i t * X j t))) := by
    have d (i j : Fin K) : w i * w j * (X i t * X j t) = (w i * X i t) * (w j * X j t) := by
      grind only
    simp only [d, finSum_product, weighted, Semiring.pow_two]
  simp only [e, E_sum, E_mul, quad]

theorem var_avg_eq (X : Fin K → Ω → F) :
    P.var (avgRV X) = quad (fun i j => P.cov (X i) (X j)) (fun _ => 1) / (K : F)^2 := by
  have d (t : Ω) : P.center (avgRV X) t =
      weighted (fun _ => 1) (fun i => P.center (X i)) t / (K : F) := by
    rw [center, E_avg, avgRV, ← mean_sub]
    simp only [mean, weighted, center, Semiring.one_mul]
  have e (x : F) : (x / (K : F))^2 = x^2 / (K : F)^2 := by
    simp only [Semiring.pow_two, Field.div_eq_mul_inv, Field.inv_mul]; grind only
  simp only [var, d, e, E_div, weighted_second, cov]

theorem covariance_psd (X : Fin K → Ω → F) (w : Fin K → F) :
    0 ≤ quad (fun i j => P.cov (X i) (X j)) w := by
  unfold cov
  rw [← weighted_second P w (fun i => P.center (X i))]
  exact P.E_nonneg (fun _ => sq_nonneg _)

end Law

/-- The moment conditions: a common mean and an exchangeable covariance. -/
structure Exchangeable (P : Law Ω F) (X : Fin K → Ω → F) (μ v c : F) : Prop where
  common : ∀ i, P.E (X i) = μ
  matrix : ∀ i j, P.cov (X i) (X j) = compound v c i j

def naive (X : Fin K → Ω → F) (t : Ω) : F :=
  finSum K (fun i => (X i t - avgRV X t)^2) / ((K : F) * ((K : F) - 1))

def inflation (K : Nat) (ρ : F) : F := (1 + ((K : F) - 1) * ρ) / (1 - ρ)

namespace Exchangeable
variable {P : Law Ω F} {X : Fin K → Ω → F} {μ v c : F}
variable (H : Exchangeable P X μ v c)
include H

theorem mean_avg (hk : 0 < K) : P.E (avgRV X) = μ := by
  simp only [P.E_avg, H.common, mean_const hk]

theorem var_fold (i : Fin K) : P.var (X i) = v := by
  rw [← P.cov_self, H.matrix]
  simp only [compound, ↓reduceIte]

theorem true_formula (hk : 0 < K) :
    P.var (avgRV X) = (v + ((K : F) - 1) * c) / (K : F) := by
  have := nz (cast_pos (F := F) hk)
  simp only [P.var_avg_eq, H.matrix, quad_ones]
  rw [Semiring.pow_two, Field.div_eq_mul_inv, Field.inv_mul, Field.div_eq_mul_inv]
  grind only

theorem true_scaled (hk : 2 ≤ K) :
    (K : F)^2 * P.var (avgRV X) = (K : F) * v + (K : F) * ((K : F) - 1) * c := by
  have hp : 0 < K := by omega
  have := nz (cast_pos (F := F) hp)
  rw [H.true_formula hp]; grind only

theorem scatter_expected (hk : 0 < K) :
    P.E (fun t => finSum K (fun i => (X i t - avgRV X t)^2)) =
      (K : F) * v - (K : F) * P.var (avgRV X) := by
  have second (i : Fin K) : P.E (fun t => (X i t)^2) = v + μ^2 := by
    have h := H.var_fold i
    rw [P.var_eq, H.common] at h; grind only
  have sc (t : Ω) := scatter_identity hk (fun i => X i t)
  unfold avgRV
  simp only [sc, Law.E_sub, Law.E_sum, second, finSum_const, Law.E_mul]
  have h := H.mean_avg hk
  unfold avgRV at h
  rw [P.var_eq, h]
  grind only

theorem naive_scaled (hk : 2 ≤ K) :
    (K : F) * ((K : F) - 1) * P.E (naive X) = ((K : F) - 1) * (v - c) := by
  have hp : 0 < K := by omega
  have hk1 := cast_gt_one (F := F) hk
  have hn := nz (cast_pos (F := F) hp)
  have hd := nz (OrderedRing.mul_pos (cast_pos (F := F) hp) (show 0 < (K : F) - 1 by grind only))
  unfold naive
  rw [P.E_div, H.scatter_expected hp, H.true_formula hp]
  rw [CommSemiring.mul_comm, Field.div_mul_cancel hd]
  grind only

theorem naive_formula (hk : 2 ≤ K) : P.E (naive X) = (v - c) / (K : F) := by
  have h := H.naive_scaled hk
  have hn := nz (cast_pos (F := F) (show 0 < K by omega))
  have hk1 := cast_gt_one (F := F) hk
  have hd : (K : F) - 1 ≠ 0 := by grind only
  rw [eq_div hn]
  grind only

theorem bias (hk : 2 ≤ K) : P.var (avgRV X) - P.E (naive X) = c := by
  have hp : 0 < K := by omega
  have := nz (cast_pos (F := F) hp)
  rw [H.true_formula hp, H.naive_formula hk]
  grind only

theorem calibrated (hk : 2 ≤ K) (C : Ω → F) (hC : P.E C = c) :
    P.E (fun t => naive X t + C t) = P.var (avgRV X) := by
  rw [P.E_add, hC]
  have := H.bias hk
  grind only

theorem naive_positive (hk : 2 ≤ K) (hc : c < v) : 0 < P.E (naive X) := by
  rw [H.naive_formula hk]
  exact div_pos (by grind only) (cast_pos (by omega))

theorem fold_positive (hk : 2 ≤ K) (hc : c < v) : 0 < v := by
  have hp : 0 < K := by omega
  have hk1 := cast_gt_one (F := F) hk
  have hs := P.var_nonneg (avgRV X)
  rw [H.true_formula hp, le_div (cast_pos hp), Semiring.zero_mul] at hs
  apply Std.not_le.mp
  intro hv
  have h := OrderedRing.mul_lt_mul_of_pos_left (Std.lt_of_lt_of_le hc hv)
    (show 0 < (K : F) - 1 by grind only)
  rw [Semiring.mul_zero] at h
  grind only

theorem ratio (hk : 2 ≤ K) (hc : c < v) :
    P.var (avgRV X) / P.E (naive X) = inflation K (c / v) := by
  have hp : 0 < K := by omega
  have hv := H.fold_positive hk hc
  have hv0 := nz hv
  have hd : 1 - c / v ≠ 0 := by
    have : c / v < 1 := (div_lt hv).mpr (by rw [Semiring.one_mul]; exact hc)
    grind only
  have ht := H.true_formula hp
  have hn := H.naive_formula hk
  have he := nz (H.naive_positive hk hc)
  unfold inflation
  rw [eq_div hd]
  grind only

theorem ratio_gt_one (hk : 2 ≤ K) (hc : c < v) (hr : 0 < c / v) :
    1 < P.var (avgRV X) / P.E (naive X) := by
  have hv := H.fold_positive hk hc
  rw [lt_div hv, Semiring.zero_mul] at hr
  rw [lt_div (H.naive_positive hk hc), Semiring.one_mul]
  have := H.bias hk
  grind only

end Exchangeable

#check Exchangeable.true_scaled
#check Exchangeable.naive_scaled
#check Exchangeable.bias
#check Exchangeable.ratio
#check Exchangeable.ratio_gt_one
#check Exchangeable.calibrated

end FiniteCV
