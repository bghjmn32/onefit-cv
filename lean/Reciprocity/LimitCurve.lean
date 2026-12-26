import Mathlib
/-! # The envelope for large folds

`K` folds of `b` points, `L = (K-1) b` training rows, `m = (K-2) b` shared rows and `q = (K-2)/(K-1)`. For large `b` the points of
the envelope exceed the graph of `x ↦ x log x / (q log q)` by an amount that tends to zero uniformly. -/

open Finset Filter Topology

namespace Reciprocity

/-- The curve that bounds the envelope for large folds; its value at `q ^ r` is `r q ^ (r-1)`. -/
noncomputable def limitCurve (K : ℕ) (x : ℝ) : ℝ :=
  Real.negMulLog x / Real.negMulLog (((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ))

variable {K : ℕ}

lemma ratio_pos_lt (hK : 3 ≤ K) : 0 < ((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ) ∧ ((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ) < 1 := by
  have h1 : (0 : ℝ) < ((K - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 2 by omega)
  have h2 : ((K - 2 : ℕ) : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show K - 2 < K - 1 by omega)
  exact ⟨div_pos h1 (h1.trans h2), (div_lt_one (h1.trans h2)).2 h2⟩

lemma negMulLog_pos_of {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < Real.negMulLog q := by
  unfold Real.negMulLog
  have := Real.log_neg h0 h1
  nlinarith

lemma limitCurve_continuous (K : ℕ) : Continuous (limitCurve K) := Real.continuous_negMulLog.div_const _

lemma limitCurve_concave (hK : 3 ≤ K) : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (limitCurve K) := by
  have h := negMulLog_pos_of (ratio_pos_lt hK).1 (ratio_pos_lt hK).2
  have c : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have := c.smul (inv_nonneg.2 h.le)
  refine this.congr fun x _ => ?_
  exact (div_eq_inv_mul _ _).symm

lemma limitCurve_nonneg (hK : 3 ≤ K) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ limitCurve K x :=
  div_nonneg (Real.negMulLog_nonneg h0 h1) (negMulLog_pos_of (ratio_pos_lt hK).1 (ratio_pos_lt hK).2).le

lemma limitCurve_pow (hK : 3 ≤ K) (r : ℕ) : limitCurve K ((((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ)) ^ r)
    = r * (((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ)) ^ (r - 1) := by
  obtain ⟨h0, h1⟩ := ratio_pos_lt hK
  have h2 := negMulLog_pos_of h0 h1
  unfold limitCurve
  set q := ((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ)
  rw [div_eq_iff h2.ne']
  rcases r with _ | r
  · simp
  · unfold Real.negMulLog
    rw [Real.log_pow, Nat.add_sub_cancel, pow_succ]; push_cast; ring

end Reciprocity
