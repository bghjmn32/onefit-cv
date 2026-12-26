import FiniteCV.OrderedAlgebra

/-! # Random and fixed targets, and limits of normalised errors -/
namespace FiniteCV

open Lean.Grind
variable {F : Type} [OrderedField F] {Ω : Type} {K : Nat}

namespace Dual
variable (P : Law Ω F) (R risk : Ω → F) (pop : F)

def U (t : Ω) : F := R t - risk t
def W (t : Ω) : F := risk t - pop
def mse (target : Ω → F) : F := P.E (fun t => (R t - target t)^2)

theorem W_centered (hp : P.E risk = pop) : P.E (W risk pop) = 0 := by
  unfold W
  rw [P.E_sub, P.E_const, hp]; grind only

theorem equal_means (hu : P.E (U R risk) = 0) : P.E R = P.E risk := by
  unfold U at hu
  rw [P.E_sub] at hu; grind only

theorem fixed_var (hp : P.E risk = pop) (hu : P.E (U R risk) = 0) :
    mse P R (fun _ => pop) = P.var R := by
  simp only [mse, Law.var, Law.center, equal_means P R risk hu, hp]

theorem random_var (hu : P.E (U R risk) = 0) : mse P R risk = P.var (U R risk) := by
  unfold Law.var Law.center
  rw [hu]
  have e (x : F) : x - 0 = x := by grind only
  simp only [e, U, mse]

theorem covariance_shift (X Y : Ω → F) (b : F) :
    P.cov X (W Y b) = P.cov X Y := by
  have e (t : Ω) : P.center (W Y b) t = P.center Y t := by
    unfold Law.center W
    rw [P.E_sub, P.E_const]; grind only
  simp only [Law.cov, e]

theorem risk_variance (hp : P.E risk = pop) :
    P.E (fun t => (W risk pop t)^2) = P.var risk := by
  simp only [Law.var, Law.center, W, hp]

theorem mse_conversion (hp : P.E risk = pop) :
    mse P R (fun _ => pop) =
      mse P R risk + P.var risk + 2 * P.cov (U R risk) (W risk pop) := by
  have e (t : Ω) : (R t - pop)^2 = (U R risk t)^2 + (W risk pop t)^2 +
      2 * (U R risk t * W risk pop t) := by unfold U W; grind only
  change P.E (fun t => (R t - pop)^2) = P.E (fun t => (U R risk t)^2) + _ + _
  simp only [e, Law.E_add, Law.E_mul, risk_variance P risk pop hp]
  rw [P.cov_eq, W_centered P risk pop hp]; grind only

theorem symmetric (hu : P.E (U R risk) = 0) :
    mse P R risk = P.var R + P.var risk - 2 * P.cov R risk := by
  have he := equal_means P R risk hu
  have d (t : Ω) : (R t - risk t)^2 = (R t)^2 + (risk t)^2 - 2 * (R t * risk t) := by
    grind only
  simp only [mse, d, Law.E_sub, Law.E_add, Law.E_mul, Law.var_eq, Law.cov_eq, he]
  grind only

theorem target_gap (hp : P.E risk = pop) :
    mse P R (fun _ => pop) - mse P R risk = P.var risk + 2 * P.cov (U R risk) risk := by
  rw [mse_conversion P R risk pop hp, covariance_shift]; grind only

theorem variance_gap (hu : P.E (U R risk) = 0) :
    P.var R - P.var (U R risk) = P.var risk + 2 * P.cov (U R risk) risk := by
  have h := target_gap P R risk (P.E risk) rfl
  rw [fixed_var P R risk _ rfl hu, random_var P R risk hu] at h
  exact h

theorem equal_width_iff (hu : P.E (U R risk) = 0) :
    P.var R = P.var (U R risk) ↔ P.var risk + 2 * P.cov (U R risk) risk = 0 := by
  rw [← variance_gap P R risk hu]; grind only

/-- Every sample size may use a different sample space, probability law and population risk. -/
structure Trial (F : Type) [OrderedField F] where
  sample : Type
  law : Law sample F
  estimate : sample → F
  risk : sample → F
  pop : F
  population : law.E risk = pop
  centered : law.E (U estimate risk) = 0

namespace Trial
variable (T : Trial F)

def fixed : F := mse T.law T.estimate (fun _ => T.pop)
def random : F := mse T.law T.estimate T.risk
def between : F := T.law.var T.risk
def cross : F := T.law.cov (U T.estimate T.risk) T.risk

theorem as_variances : T.fixed = T.law.var T.estimate ∧
    T.random = T.law.var (U T.estimate T.risk) :=
  ⟨fixed_var _ _ _ _ T.population T.centered, random_var _ _ _ T.centered⟩

theorem scaled_gap (a : F) : a * T.fixed = a * T.random + a * T.between + 2 * (a * T.cross) := by
  have h : T.fixed - T.random = T.between + 2 * T.cross :=
    target_gap _ _ _ _ T.population
  grind only

end Trial

/-- Convergence in the order topology, expressed by upper and lower bounds; completeness is not
needed. -/
def Tends (z : Nat → F) (l : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → l - ε < z n ∧ z n < l + ε

theorem Tends.unique {z : Nat → F} {a b : F} (ha : Tends z a) (hb : Tends z b) : a = b := by
  have notLT {x y : F} (hx : Tends z x) (hy : Tends z y) (h : x < y) : False := by
    let δ := (y - x) / 2
    have hδ : 0 < δ := div_pos (by grind only) (by grind only)
    have d : δ * 2 = y - x := Field.div_mul_cancel (by grind only)
    obtain ⟨N,hN⟩ := hx δ hδ
    obtain ⟨M,hM⟩ := hy δ hδ
    have := (hN (N+M) (by omega)).2
    have := (hM (N+M) (by omega)).1
    grind only
  exact Std.le_antisymm (Std.not_lt.mp (notLT hb ha)) (Std.not_lt.mp (notLT ha hb))

theorem asymptotic_conversion (T : Nat → Trial F) (a : Nat → F) {u v c : F}
    (hu : Tends (fun n => a n * (T n).random) u)
    (hv : Tends (fun n => a n * (T n).between) v)
    (hc : Tends (fun n => a n * (T n).cross) c) :
    Tends (fun n => a n * (T n).fixed) (u + v + 2*c) := by
  intro ε he
  have hp : (0 : F) < 4 := by grind only
  have hδ := div_pos he hp
  have d : ε / 4 * 4 = ε := Field.div_mul_cancel (nz hp)
  obtain ⟨N,hN⟩ := hu _ hδ
  obtain ⟨M,hM⟩ := hv _ hδ
  obtain ⟨L,hL⟩ := hc _ hδ
  refine ⟨N+M+L, ?_⟩
  intro n hn
  have := hN n (by omega)
  have := hM n (by omega)
  have := hL n (by omega)
  simp only [Trial.scaled_gap]
  grind only

theorem asymptotic_gap (T : Nat → Trial F) (a : Nat → F) {f u v c : F}
    (hf : Tends (fun n => a n * (T n).fixed) f)
    (hu : Tends (fun n => a n * (T n).random) u)
    (hv : Tends (fun n => a n * (T n).between) v)
    (hc : Tends (fun n => a n * (T n).cross) c) :
    f - u = v + 2*c ∧ (f = u ↔ v + 2*c = 0) := by
  have := hf.unique (asymptotic_conversion T a hu hv hc)
  grind only

end Dual

#check Dual.mse_conversion
#check Dual.symmetric
#check Dual.variance_gap
#check Dual.equal_width_iff
#check Dual.asymptotic_conversion
#check Dual.asymptotic_gap

end FiniteCV
