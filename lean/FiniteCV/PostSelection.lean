import FiniteCV.OrderedAlgebra

/-! # Selection after cross-validation -/
namespace FiniteCV.PostSelection
open Lean.Grind
variable {F Ω : Type} [OrderedField F] {m : Nat}

def Minimum (r : Fin m → F) (a : Fin m) : Prop := ∀ j, r a ≤ r j

def Winner (r : Fin m → F) (a : Fin m) : Prop :=
  Minimum r a ∧ ∀ j, j < a → r a < r j

structure Gap (r : Fin m → F) (a : Fin m) (δ : F) : Prop where
  pos : 0 < δ
  sep : ∀ j, j ≠ a → r a + δ ≤ r j

def Close (r s : Fin m → F) (δ : F) : Prop :=
  ∀ j, s j - r j < δ / 2 ∧ r j - s j < δ / 2

variable {r s : Fin m → F} {a b : Fin m} {δ : F}

theorem winner_iff (r : Fin m → F) (a : Fin m) :
    Winner r a ↔ (∀ j, j < a → 0 < r j - r a) ∧ (∀ j, a < j → 0 ≤ r j - r a) := by
  constructor
  · rintro ⟨h, g⟩
    exact ⟨fun j hj => by have := g j hj; grind only,
      fun j _ => by have := h j; grind only⟩
  · rintro ⟨h, g⟩
    constructor
    · intro j
      by_cases hj : j < a
      · have := h j hj; grind only
      by_cases ha : a < j
      · have := g j ha; grind only
      have : j = a := by omega
      subst j; exact Std.le_refl _
    · intro j hj; have := h j hj; grind only

theorem winner_exists (n : Nat) (risk : Fin (n+1) → F) : ∃ j, Winner risk j := by
  induction n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro j
      have e : j = 0 := by omega
      subst j; exact Std.le_refl _
    · intro j hj; omega
  | succ n ih =>
    obtain ⟨k, h, g⟩ := ih (fun i => risk i.succ)
    by_cases hz : risk 0 ≤ risk k.succ
    · refine ⟨0, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact Std.le_refl _
        | succ j => exact Std.le_trans hz (h j)
      · intro j hj; exact False.elim (Fin.not_lt_zero j hj)
    · refine ⟨k.succ, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact Std.le_of_lt (Std.not_le.mp hz)
        | succ j => exact h j
      · intro j hj
        cases j using Fin.cases with
        | zero => exact Std.not_le.mp hz
        | succ j => exact g j (Fin.succ_lt_succ_iff.mp hj)

theorem winner_unique (ha : Winner r a) (hb : Winner r b) : a = b := by
  by_cases h : a < b
  · exact False.elim ((Std.not_lt.mpr (ha.1 b)) (hb.2 a h))
  by_cases g : b < a
  · exact False.elim ((Std.not_lt.mpr (hb.1 a)) (ha.2 b g))
  omega

theorem oracle_strict (h : Gap r a δ) (hj : b ≠ a) : r a < r b := by
  have := h.sep b hj; have := h.pos; grind only

theorem switch_gap (h : Gap r a δ) (w : Minimum s b) (ne : b ≠ a) :
    δ ≤ (s a - r a) + (r b - s b) := by
  have := h.sep b ne; have := w a; grind only

theorem switch_threshold (h : Gap r a δ) (w : Minimum s b) (ne : b ≠ a) :
    δ / 2 ≤ s a - r a ∨ δ / 2 ≤ r b - s b := by
  have := switch_gap h w ne
  rw [div_le (by grind only), div_le (by grind only)]
  grind only

theorem perturbed_strict (h : Gap r a δ) (c : Close r s δ) (ne : b ≠ a) :
    s a < s b := by
  have u := (lt_div (by grind only)).mp (c a).1
  have v := (lt_div (by grind only)).mp (c b).2
  have := h.sep b ne
  grind only

theorem winner_lock (h : Gap r a δ) (c : Close r s δ) (w : Minimum s b) : b = a := by
  by_cases e : b = a
  · exact e
  exact False.elim ((Std.not_lt.mpr (w a)) (perturbed_strict h c e))

theorem loss_lock (h : Gap r a δ) (c : Close r s δ) (w : Minimum s b)
    (loss : Fin m → F) : loss b = loss a := congrArg loss (winner_lock h c w)

theorem boundary_tie :
    let R : Fin 2 → Rat := fun j => if j = 0 then 2 else 0
    let S : Fin 2 → Rat := fun _ => 1
    Gap R 1 2 ∧ Winner S 0 ∧ S 1 - R 1 = 2 / 2 ∧ R 0 - S 0 = 2 / 2 := by
  refine ⟨⟨by decide +kernel, ?_⟩, ⟨fun _ => Std.le_refl _, ?_⟩, by decide +kernel, by decide +kernel⟩
  · intro j hj
    have e : j = 0 := by omega
    subst j; decide +kernel
  · intro j hj; omega

def switched (a b : Fin m) : F := if b = a then 0 else 1

theorem switch_indicator (a b : Fin m) : (switched a b : F)^2 = switched a b := by
  unfold switched; split <;> grind only

theorem switch_split (loss : Fin m → F) (a b : Fin m) :
    loss b = loss a + switched a b * (loss b - loss a) := by
  unfold switched; split <;> grind only

theorem switch_square (loss : Fin m → F) (a b : Fin m) :
    (loss b - loss a)^2 = switched a b * (loss b - loss a)^2 := by
  unfold switched; split <;> grind only

theorem refit_switch (full reduced : Fin m → F) (a b : Fin m) :
    full a - reduced b = (full a - reduced a) +
      switched a b * (reduced a - reduced b) := by
  unfold switched; split <;> grind only

variable (P : Law Ω F)

theorem expectation_le {x y : Ω → F} (h : ∀ t, x t ≤ y t) : P.E x ≤ P.E y := by
  have e := P.E_nonneg (x := fun t => y t - x t) (fun t => by have := h t; grind only)
  rw [P.E_sub] at e; grind only

theorem moment_cs (x y : Ω → F) :
    (P.E (fun t => x t * y t))^2 ≤ P.E (fun t => x t^2) * P.E (fun t => y t^2) := by
  have e (i j : Ω) : (x i * y j - y i * x j)^2 =
      x i^2 * y j^2 + y i^2 * x j^2 - 2 * ((x i * y i) * (x j * y j)) := by grind only
  have h := P.E_nonneg (x := fun i => P.E (fun j => (x i * y j - y i * x j)^2))
    (fun _ => P.E_nonneg (fun _ => sq_nonneg _))
  simp only [e, Law.E_sub, Law.E_add, Law.E_mul, Law.E_mul_right] at h
  grind only

theorem covariance_cs (x y : Ω → F) : (P.cov x y)^2 ≤ P.var x * P.var y :=
  moment_cs P (P.center x) (P.center y)

theorem variance_split (x d : Ω → F) :
    P.var (fun t => x t + d t) = P.var x + P.var d + 2 * P.cov x d := by
  simp only [Law.var_eq, Law.cov_eq, square_add, Semiring.mul_assoc, Law.E_add, Law.E_mul]
  grind only

theorem variance_difference (x y : Ω → F) :
    P.var x - P.var y = P.cov (fun t => x t - y t) (fun t => x t + y t) := by
  have e (t : Ω) : (x t - y t) * (x t + y t) = x t^2 - y t^2 := by grind only
  simp only [Law.var_eq, Law.cov_eq, e, Law.E_sub, Law.E_add]
  grind only

variable (loss : Ω → Fin m → F) (pick : Ω → Fin m) (star : Fin m)

def excess (t : Ω) : F := switched star (pick t) * (loss t (pick t) - loss t star)

theorem post_variance :
    P.var (fun t => loss t (pick t)) = P.var (fun t => loss t star) +
      P.var (excess loss pick star) + 2 * P.cov (fun t => loss t star) (excess loss pick star) := by
  rw [← variance_split]
  exact congrArg P.var (funext fun t => switch_split (loss t) star (pick t))

theorem post_variance_cs :
    (P.var (fun t => loss t (pick t)) - P.var (fun t => loss t star) -
      P.var (excess loss pick star))^2 ≤
        4 * (P.var (fun t => loss t star) * P.var (excess loss pick star)) := by
  rw [post_variance]
  have := covariance_cs P (fun t => loss t star) (excess loss pick star)
  have e (u v z : F) : (u + v + 2 * z - u - v)^2 = 4 * z^2 := by grind only
  rw [e]
  exact OrderedRing.mul_le_mul_of_nonneg_left this (by grind only)

theorem gated_variance (x y gate : Ω → F) (M : F)
    (h : ∀ t, (x t - y t)^2 ≤ gate t * M^2) :
    (P.var x - P.var y)^2 ≤ P.E gate * M^2 * P.var (fun t => x t + y t) := by
  rw [variance_difference]
  apply Std.le_trans (covariance_cs P _ _)
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (P.var_nonneg _)
  have he := expectation_le P h
  rw [P.E_mul_right] at he
  rw [P.var_eq]
  have := sq_nonneg (P.E (fun t => x t - y t))
  grind only

theorem switch_moment_cs :
    (P.E (fun t => (loss t (pick t) - loss t star)^2))^2 ≤
      P.E (fun t => switched star (pick t)) *
        P.E (fun t => (loss t (pick t) - loss t star)^4) := by
  have h := moment_cs P (fun t => switched star (pick t))
    (fun t => (loss t (pick t) - loss t star)^2)
  have e (x : F) : (x^2)^2 = x^4 := by grind only
  simp only [← switch_square, switch_indicator, e] at h
  exact h

theorem variance_lock (score : Ω → Fin m → F) (h : Gap r star δ)
    (w : ∀ t, Minimum (score t) (pick t)) (c : ∀ t, Close r (score t) δ) :
    P.var (fun t => loss t (pick t)) = P.var (fun t => loss t star) :=
  congrArg P.var (funext fun t => loss_lock h (c t) (w t) (loss t))

theorem threshold_variance (score : Ω → Fin m → F) (h : Gap r star δ)
    (w : ∀ t, Minimum (score t) (pick t)) (M : F)
    (bound : ∀ t j, (loss t j - loss t star)^2 ≤ M^2)
    [DecidablePred (fun t => Close r (score t) δ)] :
    (P.var (fun t => loss t (pick t)) - P.var (fun t => loss t star))^2 ≤
      P.E (fun t => if Close r (score t) δ then 0 else 1) * M^2 *
        P.var (fun t => loss t (pick t) + loss t star) := by
  apply gated_variance
  intro t
  split
  · next c => rw [loss_lock h c (w t) (loss t)]; grind only
  · rw [Semiring.one_mul]; exact bound t (pick t)

end FiniteCV.PostSelection
