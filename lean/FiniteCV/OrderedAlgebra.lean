/-! # Exact ordered fields, finite sums and finite probability laws -/
namespace FiniteCV

open Lean.Grind

/-- The `Field` class of the core library provides a commutative ring with inverses of nonzero
elements; this structure adds a linear order compatible with addition and multiplication. -/
structure OrderedField (F : Type) extends Field F, LE F, LT F where
  linear : Std.IsLinearOrder F
  lawful : Std.LawfulOrderLT F
  ordered : @OrderedRing F _ _ _ linear.toIsPreorder

attribute [class] OrderedField
instance {F : Type} [o : OrderedField F] : Field F := o.toField
instance {F : Type} [o : OrderedField F] : LE F := o.toLE
instance {F : Type} [o : OrderedField F] : LT F := o.toLT
instance {F : Type} [o : OrderedField F] : Std.IsLinearOrder F := o.linear
instance {F : Type} [o : OrderedField F] : Std.LawfulOrderLT F := o.lawful
instance {F : Type} [o : OrderedField F] : OrderedRing F := o.ordered
instance {F : Type} [OrderedField F] : NatCast F := Semiring.natCast

/-- The concrete model on the exact rational numbers. -/
instance RatInst : OrderedField Rat where
  toField := inferInstance
  toLE := inferInstance
  toLT := inferInstance
  linear := inferInstance
  lawful := inferInstance
  ordered := inferInstance

variable {F : Type} [OrderedField F]

theorem orderedField_inhabited : Nonempty (OrderedField Rat) := ⟨RatInst⟩

theorem sq_nonneg (x : F) : 0 ≤ x ^ 2 := OrderedRing.sq_nonneg

theorem nz {x : F} (h : 0 < x) : x ≠ 0 := (Std.ne_of_lt h).symm

theorem cast_strict {m n : Nat} (h : m < n) : (m : F) < (n : F) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Semiring.natCast_succ]
    by_cases he : m = n
    · subst m; grind only
    · have := ih (by omega); grind only

theorem cast_pos {n : Nat} (h : 0 < n) : 0 < (n : F) := by
  simpa only [Semiring.natCast_zero] using cast_strict (F := F) h

theorem cast_gt_one {n : Nat} (h : 2 ≤ n) : 1 < (n : F) := by
  simpa only [Semiring.natCast_one] using cast_strict (F := F) (show 1 < n from h)

theorem mul_le_cancel {a b d : F} (hd : 0 < d) : a * d ≤ b * d ↔ a ≤ b := by
  constructor
  · intro h
    apply Std.not_lt.mp
    intro ht
    exact (Std.not_lt.mpr h) (OrderedRing.mul_lt_mul_of_pos_right ht hd)
  · exact fun h => OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hd)

theorem mul_lt_cancel {a b d : F} (hd : 0 < d) : a * d < b * d ↔ a < b := by
  rw [← Std.not_le, mul_le_cancel hd, Std.not_le]

theorem div_le {a b d : F} (hd : 0 < d) : a / d ≤ b ↔ a ≤ b * d := by
  rw [← mul_le_cancel hd, Field.div_mul_cancel (nz hd)]

theorem le_div {a b d : F} (hd : 0 < d) : a ≤ b / d ↔ a * d ≤ b := by
  rw [← mul_le_cancel hd, Field.div_mul_cancel (nz hd)]

theorem div_lt {a b d : F} (hd : 0 < d) : a / d < b ↔ a < b * d := by
  rw [← Std.not_le, le_div hd, Std.not_le]

theorem lt_div {a b d : F} (hd : 0 < d) : a < b / d ↔ a * d < b := by
  rw [← Std.not_le, div_le hd, Std.not_le]

theorem div_pos {a d : F} (ha : 0 < a) (hd : 0 < d) : 0 < a / d := by
  rw [lt_div hd, Semiring.zero_mul]; exact ha

theorem div_nonneg {a d : F} (ha : 0 ≤ a) (hd : 0 < d) : 0 ≤ a / d := by
  rw [le_div hd, Semiring.zero_mul]; exact ha

theorem div_cross {a b c d : F} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [lt_div hd, ← mul_lt_cancel hb]
  have e : a / b * d * b = a * d := by have := nz hb; grind only
  rw [e]

theorem eq_div {a b c : F} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by grind only

/-- Takes out the zeroth term and recurses on the remaining indices. -/
def finSum : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n+1, f => f 0 + finSum n (fun i => f i.succ)

variable {n m : Nat}

theorem finSum_congr {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := congrArg (finSum n) (funext h)

theorem finSum_add (f g : Fin n → F) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, Semiring.add_zero]
  | succ n ih => simp only [finSum, ih]; grind only

theorem finSum_sub (f g : Fin n → F) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp only [finSum]; grind only
  | succ n ih => simp only [finSum, ih]; grind only

theorem finSum_mul (a : F) (f : Fin n → F) :
    finSum n (fun i => a * f i) = a * finSum n f := by
  induction n with
  | zero => simp only [finSum, Semiring.mul_zero]
  | succ n ih => simp only [finSum, ih, Semiring.left_distrib]

theorem finSum_mul_right (f : Fin n → F) (a : F) :
    finSum n (fun i => f i * a) = finSum n f * a := by
  simp only [CommSemiring.mul_comm _ a, finSum_mul]

theorem finSum_const (n : Nat) (a : F) :
    finSum n (fun _ => a) = (n : F) * a := by
  induction n with
  | zero => simp only [finSum, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih => rw [finSum, ih, Semiring.natCast_succ]; grind only

theorem finSum_swap (f : Fin n → Fin m → F) :
    finSum n (fun i => finSum m (f i)) = finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero => simp only [finSum, finSum_const, Semiring.mul_zero]
  | succ n ih =>
    simp only [finSum, finSum_add]
    rw [ih (fun i => f i.succ)]

theorem finSum_nonneg {f : Fin n → F} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    rw [finSum]
    have := ih (f := fun i => f i.succ) (fun i => h i.succ)
    have := h 0
    grind only

theorem finSum_pick (i : Fin n) (f : Fin n → F) :
    finSum n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [finSum, ↓reduceIte, Ne.symm (Fin.succ_ne_zero _), finSum_const,
        Semiring.mul_zero, Semiring.add_zero]
    | succ i =>
      simp only [finSum, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      rw [Semiring.add_comm, Semiring.add_zero]
      exact ih i (fun j => f j.succ)

theorem finSum_product (f : Fin n → F) (g : Fin m → F) :
    finSum n (fun i => finSum m (fun j => f i * g j)) = finSum n f * finSum m g := by
  simp only [finSum_mul, finSum_mul_right]

theorem square_add (a b : F) : (a + b)^2 = a^2 + b^2 + 2 * a * b := by grind only

theorem square_sub (a b : F) : (a - b)^2 = a^2 + b^2 - 2 * a * b := by grind only

theorem sum_square_sub (x y : Fin n → F) :
    finSum n (fun i => (x i - y i)^2) =
      finSum n (fun i => x i ^ 2) + finSum n (fun i => y i ^ 2)
        - 2 * finSum n (fun i => x i * y i) := by
  simp only [square_sub, Semiring.mul_assoc, finSum_sub, finSum_add, finSum_mul]

theorem lagrange_identity (x y : Fin n → F) :
    finSum n (fun i => finSum n (fun j => (x i * y j - y i * x j)^2)) =
      2 * (finSum n (fun i => x i^2) * finSum n (fun i => y i^2)
        - (finSum n (fun i => x i * y i))^2) := by
  have e (i j : Fin n) : (x i * y j - y i * x j)^2 =
      (x i)^2 * (y j)^2 + (y i)^2 * (x j)^2 - 2 * ((x i * y i) * (x j * y j)) := by
    grind only
  simp only [e, finSum_sub, finSum_add, finSum_mul, finSum_mul_right]
  grind only

theorem cauchy_schwarz (x y : Fin n → F) :
    (finSum n (fun i => x i * y i))^2 ≤
      finSum n (fun i => x i^2) * finSum n (fun i => y i^2) := by
  have h := finSum_nonneg (f := fun i => finSum n (fun j => (x i * y j - y i * x j)^2))
    (fun _ => finSum_nonneg (fun _ => sq_nonneg _))
  rw [lagrange_identity] at h
  grind only

def mean (x : Fin n → F) : F := finSum n x / (n : F)

theorem mean_times (hn : 0 < n) (x : Fin n → F) : mean x * (n : F) = finSum n x :=
  Field.div_mul_cancel (nz (cast_pos hn))

theorem mean_const (hn : 0 < n) (a : F) : mean (fun _ : Fin n => a) = a := by
  rw [mean, finSum_const, CommSemiring.mul_comm]
  exact ((eq_div (nz (cast_pos hn))).mpr rfl).symm

theorem mean_sub (x y : Fin n → F) :
    mean (fun i => x i - y i) = mean x - mean y := by
  unfold mean
  rw [finSum_sub]; grind only

theorem sum_centered (hn : 0 < n) (x : Fin n → F) :
    finSum n (fun i => x i - mean x) = 0 := by
  rw [finSum_sub, finSum_const, CommSemiring.mul_comm, mean_times hn]
  grind only

theorem scatter_identity (hn : 0 < n) (x : Fin n → F) :
    finSum n (fun i => (x i - mean x)^2) =
      finSum n (fun i => x i^2) - (n : F) * (mean x)^2 := by
  rw [sum_square_sub x (fun _ => mean x), finSum_const, finSum_mul_right, ← mean_times hn x]
  grind only

theorem mean_square_identity (hn : 0 < n) (x : Fin n → F) :
    mean (fun i => (x i - mean x)^2) = mean (fun i => x i^2) - (mean x)^2 := by
  rw [mean, scatter_identity hn]
  unfold mean
  have := nz (cast_pos (F := F) hn)
  grind only

theorem mean_square_le (hn : 0 < n) (x : Fin n → F) :
    (mean x)^2 ≤ mean (fun i => x i^2) := by
  have h : 0 ≤ mean (fun i => (x i - mean x)^2) :=
    div_nonneg (finSum_nonneg (fun _ => sq_nonneg _)) (cast_pos hn)
  rw [mean_square_identity hn] at h
  grind only

/-- A finite probability tree. Branch weights may be zero, so degenerate laws are included. -/
inductive Law (Ω : Type) (F : Type) [OrderedField F] where
  | point (x : Ω)
  | mix (p q : F) (hp : 0 ≤ p) (hq : 0 ≤ q) (unit : p + q = 1)
      (left right : Law Ω F)

namespace Law
variable {Ω : Type}

def E : Law Ω F → (Ω → F) → F
  | .point x, f => f x
  | .mix p q _ _ _ l r, f => p * l.E f + q * r.E f

variable (P : Law Ω F)

theorem E_const (a : F) : P.E (fun _ => a) = a := by
  induction P with
  | point => rfl
  | mix p q hp hq hu l r hl hr => rw [E, hl, hr, ← Semiring.right_distrib, hu, Semiring.one_mul]

theorem E_add (x y : Ω → F) : P.E (fun t => x t + y t) = P.E x + P.E y := by
  induction P with
  | point => rfl
  | mix _ _ _ _ _ _ _ hl hr => simp only [E, hl, hr]; grind only

theorem E_sub (x y : Ω → F) : P.E (fun t => x t - y t) = P.E x - P.E y := by
  induction P with
  | point => rfl
  | mix _ _ _ _ _ _ _ hl hr => simp only [E, hl, hr]; grind only

theorem E_mul (a : F) (x : Ω → F) : P.E (fun t => a * x t) = a * P.E x := by
  induction P with
  | point => rfl
  | mix _ _ _ _ _ _ _ hl hr => simp only [E, hl, hr]; grind only

theorem E_mul_right (x : Ω → F) (a : F) : P.E (fun t => x t * a) = P.E x * a := by
  simp only [CommSemiring.mul_comm _ a, E_mul]

theorem E_div (x : Ω → F) (a : F) : P.E (fun t => x t / a) = P.E x / a := by
  simp only [Field.div_eq_mul_inv, E_mul_right]

theorem E_sum (x : Fin n → Ω → F) :
    P.E (fun t => finSum n (fun i => x i t)) = finSum n (fun i => P.E (x i)) := by
  induction n with
  | zero => exact P.E_const 0
  | succ n ih =>
    simp only [finSum, E_add]
    rw [ih (fun i => x i.succ)]

theorem E_nonneg {x : Ω → F} (h : ∀ t, 0 ≤ x t) : 0 ≤ P.E x := by
  induction P with
  | point t => exact h t
  | mix p q hp hq _ l r hl hr =>
    rw [E]
    have := OrderedRing.mul_nonneg hp hl
    have := OrderedRing.mul_nonneg hq hr
    grind only

def center (x : Ω → F) (t : Ω) : F := x t - P.E x
def cov (x y : Ω → F) : F := P.E (fun t => P.center x t * P.center y t)
def var (x : Ω → F) : F := P.E (fun t => (P.center x t)^2)

theorem E_center (x : Ω → F) : P.E (P.center x) = 0 := by
  unfold center
  rw [E_sub, E_const]; grind only

theorem var_nonneg (x : Ω → F) : 0 ≤ P.var x :=
  P.E_nonneg (fun _ => sq_nonneg _)

theorem cov_self (x : Ω → F) : P.cov x x = P.var x := by
  simp only [cov, var, Semiring.pow_two]

theorem cov_comm (x y : Ω → F) : P.cov x y = P.cov y x := by
  unfold cov
  simp only [CommSemiring.mul_comm]

theorem cov_eq (x y : Ω → F) : P.cov x y = P.E (fun t => x t * y t) - P.E x * P.E y := by
  have e (t : Ω) : P.center x t * P.center y t =
      x t * y t - x t * P.E y - P.E x * y t + P.E x * P.E y := by
    unfold center; grind only
  simp only [cov, e, E_add, E_sub, E_mul_right, E_mul, E_const]
  grind only

theorem var_eq (x : Ω → F) : P.var x = P.E (fun t => (x t)^2) - (P.E x)^2 := by
  rw [← cov_self, cov_eq]; simp only [Semiring.pow_two]

theorem var_add_const (a : F) (x : Ω → F) : P.var (fun t => a + x t) = P.var x := by
  have e (t : Ω) : P.center (fun u => a + x u) t = P.center x t := by
    simp only [center, E_add, E_const]; grind only
  simp only [var, e]

theorem var_div (x : Ω → F) (a : F) : P.var (fun t => x t / a) = P.var x / a^2 := by
  have e (t : Ω) : (x t / a)^2 = (x t)^2 / a^2 := by
    simp only [Semiring.pow_two, Field.div_eq_mul_inv, Field.inv_mul]; grind only
  rw [var_eq, var_eq]
  simp only [e, E_div]
  simp only [Semiring.pow_two, Field.div_eq_mul_inv, Field.inv_mul]
  grind only

/-- Attaches a probability tree to every leaf, which gives the composed law. -/
def bind {A B : Type} : Law A F → (A → Law B F) → Law B F
  | .point a, k => k a
  | .mix p q hp hq hu l r, k => .mix p q hp hq hu (l.bind k) (r.bind k)

theorem E_bind {A B : Type} (P : Law A F) (k : A → Law B F) (f : B → F) :
    (P.bind k).E f = P.E (fun a => (k a).E f) := by
  induction P with
  | point => rfl
  | mix _ _ _ _ _ _ _ hl hr => simp only [bind, E, hl, hr]

end Law

#check RatInst
#check orderedField_inhabited
#check sq_nonneg
#check finSum_swap
#check lagrange_identity
#check cauchy_schwarz
#check mean_square_identity
#check Law.E_sum
#check Law.cov_eq

end FiniteCV
