import FiniteCV.OrderedAlgebra

/-! # A dichotomy for randomised trees -/
namespace FiniteCV.TreeDichotomy
open Lean.Grind
variable {Ω F : Type} [OrderedField F] {P : Law Ω F}

def Preserves (P : Law Ω F) (τ : Ω → Ω) : Prop :=
  ∀ f : Ω → F, P.E (fun t => f (τ t)) = P.E f

def Even (τ : Ω → Ω) (x : Ω → F) : Prop := ∀ t, x (τ t) = x t
def Odd (τ : Ω → Ω) (x : Ω → F) : Prop := ∀ t, x (τ t) = -x t
def Sign (x : Ω → F) : Prop := ∀ t, x t ^ 2 = 1

variable {τ : Ω → Ω} {x y : Ω → F}

theorem symmetrize (h : Preserves P τ) (f : Ω → F) :
    P.E (fun t => f t + f (τ t)) = 2 * P.E f := by
  rw [P.E_add, h]; grind only

theorem odd_mean (h : Preserves P τ) (g : Odd τ x) : P.E x = 0 := by
  have e (t : Ω) : x t + x (τ t) = 0 := by rw [g t]; grind only
  have u := symmetrize h x
  simp only [e, Law.E_const] at u
  grind only

theorem odd_even_product (g : Odd τ x) (k : Even τ y) :
    Odd τ (fun t => x t * y t) := by
  intro t; dsimp only; rw [g t, k t]; grind only

theorem odd_cov_zero (h : Preserves P τ) (g : Odd τ x) (k : Even τ y) :
    P.cov x y = 0 := by
  rw [P.cov_eq, odd_mean h (odd_even_product g k), odd_mean h g]
  grind only

/-- The linear score equals the binary Brier loss of a one-point leaf minus the constant 1/2. -/
def linear (a t : F) : F := -(a * t) / 2
def brier (a t : F) : F := ((a - t) / 2)^2

theorem brier_expand {a : F} (ha : a^2 = 1) (t : F) :
    brier a t = 1 / 4 + linear a t + t^2 / 4 := by
  unfold brier linear
  grind only

theorem singleton_loss {a t : F} (ha : a^2 = 1) (ht : t^2 = 1) :
    brier a t = 1 / 2 + linear a t := by
  rw [brier_expand ha, ht]; grind only

theorem singleton_cov (P : Law Ω F) {A B U V : Ω → F}
    (ha : Sign A) (hb : Sign B) (hu : Sign U) (hv : Sign V) :
    P.cov (fun t => brier (A t) (U t)) (fun t => brier (B t) (V t)) =
      P.cov (fun t => linear (A t) (U t)) (fun t => linear (B t) (V t)) := by
  have c {a u : Ω → F} (h : Sign a) (k : Sign u) (t : Ω) :
      P.center (fun s => brier (a s) (u s)) t = P.center (fun s => linear (a s) (u s)) t := by
    simp only [Law.center, singleton_loss (h _) (k _), Law.E_add, Law.E_const]
    grind only
  simp only [Law.cov, c ha hu, c hb hv]

/-- Flips two test points separately. The remaining training data, the splits and the sampling
randomness may stay in `Ω`. -/
structure Pair (P : Law Ω F) where
  A : Ω → F
  B : Ω → F
  left : Ω → Ω
  right : Ω → Ω
  lawL : Preserves P left
  lawR : Preserves P right
  signA : Sign A
  signB : Sign B
  flipA : Odd left A
  keepB : Even left B
  flipB : Odd right B
  keepA : Even right A

variable (D : Pair P)
def Fixed (f : Ω → F) : Prop := Even D.left f ∧ Even D.right f

def scoreL (w u : Ω → F) (t : Ω) : F := linear (D.A t) (w t * D.B t + u t)
def scoreR (v z : Ω → F) (t : Ω) : F := linear (D.B t) (v t * D.A t + z t)

variable {w v u z : Ω → F}

theorem scoreL_mean (hw : Fixed D w) (hu : Fixed D u) :
    P.E (scoreL D w u) = 0 := by
  apply odd_mean D.lawL
  intro t
  unfold scoreL linear
  rw [D.flipA t, D.keepB t, hw.1 t, hu.1 t]
  grind only

theorem scoreR_mean (hv : Fixed D v) (hz : Fixed D z) :
    P.E (scoreR D v z) = 0 := by
  apply odd_mean D.lawR
  intro t
  unfold scoreR linear
  rw [D.flipB t, D.keepA t, hv.2 t, hz.2 t]
  grind only

theorem four_sign {a b : F} (ha : a^2 = 1) (hb : b^2 = 1) (p q r s : F) :
    let f := fun i j => linear i (p * j + r) * linear j (q * i + s)
    (f a b + f (-a) b) + (f a (-b) + f (-a) (-b)) = p * q := by
  dsimp only [linear]
  grind only

theorem pair_cov (hw : Fixed D w) (hu : Fixed D u) (hv : Fixed D v) (hz : Fixed D z) :
    P.cov (scoreL D w u) (scoreR D v z) = P.E (fun t => w t * v t) / 4 := by
  let f := fun t => scoreL D w u t * scoreR D v z t
  let g := fun t => f t + f (D.left t)
  have e (t : Ω) : g t + g (D.right t) = w t * v t := by
    simp only [g, f, scoreL, scoreR, D.flipA _, D.keepB _, D.flipB _, D.keepA _,
      hw.1 _, hw.2 _, hu.1 _, hu.2 _, hv.1 _, hv.2 _, hz.1 _, hz.2 _]
    exact four_sign (D.signA t) (D.signB t) _ _ _ _
  have s := symmetrize D.lawR g
  simp only [e] at s
  rw [show P.E g = 2 * P.E f from symmetrize D.lawL f] at s
  rw [P.cov_eq, scoreL_mean D hw hu, scoreR_mean D hv hz, s]
  change P.E f - 0 * 0 = _
  grind only

theorem pair_lower (hw : Fixed D w) (hu : Fixed D u) (hv : Fixed D v) (hz : Fixed D z)
    (floor : Ω → F) (h : ∀ t, floor t ≤ w t * v t) :
    P.E floor / 4 ≤ P.cov (scoreL D w u) (scoreR D v z) := by
  have e := P.E_nonneg (x := fun t => w t * v t - floor t)
    (fun t => by have := h t; grind only)
  rw [P.E_sub] at e
  rw [pair_cov D hw hu hv hz]
  grind only

theorem pair_positive (hw : Fixed D w) (hu : Fixed D u) (hv : Fixed D v) (hz : Fixed D z)
    (floor : Ω → F) (h : ∀ t, floor t ≤ w t * v t) (hp : 0 < P.E floor) :
    0 < P.cov (scoreL D w u) (scoreR D v z) :=
  Std.lt_of_lt_of_le (div_pos hp (by grind only)) (pair_lower D hw hu hv hz floor h)

theorem perturbed_lower {base full mass err mix : F}
    (h : mass / 4 ≤ base) (d : base - full ≤ err + mix)
    (he : err ≤ mass / 8) (hm : mix < mass / 16) :
    mass / 16 < full := by grind only

/-- For a given query, a leaf either selects the partner or reads the sign of another training
point. The depth index guarantees that every path passes through `d` splits. The choice of the
splits and the other labels may vary with the background data. -/
inductive Tree (Ω F : Type) : Nat → Type where
  | peer : Tree Ω F 0
  | other (label : Ω → F) : Tree Ω F 0
  | split {d : Nat} (test : Ω → Bool) (l r : Tree Ω F d) : Tree Ω F (d+1)

variable {d e : Nat}

def Tree.route : {n : Nat} → Tree Ω F n → Ω → Option F
  | _, .peer, _ => none
  | _, .other f, t => some (f t)
  | _, .split test l r, t => if test t then l.route t else r.route t

def Tree.stable (τ : Ω → Ω) : {n : Nat} → Tree Ω F n → Prop
  | _, .peer => True
  | _, .other f => Even τ f
  | _, .split test l r => (∀ t, test (τ t) = test t) ∧ l.stable τ ∧ r.stable τ

def Tree.binary : {n : Nat} → Tree Ω F n → Prop
  | _, .peer => True
  | _, .other f => Sign f
  | _, .split _ l r => l.binary ∧ r.binary

def Tree.predict (T : Tree Ω F d) (a : Ω → F) (t : Ω) : F := (T.route t).getD (a t)
def Tree.hit (T : Tree Ω F d) (t : Ω) : F := if (T.route t).isNone then 1 else 0
def Tree.rest (T : Tree Ω F d) (t : Ω) : F := (T.route t).getD 0

omit [OrderedField F] in
theorem route_invariant {T : Tree Ω F d} (h : T.stable τ) (t : Ω) :
    T.route (τ t) = T.route t := by
  induction T with
  | peer => rfl
  | other f => exact congrArg some (h t)
  | split test l r hl hr =>
    simp only [Tree.stable] at h
    simp only [Tree.route, h.1 t, hl h.2.1, hr h.2.2]

theorem predict_sign {T : Tree Ω F d} (h : T.binary) (ha : Sign x) : Sign (T.predict x) := by
  intro t
  induction T with
  | peer => exact ha t
  | other f => exact h t
  | split test l r hl hr =>
    simp only [Tree.binary] at h
    unfold Tree.predict
    rw [Tree.route]
    split
    · exact hl h.1
    · exact hr h.2

theorem predict_split (T : Tree Ω F d) (a : Ω → F) (t : Ω) :
    T.predict a t = T.hit t * a t + T.rest t := by
  unfold Tree.predict Tree.hit Tree.rest
  cases T.route t <;> simp only [Option.isNone, Option.getD, ↓reduceIte,
    Bool.false_eq_true, Semiring.one_mul, Semiring.zero_mul, Semiring.add_zero] <;> grind only

def StablePair (T : Tree Ω F d) : Prop := T.stable D.left ∧ T.stable D.right

theorem fixed_leaf {T : Tree Ω F d} (h : StablePair D T) :
    Fixed D T.hit ∧ Fixed D T.rest := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro t <;>
    simp only [Tree.hit, Tree.rest, route_invariant h.1 t, route_invariant h.2 t]

variable {L : Tree Ω F d} {R : Tree Ω F e}

def lossL (T : Tree Ω F d) (t : Ω) : F := brier (D.A t) (T.predict D.B t)
def lossR (T : Tree Ω F d) (t : Ω) : F := brier (D.B t) (T.predict D.A t)

def mutualHit (L : Tree Ω F d) (R : Tree Ω F e) (t : Ω) : F :=
  if (L.route t).isNone && (R.route t).isNone then 1 else 0

theorem mutual_product (L : Tree Ω F d) (R : Tree Ω F e) (t : Ω) :
    mutualHit L R t = L.hit t * R.hit t := by
  unfold mutualHit Tree.hit
  cases (L.route t).isNone <;> cases (R.route t).isNone <;>
    simp [Semiring.one_mul, Semiring.zero_mul]

theorem tree_cov (hl : StablePair D L) (hr : StablePair D R) (bl : L.binary) (br : R.binary) :
    P.cov (lossL D L) (lossR D R) = P.E (mutualHit L R) / 4 := by
  unfold lossL lossR
  rw [singleton_cov P D.signA D.signB (predict_sign bl D.signB) (predict_sign br D.signA)]
  simp only [predict_split, show mutualHit L R = fun t => L.hit t * R.hit t from
    funext (mutual_product L R)]
  exact pair_cov D (fixed_leaf D hl).1 (fixed_leaf D hl).2
    (fixed_leaf D hr).1 (fixed_leaf D hr).2

theorem tree_positive_iff (hl : StablePair D L) (hr : StablePair D R)
    (bl : L.binary) (br : R.binary) :
    0 < P.cov (lossL D L) (lossR D R) ↔ 0 < P.E (mutualHit L R) := by
  rw [tree_cov D hl hr bl br, lt_div (by grind only), Semiring.zero_mul]

theorem odd_tree_zero (h : Preserves P τ) (ha : Even τ D.A) (hb : Even τ D.B)
    (hl : L.stable τ) (hr : R.stable τ) (bl : L.binary) (br : R.binary)
    {orient : Ω → F} (hs : Sign orient) (ho : Odd τ orient) :
    P.cov (fun t => brier (D.A t) (orient t * L.predict D.B t)) (lossR D R) = 0 := by
  have sp := predict_sign bl D.signB
  have sq : Sign (fun t => orient t * L.predict D.B t) := by
    intro t; dsimp only; have := hs t; have := sp t; grind only
  unfold lossR
  rw [singleton_cov P D.signA D.signB sq (predict_sign br D.signA)]
  apply odd_cov_zero h
  · intro t
    simp only [linear, Tree.predict, ha t, hb t, route_invariant hl t, ho t]
    grind only
  · intro t
    simp only [Tree.predict, hb t, ha t, route_invariant hr t]

theorem tree_dichotomy (hl : StablePair D L) (hr : StablePair D R) (bl : L.binary) (br : R.binary)
    (hp : 0 < P.E (mutualHit L R)) (h : Preserves P τ) (ha : Even τ D.A) (hb : Even τ D.B)
    (sl : L.stable τ) (sr : R.stable τ) {orient : Ω → F} (hs : Sign orient) (ho : Odd τ orient) :
    0 < P.cov (lossL D L) (lossR D R) ∧
    P.cov (fun t => brier (D.A t) (orient t * L.predict D.B t)) (lossR D R) = 0 :=
  ⟨(tree_positive_iff D hl hr bl br).mpr hp, odd_tree_zero D h ha hb sl sr bl br hs ho⟩

/-- Sum over all ordered pairs of different folds, normalised by the sample size `n`. -/
def cross {m : Nat} (P : Law Ω F) (n : Nat) (X Y : Fin m → Ω → F) : F :=
  finSum m (fun i => P.cov (X i) (Y i)) / (n : F)

theorem cross_tree {m : Nat} (n : Nat) (pairs : Fin m → Pair P)
    (l : Fin m → Tree Ω F d) (r : Fin m → Tree Ω F e)
    (hl : ∀ i, StablePair (pairs i) (l i)) (hr : ∀ i, StablePair (pairs i) (r i))
    (bl : ∀ i, (l i).binary) (br : ∀ i, (r i).binary) :
    cross P n (fun i => lossL (pairs i) (l i)) (fun i => lossR (pairs i) (r i)) =
      P.E (fun t => finSum m (fun i => mutualHit (l i) (r i) t)) / (n : F) / 4 := by
  unfold cross
  rw [P.E_sum (fun i => mutualHit (l i) (r i))]
  simp only [tree_cov _ (hl _) (hr _) (bl _) (br _), Field.div_eq_mul_inv, finSum_mul_right]
  grind only

theorem cross_zero {m : Nat} (n : Nat) (X Y : Fin m → Ω → F) (rev : Fin m → Ω → Ω)
    (hp : ∀ i, Preserves P (rev i)) (hx : ∀ i, Odd (rev i) (X i))
    (hy : ∀ i, Even (rev i) (Y i)) : cross P n X Y = 0 := by
  simp only [cross, odd_cov_zero (hp _) (hx _) (hy _), finSum_const, Semiring.mul_zero,
    Field.div_eq_mul_inv, Semiring.zero_mul]

def coin {α : Type} (l r : Law α Rat) : Law α Rat :=
  .mix (1/2) (1/2) (by decide +kernel) (by decide +kernel) (by decide +kernel) l r

abbrev Sample := Bool × Bool × Bool
def cube : Law Sample Rat :=
  let row := fun a b => coin (.point (a,b,false)) (.point (a,b,true))
  coin (coin (row false false) (row false true)) (coin (row true false) (row true true))

def bit (a : Bool) : Rat := if a then 1 else -1
def direct (s : Sample) := brier (bit s.1) (bit s.2.1)
def reverseLoss (s : Sample) := brier (bit s.2.1) (bit s.1)
def oriented (s : Sample) := brier (bit s.1) (bit s.2.2 * bit s.2.1)

theorem cube_dichotomy :
    cube.cov direct reverseLoss = 1/4 ∧ cube.cov oriented reverseLoss = 0 ∧
    cube.var oriented = 1/4 ∧ cube.var reverseLoss = 1/4 := by
  decide +kernel

end FiniteCV.TreeDichotomy
