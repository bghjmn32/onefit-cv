import FiniteCV.OrderedAlgebra

/-! # One training step: finite-sample algebra -/
namespace FiniteCV.OneStepNet
open Lean.Grind
variable {F : Type} [OrderedField F] {m n p q r d L b K : Nat}

abbrev Vec (F : Type) (n : Nat) := Fin n → F
abbrev Mat (F : Type) (m n : Nat) := Fin m → Vec F n

def dot (x y : Vec F n) := finSum n (fun i => x i * y i)
def trans (A : Mat F m n) : Mat F n m := fun j i => A i j
def mv (A : Mat F m n) (x : Vec F n) : Vec F m := fun i => dot (A i) x
def mm (A : Mat F m n) (B : Mat F n p) : Mat F m p :=
  fun i j => dot (A i) (trans B j)
def tr (A : Mat F n n) := finSum n (fun i => A i i)

theorem dot_comm (x y : Vec F n) : dot x y = dot y x := by
  simp only [dot, CommSemiring.mul_comm]

theorem mv_mm (A : Mat F m n) (B : Mat F n p) (x : Vec F p) :
    mv (mm A B) x = mv A (mv B x) := by
  funext i
  unfold mv mm dot trans
  simp only [← finSum_mul_right, ← finSum_mul, Semiring.mul_assoc]
  rw [finSum_swap]

theorem mm_assoc (A : Mat F m n) (B : Mat F n p) (C : Mat F p q) :
    mm (mm A B) C = mm A (mm B C) := by
  funext i j
  exact congrFun (mv_mm A B (trans C j)) i

def omitRow (j : Fin L) (g : Mat F L n) : Mat F L n :=
  fun i k => if j = i then 0 else g i k

def top (η : F) (a : Vec F r) (c : Mat F L r) : Vec F r :=
  fun k => a k + η * finSum L (fun i => c i k)

def hidden (η : F) (W : Mat F r d) (v : Mat F L r) (X : Mat F L d) : Mat F r d :=
  fun k l => W k l + η * mm (trans v) X k l

theorem omit_sum (j : Fin L) (f : Vec F L) :
    finSum L (fun i => if j = i then 0 else f i) = finSum L f - f j := by
  have e (i : Fin L) : (if j = i then 0 else f i) =
      f i - (if j = i then f i else 0) := by split <;> grind only
  simp only [e, finSum_sub, finSum_pick]

theorem top_delete (η : F) (a : Vec F r) (c : Mat F L r) (j : Fin L) :
    top η a (omitRow j c) = fun k => top η a c k - η * c j k := by
  funext k
  unfold top omitRow
  rw [omit_sum]; grind only

theorem hidden_delete (η : F) (W : Mat F r d) (v : Mat F L r) (X : Mat F L d) (j : Fin L) :
    hidden η W (omitRow j v) X =
      fun k l => hidden η W v X k l - η * v j k * X j l := by
  funext k l
  have e (i : Fin L) : omitRow j v i k * X i l =
      (if j = i then 0 else v i k * X i l) := by
    unfold omitRow; split <;> grind only
  simp only [hidden, mm, dot, trans, e, omit_sum]
  grind only

theorem preactivation_delete (η : F) (W : Mat F r d) (v : Mat F L r) (X : Mat F L d)
    (j : Fin L) (x : Vec F d) :
    mv (hidden η W (omitRow j v) X) x =
      fun k => mv (hidden η W v X) x k - η * v j k * dot x (X j) := by
  funext k
  rw [hidden_delete, dot_comm x]
  have subMul (a b c : F) : (a - b) * c = a * c - b * c := by grind only
  simp only [mv, dot, subMul, Semiring.mul_assoc, finSum_sub, finSum_mul]

def tangent (η : F) (ψ v : Vec F r) (x y : Vec F d) := η * dot ψ v * dot x y

theorem tangent_delete (η : F) (W : Mat F r d) (v : Mat F L r) (X : Mat F L d)
    (j : Fin L) (x : Vec F d) (ψ : Vec F r) :
    dot ψ (fun k => mv (hidden η W v X) x k - mv (hidden η W (omitRow j v) X) x k) =
      tangent η ψ (v j) x (X j) := by
  rw [preactivation_delete]
  have e (a u w z : F) : a * (u - (u - η * w * z)) = η * (a * w) * z := by grind only
  unfold tangent dot
  simp only [e, finSum_mul_right, finSum_mul]

def shifted (A : Mat F n n) (x : Vec F n) : Vec F n := fun i => x i + mv A x i
def liftSol (U : Mat F n r) (y : Vec F n) (z : Vec F r) : Vec F n :=
  fun i => y i - mv U z i

variable (U V : Mat F n r)

theorem woodbury_project {x y : Vec F n} (h : shifted (mm U (trans V)) x = y) :
    shifted (mm (trans V) U) (mv (trans V) x) = mv (trans V) y ∧
    liftSol U y (mv (trans V) x) = x := by
  subst y
  unfold shifted liftSol
  simp only [mv_mm]
  constructor
  · funext i
    simp only [mv, dot, Semiring.left_distrib, finSum_add]
  · funext i; grind only

theorem woodbury_lift {y : Vec F n} {z : Vec F r}
    (h : shifted (mm (trans V) U) z = mv (trans V) y) :
    mv (trans V) (liftSol U y z) = z ∧ shifted (mm U (trans V)) (liftSol U y z) = y := by
  have e : mv (trans V) (liftSol U y z) = z := by
    funext i
    have hi := congrFun h i
    have mulSub (a b c : F) : a * (b - c) = a * b - a * c := by grind only
    rw [shifted, mv_mm] at hi
    simp only [liftSol, mv, dot, mulSub, finSum_sub] at hi ⊢
    grind only
  refine ⟨e, ?_⟩
  funext i
  rw [shifted, mv_mm, e, liftSol]; grind only

theorem woodbury_iff (x y : Vec F n) :
    shifted (mm U (trans V)) x = y ↔
      ∃ z, shifted (mm (trans V) U) z = mv (trans V) y ∧ liftSol U y z = x := by
  constructor
  · exact fun h => ⟨_, woodbury_project U V h⟩
  · rintro ⟨z, hz, rfl⟩
    exact (woodbury_lift U V hz).2

theorem woodbury_inverse (S : Mat F r r)
    (right : ∀ z, shifted (mm (trans V) U) (mv S z) = z)
    (left : ∀ z, mv S (shifted (mm (trans V) U) z) = z) (y : Vec F n) :
    let inv := fun x => liftSol U x (mv S (mv (trans V) x))
    shifted (mm U (trans V)) (inv y) = y ∧ inv (shifted (mm U (trans V)) y) = y := by
  have h := woodbury_project U V (x := y) rfl
  refine ⟨(woodbury_lift U V (y := y) (right _)).2, ?_⟩
  dsimp only
  rw [← h.1, left, h.2]

theorem tr_mm_comm (A : Mat F m n) (B : Mat F n m) :
    tr (mm A B) = tr (mm B A) := by
  unfold tr mm dot trans
  rw [finSum_swap]
  simp only [CommSemiring.mul_comm]

def moment (ψ v : Mat F b r) : Mat F r r :=
  fun k l => mean (fun i => ψ i k * v i l)

def pair (ψ v χ w : Mat F b r) (i j : Fin b) : F :=
  dot (ψ i) (w j) * dot (χ j) (v i)

theorem pair_trace (hb : 0 < b) (ψ v χ w : Mat F b r) :
    finSum b (fun i => finSum b (pair ψ v χ w i)) =
      (b : F)^2 * tr (mm (moment ψ v) (moment χ w)) := by
  have scale (A B : Mat F b r) (k l : Fin r) :
      mm (trans A) B k l = (b : F) * moment A B k l := by
    rw [CommSemiring.mul_comm, moment, mean_times hb]; rfl
  calc
    _ = tr (mm (mm v (trans χ)) (mm w (trans ψ))) := by
      apply finSum_congr
      intro i
      apply finSum_congr
      intro j
      change dot (ψ i) (w j) * dot (χ j) (v i) = dot (v i) (χ j) * dot (w j) (ψ i)
      rw [dot_comm (ψ i), dot_comm (χ j), CommSemiring.mul_comm]
    _ = tr (mm (mm (trans ψ) v) (mm (trans χ) w)) := by
      rw [← mm_assoc, tr_mm_comm, ← mm_assoc, ← mm_assoc, mm_assoc (mm (trans ψ) v)]
    _ = _ := by
      unfold tr
      rw [← finSum_mul]
      apply finSum_congr
      intro k
      unfold mm dot trans
      rw [← finSum_mul]
      apply finSum_congr
      intro l
      change mm (trans ψ) v k l * mm (trans χ) w l k = _
      rw [scale, scale]; grind only

/-- `K` folds of `b` samples each, written as a field element so that it can be used directly in
coefficients. -/
def trainSize (K b : F) := (K - 1) * b

theorem fold_scale {k B : F} (hk : 1 < k) (hb : 0 < B) (τ D : F) :
    (τ / trainSize k B)^2 * D / (k * B) * B^2 =
      τ^2 * (D / trainSize k B) / (k * (k - 1)) := by
  have h1 : 0 < k - 1 := by grind only
  have h2 : 0 < k := by grind only
  have hL := nz (OrderedRing.mul_pos h1 hb)
  have hn := nz (OrderedRing.mul_pos h2 hb)
  have hK := nz (OrderedRing.mul_pos h2 h1)
  unfold trainSize
  rw [eq_div hK]
  have e := Field.div_mul_cancel hL (x := τ)
  have f := Field.div_mul_cancel hL (x := D)
  grind only

/-- Ordered sum over different folds, i.e. the total sum minus the diagonal. -/
def off (A : Mat F K K) := finSum K (fun t => finSum K (fun s => A t s)) - tr A

theorem off_linear (a c : F) (A B : Mat F K K) :
    off (fun t s => a * A t s + c * B t s) = a * off A + c * off B := by
  simp only [off, tr, finSum_add, finSum_mul]
  grind only

variable (ψ : Fin K → Mat F b r) (v : Fin K → Fin K → Mat F b r)

def blockTrace (t s : Fin K) :=
  tr (mm (moment (ψ t) (v t s)) (moment (ψ s) (v s t)))

def blockPairs (t s : Fin K) :=
  finSum b (fun i => finSum b (pair (ψ t) (v t s) (ψ s) (v s t) i))

def correction (τ D : F) :=
  τ^2 * (D / trainSize (K : F) (b : F)) / ((K : F) * ((K : F) - 1)) *
    off (blockTrace ψ v)

theorem correction_pairs (hK : 2 ≤ K) (hb : 0 < b) (τ D : F) :
    (τ / trainSize (K : F) (b : F))^2 * D / ((K : F) * (b : F)) *
      off (blockPairs ψ v) = correction ψ v τ D := by
  have e (t s : Fin K) : blockPairs ψ v t s = (b : F)^2 * blockTrace ψ v t s :=
    pair_trace hb _ _ _ _
  have f : off (blockPairs ψ v) = (b : F)^2 * off (blockTrace ψ v) := by
    simp only [off, tr, e, finSum_mul]
    grind only
  rw [f, ← Semiring.mul_assoc, fold_scale (cast_gt_one hK) (cast_pos hb)]
  rfl

variable (X : Fin K → Mat F b d)

/-- Product of the tangent proxies of the two directions, each with its own training fold. -/
def proxyBlock (η : F) (t s : Fin K) :=
  finSum b (fun i => finSum b (fun j =>
    tangent η (ψ t i) (v s t j) (X t i) (X s j) *
    tangent η (ψ s j) (v t s i) (X s j) (X t i)))

/-- Uses `(XᵢᵀXⱼ)² - d` for `d Rᵢⱼ`, which avoids dividing by `d`. -/
def remainder (t s : Fin K) :=
  finSum b (fun i => finSum b (fun j =>
    pair (ψ t) (v t s) (ψ s) (v s t) i j *
      (dot (X t i) (X s j) ^ 2 - (d : F))))

theorem proxy_block_split (η : F) (t s : Fin K) :
    proxyBlock ψ v X η t s =
      η^2 * (d : F) * blockPairs ψ v t s + η^2 * remainder ψ v X t s := by
  unfold proxyBlock blockPairs remainder
  simp only [← finSum_mul, ← finSum_add]
  apply finSum_congr
  intro i
  apply finSum_congr
  intro j
  unfold tangent pair
  rw [dot_comm (X s j) (X t i)]
  grind only

def proxyQ (τ : F) :=
  off (proxyBlock ψ v X (τ / trainSize (K : F) (b : F))) / ((K : F) * (b : F))

def traceError (τ : F) :=
  (τ / trainSize (K : F) (b : F))^2 * off (remainder ψ v X) / ((K : F) * (b : F))

theorem proxy_decomposition (hK : 2 ≤ K) (hb : 0 < b) (τ : F) :
    proxyQ ψ v X τ = correction ψ v τ (d : F) + traceError ψ v X τ := by
  unfold proxyQ traceError
  rw [show proxyBlock ψ v X (τ / trainSize (K : F) (b : F)) = _ from
        funext (fun t => funext (proxy_block_split ψ v X _ t)),
      off_linear, ← correction_pairs ψ v hK hb]
  grind only

/-- The average of the within-fold sample variances and the estimator without retraining. -/
def within (e : Mat F K b) :=
  mean (fun t => finSum b (fun i => (e t i - mean (e t))^2) / ((b : F) - 1))

def varianceTrace (e : Mat F K b) (τ D : F) := within e + correction ψ v τ D

theorem variance_trace (hK : 2 ≤ K) (hb : 2 ≤ b) (e : Mat F K b) (τ D : F) :
    varianceTrace ψ v e τ D =
      mean (fun t => (finSum b (fun i => e t i ^ 2) - (b : F) * mean (e t)^2) /
        ((b : F) - 1)) +
      (τ / trainSize (K : F) (b : F))^2 * D / ((K : F) * (b : F)) *
        off (blockPairs ψ v) := by
  have hb' : 0 < b := by omega
  simp only [varianceTrace, within, scatter_identity hb', correction_pairs ψ v hK hb']

end FiniteCV.OneStepNet
