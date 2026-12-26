import FiniteCV.VarianceDecomposition

/-! # Control variates under sampling designs without replacement -/
namespace FiniteCV

open Lean.Grind
variable {F : Type} [OrderedField F] {Ω : Type} {K : Nat}

namespace Sampling
variable {M m : Nat}

def residual (D proxy : Fin M → F) (i : Fin M) : F := D i - proxy i
def centered (x : Fin M → F) (i : Fin M) : F := x i - mean x
def popVar (x : Fin M → F) : F := mean (fun i => (centered x i)^2)

theorem decomposition (D proxy : Fin M → F) :
    mean D = mean proxy + mean (residual D proxy) := by
  unfold residual
  rw [mean_sub]; grind only

theorem popVar_const (hM : 0 < M) {x : Fin M → F} {a : F} (h : ∀ i, x i = a) :
    popVar x = 0 := by
  unfold popVar centered
  rw [show x = (fun _ => a) from funext h, mean_const hM, mean_const hM]
  grind only

def inclusion (S : Ω → Fin M → Bool) (i : Fin M) (t : Ω) : F := if S t i then 1 else 0
def pi₁ (M m : Nat) : F := (m : F) / (M : F)
def pi₂ (M m : Nat) : F :=
  ((m : F) * ((m : F) - 1)) / ((M : F) * ((M : F) - 1))

/-- A sampling design without replacement, with subsets represented by Boolean values. Sample
size and first- and second-order inclusion probabilities are given; every design that satisfies
these conditions is allowed. -/
structure Design (P : Law Ω F) (S : Ω → Fin M → Bool) (m : Nat) : Prop where
  population : 2 ≤ M
  positive : 1 ≤ m
  fits : m ≤ M
  size : ∀ t, finSum M (fun i => inclusion S i t) = (m : F)
  first : ∀ i, P.E (inclusion S i) = pi₁ M m
  second : ∀ i j, i ≠ j → P.E (fun t => inclusion S i t * inclusion S j t) = pi₂ M m

def raw (S : Ω → Fin M → Bool) (m : Nat) (x : Fin M → F) (t : Ω) : F :=
  weighted x (inclusion S) t / (m : F)

def difference (S : Ω → Fin M → Bool) (m : Nat) (D proxy : Fin M → F) (t : Ω) : F :=
  mean proxy + raw S m (residual D proxy) t

theorem inclusion_idempotent (S : Ω → Fin M → Bool) (i : Fin M) (t : Ω) :
    inclusion S i t * inclusion S i t = (inclusion S i t : F) := by
  unfold inclusion
  split <;> grind only

theorem coefficient_identity (hM : 2 ≤ M) (hm : 1 ≤ m) (q : F) :
    (pi₁ M m - pi₂ M m) * q / (m : F)^2 =
      ((M : F) - (m : F)) / ((M : F) - 1) * ((q / (M : F)) / (m : F)) := by
  have hp := cast_gt_one (F := F) hM
  have hn := nz (cast_pos (F := F) (show 0 < m from hm))
  have hd : (M : F) - 1 ≠ 0 := by grind only
  unfold pi₁ pi₂
  simp only [Semiring.pow_two, Field.div_eq_mul_inv, Field.inv_mul]
  grind only

namespace Design
variable {P : Law Ω F} {S : Ω → Fin M → Bool} (A : Design P S m)
include A

theorem pop_pos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) A.population

theorem inclusion_kernel (i j : Fin M) :
    P.E (fun t => inclusion S i t * inclusion S j t) = compound (pi₁ M m) (pi₂ M m) i j := by
  unfold compound
  split
  · subst j
    simp only [inclusion_idempotent, A.first]
  · exact A.second i j ‹_›

theorem raw_unbiased (x : Fin M → F) : P.E (raw S m x) = mean x := by
  unfold raw weighted
  simp only [Law.E_div, Law.E_sum, Law.E_mul, A.first, finSum_mul_right]
  unfold pi₁ mean
  have := nz (cast_pos (F := F) (show 0 < m from A.positive))
  grind only

theorem difference_unbiased (D proxy : Fin M → F) :
    P.E (difference S m D proxy) = mean D := by
  unfold difference
  rw [P.E_add, P.E_const, A.raw_unbiased]
  exact (decomposition D proxy).symm

theorem center_raw (x : Fin M → F) (t : Ω) :
    P.center (raw S m x) t = raw S m (centered x) t := by
  rw [Law.center, A.raw_unbiased]
  unfold raw weighted centered
  simp only [show ∀ a b c : F, (a - b) * c = a*c - b*c from by intros; grind only,
    finSum_sub, finSum_mul, A.size]
  have := nz (cast_pos (F := F) (show 0 < m from A.positive))
  grind only

theorem centered_second (x : Fin M → F) :
    P.E (fun t => (weighted (centered x) (inclusion S) t)^2) =
      (pi₁ M m - pi₂ M m) * finSum M (fun i => (centered x i)^2) := by
  have h : finSum M (centered x) = 0 := sum_centered A.pop_pos x
  simp only [Law.weighted_second, A.inclusion_kernel, quad_compound, h]
  grind only

theorem raw_variance (x : Fin M → F) :
    P.var (raw S m x) = ((M : F) - (m : F)) / ((M : F) - 1) * (popVar x / (m : F)) := by
  have e (z : F) : (z / (m : F))^2 = z^2 / (m : F)^2 := by
    simp only [Semiring.pow_two, Field.div_eq_mul_inv, Field.inv_mul]; grind only
  unfold Law.var
  simp only [A.center_raw]
  unfold raw
  simp only [e, Law.E_div, A.centered_second]
  exact coefficient_identity A.population A.positive _

theorem difference_variance (D proxy : Fin M → F) :
    P.var (difference S m D proxy) =
      ((M : F) - (m : F)) / ((M : F) - 1) * (popVar (residual D proxy) / (m : F)) := by
  unfold difference
  rw [P.var_add_const, A.raw_variance]

theorem constant_residual (D proxy : Fin M → F) (a : F)
    (h : ∀ i, residual D proxy i = a) : P.var (difference S m D proxy) = 0 := by
  rw [A.difference_variance, popVar_const A.pop_pos h]; grind only

theorem census (D proxy : Fin M → F) (h : m = M) : P.var (difference S m D proxy) = 0 := by
  rw [A.difference_variance, h]; grind only

theorem strict_reduction (D proxy : Fin M → F) (hm : m < M)
    (h : popVar (residual D proxy) < popVar D) :
    P.var (difference S m D proxy) < P.var (raw S m D) := by
  have hm' := cast_pos (F := F) (show 0 < m from A.positive)
  have hM := cast_gt_one (F := F) A.population
  have hlt := cast_strict (F := F) hm
  have hcoef := div_pos (show 0 < (M : F) - (m : F) by grind only)
    (show 0 < (M : F) - 1 by grind only)
  rw [A.difference_variance, A.raw_variance]
  apply OrderedRing.mul_lt_mul_of_pos_left _ hcoef
  rw [div_cross hm' hm', mul_lt_cancel hm']
  exact h

end Design

/-- Allows the empty sample and a population of a single element, so that induction on the size
of the population is possible. -/
structure Draw (M m : Nat) (F : Type) [OrderedField F] where
  space : Type
  law : Law space F
  flags : space → Fin M → Bool
  count : ∀ t, finSum M (fun i => inclusion flags i t) = (m : F)
  one : ∀ i, law.E (inclusion flags i) = pi₁ M m
  two : ∀ i j, i ≠ j → law.E (fun t => inclusion flags i t * inclusion flags j t) = pi₂ M m

namespace Draw

def empty (M : Nat) (F : Type) [OrderedField F] : Draw M 0 F where
  space := Unit
  law := .point ()
  flags := fun _ _ => false
  count := by
    intro t; simp only [inclusion, Bool.false_eq_true, ↓reduceIte, finSum_const,
      Semiring.natCast_zero, Semiring.mul_zero]
  one := by
    intro i
    simp only [Law.E, inclusion, Bool.false_eq_true, ↓reduceIte, pi₁, Semiring.natCast_zero,
      Field.div_eq_mul_inv, Semiring.zero_mul]
  two := by
    intro i j _
    simp only [Law.E, inclusion, Bool.false_eq_true, ↓reduceIte, pi₂, Semiring.natCast_zero,
      Field.div_eq_mul_inv, Semiring.zero_mul]

theorem distinct_size {i j : Fin M} (h : i ≠ j) : 2 ≤ M := by omega

def full (M : Nat) (F : Type) [OrderedField F] : Draw M M F where
  space := Unit
  law := .point ()
  flags := fun _ _ => true
  count := by intro t; simp only [inclusion, ↓reduceIte, finSum_const, Semiring.mul_one]
  one := by
    intro i
    have := nz (cast_pos (F := F) (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    simp only [Law.E, inclusion, ↓reduceIte, pi₁]
    grind only
  two := by
    intro i j h
    have hp := cast_gt_one (F := F) (distinct_size h)
    have hd := nz (OrderedRing.mul_pos (show (0 : F) < M by grind only)
      (show 0 < (M : F) - 1 by grind only))
    simp only [Law.E, inclusion, ↓reduceIte, pi₂, Semiring.one_mul]
    exact (eq_div hd).mpr (Semiring.one_mul _)

variable (A : Draw M m F) (B : Draw M (m+1) F)

/-- Decides first whether the first element is included and then samples from the rest of the
population. -/
def extend : A.space ⊕ B.space → Fin (M+1) → Bool
  | .inl t => Fin.cases true (A.flags t)
  | .inr t => Fin.cases false (B.flags t)

theorem extend_size (t : A.space ⊕ B.space) :
    finSum (M+1) (fun i => inclusion (extend A B) i t) = ((m+1 : Nat) : F) := by
  cases t with
  | inl t =>
    rw [finSum, Semiring.natCast_succ]
    change 1 + finSum M (fun i => inclusion A.flags i t) = _
    rw [A.count, Semiring.add_comm]
  | inr t =>
    rw [finSum]
    change 0 + finSum M (fun i => inclusion B.flags i t) = _
    rw [B.count, Semiring.add_comm, Semiring.add_zero]

def mixLaw (h : m < M) : Law (A.space ⊕ B.space) F :=
  let p := pi₁ (F := F) (M+1) (m+1)
  have hd := cast_pos (F := F) (show 0 < M+1 by omega)
  have hp : 0 ≤ p := div_nonneg (Std.le_of_lt (cast_pos (by omega))) hd
  have hp' : p < 1 := (div_lt hd).mpr (by rw [Semiring.one_mul]; exact cast_strict (by omega))
  .mix p (1 - p) hp (by grind only) (by grind only)
    (A.law.bind (fun t => .point (.inl t))) (B.law.bind (fun t => .point (.inr t)))

theorem mix_E (h : m < M) (f : A.space ⊕ B.space → F) :
    (mixLaw A B h).E f = pi₁ (M+1) (m+1) * A.law.E (fun t => f (.inl t))
       + (1 - pi₁ (M+1) (m+1)) * B.law.E (fun t => f (.inr t)) := by
  simp only [mixLaw, Law.E, Law.E_bind]

theorem extend_first (h : m < M) (i : Fin (M+1)) :
    (mixLaw A B h).E (inclusion (extend A B) i) = pi₁ (M+1) (m+1) := by
  rw [mix_E]
  cases i using Fin.cases with
  | zero =>
    change _ * A.law.E (fun _ => 1) + _ * B.law.E (fun _ => 0) = _
    rw [Law.E_const, Law.E_const]; grind only
  | succ i =>
    change _ * A.law.E (inclusion A.flags i) + _ * B.law.E (inclusion B.flags i) = _
    rw [A.one, B.one]
    have := nz (cast_pos (F := F) (show 0 < M by omega))
    have := nz (cast_pos (F := F) (show 0 < M+1 by omega))
    simp only [pi₁, Semiring.natCast_succ] at *
    grind only

theorem extend_pair (h : m < M) (i j : Fin (M+1)) (hij : i ≠ j) :
    (mixLaw A B h).E (fun t => inclusion (extend A B) i t * inclusion (extend A B) j t)
      = pi₂ (M+1) (m+1) := by
  have step : pi₁ (F := F) (M+1) (m+1) * pi₁ M m = pi₂ (M+1) (m+1) := by
    simp only [pi₁, pi₂, Semiring.natCast_succ, Field.div_eq_mul_inv, Field.inv_mul]
    grind only
  rw [mix_E]
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact False.elim (hij rfl)
  · rename_i j
    change _ * A.law.E (fun t => 1 * inclusion A.flags j t) +
      _ * B.law.E (fun t => 0 * inclusion B.flags j t) = _
    simp only [Semiring.one_mul, Semiring.zero_mul, A.one, Law.E_const, Semiring.mul_zero,
      Semiring.add_zero, step]
  · rename_i i
    change _ * A.law.E (fun t => inclusion A.flags i t * 1) +
      _ * B.law.E (fun t => inclusion B.flags i t * 0) = _
    simp only [Semiring.mul_one, Semiring.mul_zero, A.one, Law.E_const, Semiring.add_zero, step]
  · rename_i i j
    have hn : i ≠ j := fun e => hij (congrArg Fin.succ e)
    change _ * A.law.E (fun t => inclusion A.flags i t * inclusion A.flags j t) +
      _ * B.law.E (fun t => inclusion B.flags i t * inclusion B.flags j t) = _
    rw [A.two i j hn, B.two i j hn, ← step]
    have hp := cast_gt_one (F := F) (distinct_size hn)
    have : (M : F) - 1 ≠ 0 := by grind only
    have : (M : F) + 1 ≠ 0 := by grind only
    simp only [pi₁, pi₂, Semiring.natCast_succ, Field.div_eq_mul_inv, Field.inv_mul]
    grind only

theorem exists_draw (F : Type) [OrderedField F] (h : m ≤ M) : Nonempty (Draw M m F) := by
  induction M generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst m; exact ⟨empty 0 F⟩
  | succ n ih =>
    cases m with
    | zero => exact ⟨empty (n+1) F⟩
    | succ r =>
      by_cases he : r = n
      · subst r; exact ⟨full (n+1) F⟩
      have hl : r < n := by omega
      obtain ⟨A⟩ := ih (m := r) (by omega)
      obtain ⟨B⟩ := ih (m := r+1) hl
      exact ⟨⟨_, mixLaw A B hl, extend A B, extend_size A B, extend_first A B hl,
        extend_pair A B hl⟩⟩

end Draw

theorem design_exists (F : Type) [OrderedField F] (hM : 2 ≤ M) (hm : 1 ≤ m) (h : m ≤ M) :
    ∃ (Ω : Type) (P : Law Ω F) (S : Ω → Fin M → Bool), Design P S m := by
  obtain ⟨A⟩ := Draw.exists_draw F h
  exact ⟨A.space, A.law, A.flags, hM, hm, h, A.count, A.one, A.two⟩

end Sampling

#check Sampling.design_exists
#check Sampling.decomposition
#check Sampling.Design.difference_unbiased
#check Sampling.Design.raw_variance
#check Sampling.Design.difference_variance
#check Sampling.Design.constant_residual
#check Sampling.Design.census
#check Sampling.Design.strict_reduction

end FiniteCV
