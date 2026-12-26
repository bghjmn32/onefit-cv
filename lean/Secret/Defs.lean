import CVNet.Unbounded.Bars
import NetPrice.Gs
import PriceLean.Width
/-! # A training objective kept secret at one step: definitions

Every checkpoint of every fold model is released. The only thing withheld is the per-example
derivative of the training objective at one step `tstar`. This file defines the training
protocol, the released record, the two variances, coverage and width, the class of the main
theorem, and the explicit family of training objectives used for the lower bound. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec LSpec LHypP CVArray BarsOK ConstP)
open NetPrice (gs dot)
open scoped ENNReal NNReal

namespace Secret

section Protocol
variable {K b d : ℕ}

/-- One raw example: a pair of vectors `(x, x')`. -/
abbrev Raw (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

/-- Parameters of the model: a first block `a` (`inl`) and an output block `w` (`inr`). -/
abbrev Par (d : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin d)

/-- First block of the parameters. -/
def fstP (θ : Par d) : Fin d → ℝ := fun i => θ (Sum.inl i)

/-- Output block of the parameters. -/
def sndP (θ : Par d) : Fin d → ℝ := fun i => θ (Sum.inr i)

/-- Law of one raw example when the unknown mean is `u`: `x ~ N(u, I)`, `x' ~ N(0, I)`. -/
noncomputable def pop (u : Fin d → ℝ) : Measure (Raw d) := (Measure.pi fun j => gaussianReal (u j) 1).prod (gs (Fin d))

/-- A member of a family: the per-example training objective of every step and the unknown mean. -/
structure Member (d : ℕ) where
  obj : ℕ → Raw d → Par d → ℝ
  mean : Fin d → ℝ

/-- Parameters of the model of fold `k` after `t` full-batch gradient steps of size one, started
from zero, with denominator `L = (K-1) b`. -/
noncomputable def traj (M : Member d) (x : Pt K b → Raw d) (k : Fin K) : ℕ → Par d
  | 0 => 0
  | t + 1 => traj M x k t - (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k ∅, gradient (M.obj t (x s)) (traj M x k t)

/-- Evaluation loss at one example: a public link applied to the output `⟨x, w⟩`. -/
noncomputable def evalLoss (φ : ℝ → ℝ) (z : Raw d) (θ : Par d) : ℝ := φ (dot z.1 (sndP θ))

/-- Output weights of the model of fold `k` at the end of training. -/
noncomputable def foldW (T : ℕ) (M : Member d) (x : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ := sndP (traj M x k T)

/-- Everything released about one run: raw data with their folds, all parameters after every
step, all evaluation losses, all values of the training objective, all per-example gradients
and all per-example Hessians (for every example, every model and every step). -/
abbrev Rec (K b T d : ℕ) :=
  (Pt K b → Raw d) × (Fin K → Fin (T + 1) → Par d) × (Fin K → Fin (T + 1) → Pt K b → ℝ) × (Fin K → Fin T → Pt K b → ℝ)
    × (Fin K → Fin T → Pt K b → Par d) × (Fin K → Fin T → Pt K b → Par d →L[ℝ] Par d)

/-- The released record. The per-example gradients and Hessians of the steps in `hide` are
withheld (replaced by zero); everything else is as computed. -/
noncomputable def record (φ : ℝ → ℝ) (T : ℕ) (hide : Finset ℕ) (M : Member d) (x : Pt K b → Raw d) : Rec K b T d :=
  (x, fun k t => traj M x k t, fun k t p => evalLoss φ (x p) (traj M x k t), fun k t p => M.obj t (x p) (traj M x k t),
    fun k t p => if (t : ℕ) ∈ hide then 0 else gradient (M.obj t (x p)) (traj M x k t),
    fun k t p => if (t : ℕ) ∈ hide then 0 else fderiv ℝ (gradient (M.obj t (x p))) (traj M x k t))

end Protocol

section Variances
variable {K b d : ℕ}

/-- Risk at a new example of the model with output weights `w`. -/
noncomputable def risk (φ : ℝ → ℝ) (u w : Fin d → ℝ) : ℝ := ∫ z, φ (dot z.1 w) ∂pop u

/-- The cross-validation estimate `R̂` for fold models with output weights `W k`. -/
noncomputable def RhatW (φ : ℝ → ℝ) (x : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) : ℝ :=
  (∑ p : Pt K b, φ (dot (x p).1 (W p.1))) / ((K : ℝ) * b)

/-- The target `R̄`: average of the true risks of the `K` fold models. -/
noncomputable def RbarW (φ : ℝ → ℝ) (u : Fin d → ℝ) (W : Fin K → Fin d → ℝ) : ℝ := (∑ k, risk φ u (W k)) / K

/-- `D_n`: average over folds of the mean conditional variance of the held-out loss. -/
noncomputable def DnW (φ : ℝ → ℝ) (u : Fin d → ℝ) (W : (Pt K b → Raw d) → Fin K → Fin d → ℝ) : ℝ :=
  (∑ k, ∫ x, ∫ z, (φ (dot z.1 (W x k)) - risk φ u (W x k)) ^ 2 ∂pop u ∂sampleLaw K b (pop u)) / K

/-- `s_n² = E[(√n (R̂ - R̄))²]`. -/
noncomputable def s2W (φ : ℝ → ℝ) (u : Fin d → ℝ) (W : (Pt K b → Raw d) → Fin K → Fin d → ℝ) : ℝ :=
  ((K : ℝ) * b) * ∫ x, (RhatW φ x (W x) - RbarW φ u (W x)) ^ 2 ∂sampleLaw K b (pop u)

/-- `C_n = s_n² - D_n`; this is `n⁻¹` times the sum of the covariances of held-out losses over
pairs of examples in different folds. -/
noncomputable def CnW (φ : ℝ → ℝ) (u : Fin d → ℝ) (W : (Pt K b → Raw d) → Fin K → Fin d → ℝ) : ℝ := s2W φ u W - DnW φ u W

/-- The price constant `μ_K = (K-1) ((K-2)/(K-1))^(K-2)`. -/
noncomputable def mu (K : ℕ) : ℝ := ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2)

/-- Width of the textbook interval, `w_D = 2 z √(D_n / n)`. -/
noncomputable def wD (φ : ℝ → ℝ) (K b T : ℕ) (z : ℝ) (M : Member d) : ℝ :=
  2 * z * √(DnW (K := K) (b := b) φ M.mean (foldW T M) / ((K : ℝ) * b))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probability that a set computed from the record and an independent seed contains `R̄`. -/
noncomputable def cover (φ : ℝ → ℝ) {T : ℕ} (hide : Finset ℕ) (M : Member d) (ν : Measure Ω) (C : Set ((Rec K b T d × Ω) × ℝ)) : ℝ :=
  ((sampleLaw K b (pop M.mean)).prod ν).real {q | ((record φ T hide M q.1, q.2), RbarW φ M.mean (foldW T M q.1)) ∈ C}

/-- Expected length of a set computed from the record and an independent seed. -/
noncomputable def width (φ : ℝ → ℝ) {T : ℕ} (hide : Finset ℕ) (M : Member d) (ν : Measure Ω) (C : Set ((Rec K b T d × Ω) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((record φ T hide M q.1, q.2), r) ∈ C} ∂(sampleLaw K b (pop M.mean)).prod ν

end Variances

section Class
variable {K b d : ℕ}

/-- Constants of the class; none of them may depend on the fold size. -/
structure Gam where
  c : ℕ
  A : ℝ
  C₀ : ℝ
  C : ℝ
  Cp : ℕ → ℝ
  one_le_A : 1 ≤ A
  one_le_C₀ : 1 ≤ C₀
  one_le_C : 1 ≤ C
  one_le_Cp : ∀ q, 1 ≤ Cp q

/-- The constants in the form used by the interval theorem. -/
def Gam.toP (Γ : Gam) {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : ConstP where
  K := K
  T := T
  c := Γ.c
  A := Γ.A
  C₀ := Γ.C₀
  C := Γ.C
  Cp := Γ.Cp
  two_le_K := hK
  one_le_A := Γ.one_le_A
  one_le_C₀ := Γ.one_le_C₀
  one_le_C := Γ.one_le_C
  one_le_Cp := Γ.one_le_Cp

/-- The training rule `S` of the class is plain gradient descent on the objectives of `M`, with
the evaluation loss of `M`. -/
structure Realises {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (φ : ℝ → ℝ) (S : LSpec (Raw d) (Par d) E K b) (M : Member d) : Prop where
  init : ∀ k, S.init k = 0
  α : ∀ t τ, S.α t τ = if τ = t then 1 else 0
  β : ∀ t τ, S.β t τ = if τ = t then 1 else 0
  γ : ∀ t τ, S.γ t τ = if τ = t then 1 else 0
  wt : ∀ k t s, S.wt k t s = 1
  obj : ∀ t z θ, S.pgrad t z θ = gradient (M.obj t z) θ
  loss : ∀ z θ, S.loss z θ = evalLoss φ z θ

/-- The member belongs to the class of the interval theorem with constants `Γ`. -/
def InClass (Γ : Gam) (K b T : ℕ) (φ : ℝ → ℝ) (M : Member d) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E)
    (_ : BorelSpace E) (S : LSpec (Raw d) (Par d) E K b),
    Realises φ S M ∧ LHypP S (pop M.mean) T Γ.A Γ.C₀ Γ.C Γ.c Γ.Cp

end Class

section Construction
variable {K d : ℕ}

/-- Index set of the hidden standard normals other than the mean: `K` tensors of order `K`, two
matrices, one vector. The hard family uses only the first tensor. -/
abbrev Hid (K d : ℕ) := (Fin K × (Fin K → Fin d)) ⊕ ((Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ Fin d))

/-- All hidden standard normals; the second component gives the unknown mean. -/
abbrev Secrets (K d : ℕ) := (Hid K d → ℝ) × (Fin d → ℝ)

/-- Prior on the hidden constants: independent standard normals. -/
noncomputable def prior (K d : ℕ) : Measure (Secrets K d) := (gs (Hid K d)).prod (gs (Fin d))

/-- The common factor `d^{-1/2}`. -/
noncomputable def sc (d : ℕ) : ℝ := (√(d : ℝ))⁻¹

/-- The arguments `(a, …, a)` with the one in position `s` replaced by `w`. -/
def slot (a w : Fin d → ℝ) (s : Fin K) : Fin K → Fin d → ℝ := Function.update (fun _ => a) s w

/-- The rank-one tensor `v_1 ⊗ … ⊗ v_K`. -/
def ten (v : Fin K → Fin d → ℝ) (J : Fin K → Fin d) : ℝ := ∏ s, v s (J s)

/-- The hidden multilinear form number `l`, `T^{(l)}[v_1, …, v_K]`. -/
noncomputable def tform (y : Hid K d → ℝ) (l : Fin K) (v : Fin K → Fin d → ℝ) : ℝ :=
  sc d * ∑ J : Fin K → Fin d, y (Sum.inl (l, J)) * ten v J

/-- First hidden matrix, as a bilinear form. -/
noncomputable def form0 (y : Hid K d → ℝ) (w a : Fin d → ℝ) : ℝ := sc d * ∑ i, ∑ j, y (Sum.inr (Sum.inl (i, j))) * (w i * a j)

/-- Second hidden matrix, as a bilinear form. -/
noncomputable def form1 (y : Hid K d → ℝ) (w a : Fin d → ℝ) : ℝ :=
  sc d * ∑ i, ∑ j, y (Sum.inr (Sum.inr (Sum.inl (i, j)))) * (w i * a j)

/-- The hidden vector. -/
noncomputable def sig (y : Hid K d → ℝ) : Fin d → ℝ := fun i => sc d * y (Sum.inr (Sum.inr (Sum.inr i)))

/-- The unknown mean. -/
noncomputable def meanOf (v : Fin d → ℝ) : Fin d → ℝ := fun i => sc d * v i

/-- Which tensor is used in slot `s`: always the first one in the hard family, a separate one for
every slot in the easy family. This is the only difference between the two families. -/
def tagOf (hard : Bool) (s : Fin K) : Fin K := if hard then ⟨0, s.pos⟩ else s

/-- The secret bilinear term `⟨w, U_z(a)⟩` of the training objective at step `tstar`. -/
noncomputable def sec (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (z : Raw d) (a w : Fin d → ℝ) : ℝ :=
  √(1 - e0) * ((√(K : ℝ))⁻¹ * ∑ s, tform h.1 (tagOf hard s) (slot a w s)) + √e0 * form0 h.1 w a
    + (κ : ℝ) ^ (-(3 / 4) : ℝ) * (form1 h.1 z.2 a * dot z.1 w) + (κ : ℝ) ^ (3 / 4 : ℝ) * (dot (sig h.1) a * dot (meanOf h.2) w)

/-- The member of the family with hidden constants `h`: the public linear term
`-(κ^{-1/2}/tstar) ⟨x, a⟩` at every step, and the secret term at step `tstar` only. -/
noncomputable def member (hard : Bool) (tstar : ℕ) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) : Member d where
  obj t z θ := -((√(κ : ℝ) * tstar)⁻¹ * dot z.1 (fstP θ)) - if t = tstar then sec hard e0 κ h z (fstP θ) (sndP θ) else 0
  mean := meanOf h.2

/-- Dimension of the examples: `κ` times the number of training examples of a fold model. -/
def dim (K b κ : ℕ) : ℕ := κ * ((K - 1) * b)

end Construction

/-- Conclusion for one fold size `b`: two families of (training objective, unknown mean) pairs in
one class with the same evaluation loss. `smooth`: all training objectives are smooth. `same`: the
members differ only in the training objective of step `tstar` and in the unknown mean; the
objectives of all other steps are the same. `price`: whatever set is computed from the record, if
it covers `R̄` with probability at least `1 - α - δ` on the hard family, then on some member of
the easy family it is at least `√(1 + μ_K) - ε` times as long as the textbook interval.
`returned`: once the derivatives of step `tstar` are returned, one function `G` of the record
gives, on the same two families, intervals whose coverage and relative length are within `ε` of
`1 - α` and `1`. -/
structure Separation {d : ℕ} (K b T tstar : ℕ) (φ : ℝ → ℝ) (α ε δ τ : ℝ) (Γ : Gam) (Easy Hard : Set (Member d)) : Prop where
  easy_ne : Easy.Nonempty
  hard_ne : Hard.Nonempty
  smooth : ∀ M ∈ Easy ∪ Hard, ∀ t z, ∀ m : ℕ, ContDiff ℝ m (M.obj t z)
  same : ∀ M ∈ Easy ∪ Hard, ∀ M' ∈ Easy ∪ Hard, ∀ t, t ≠ tstar → M.obj t = M'.obj t
  inClass : ∀ M ∈ Easy ∪ Hard, InClass Γ K b T φ M
  Dn_near : ∀ M ∈ Easy ∪ Hard, |DnW (K := K) (b := b) φ M.mean (foldW T M) - 1| ≤ ε
  Cn_easy : ∀ M ∈ Easy, |CnW (K := K) (b := b) φ M.mean (foldW T M)| ≤ ε
  Cn_hard : ∀ M ∈ Hard,
    |CnW (K := K) (b := b) φ M.mean (foldW T M) / DnW (K := K) (b := b) φ M.mean (foldW T M) - mu K| ≤ ε
  price : ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (C : Set ((Rec K b T d × Ω) × ℝ)),
    MeasurableSet C → (∀ M ∈ Hard, 1 - α - δ ≤ cover φ {tstar} M ν C) →
      ∃ M ∈ Easy, ENNReal.ofReal ((√(1 + mu K) - ε) * wD φ K b T (PriceOfTable.zq (α / 2)) M) ≤ width φ {tstar} M ν C
  returned : ∃ G : Rec K b T d → (Fin K → Finset (Fin b)) → Pt K b → Pt K b → ℝ, (∀ a p q, Measurable fun r => G r a p q) ∧
    ∀ M ∈ Easy ∪ Hard, ∃ A : CVArray (Raw d) K b, (∀ x k z, A.φ x k ∅ z = evalLoss φ z (traj M x k T)) ∧
      BarsOK A (pop M.mean) (fun x a => G (record φ T ∅ M x) a) τ (PriceOfTable.zq (α / 2)) α ε

end Secret
