import OpenPrice.Restate
/-! # Training to zero error: definitions shared by the three parts of the proof

The predictor is the one of `OpenPrice` with two layers: `f(x) = x₀ + c x' + ∑ᵤ a_u w_u x_u`. All parameters are trained by
gradient flow on the average squared loss from the public starting point `c = 0`, `a = 0`, `w = ω` until convergence. The
rule has no random seed, and the same rule is used on both families of populations. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## Training -/

section Train
variable {N : ℕ}

/-- Gradient flow of the average squared loss from the public starting point `c = 0`, `a = 0`, `w = ω`. -/
def IsFlow (ω : ℝ) (S : Multiset (Feat N × ℝ)) (γ : ℝ → Par N 1) : Prop :=
  γ 0 = start N (fun _ => ω) ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (-gradient (trainLoss S) (γ t)) (Set.Ici 0) t

/-- `θ` is the limit of the gradient flow. -/
def Trained (ω : ℝ) (S : Multiset (Feat N × ℝ)) (θ : Par N 1) : Prop := ∃ γ, IsFlow ω S γ ∧ Tendsto γ atTop (𝓝 θ)

open Classical in
/-- The trained model: the limit of the gradient flow (the starting point if there is no limit). -/
noncomputable def fitInf (ω : ℝ) (S : Multiset (Feat N × ℝ)) : Par N 1 :=
  if h : ∃ θ, Trained ω S θ then h.choose else start N fun _ => ω

/-- The learning rule: squared loss of the trained model at a new point. -/
noncomputable def flowRule (N : ℕ) (ω : ℝ) : Rule (Feat N × ℝ) := fun S z => (z.2 - predict (fitInf ω S) z.1) ^ 2

/-- All predictions of all `K` models on all `n` points: `f_k(x_i)`. -/
noncomputable def predTab {K b : ℕ} (ω : ℝ) (x : Pt K b → Feat N × ℝ) (k : Fin K) (i : Pt K b) : ℝ :=
  predict (fitInf ω (trainSet x k)) (x i).1

/-- Training succeeds on all `K` training sets: the flow has exactly one limit, and the training error there is zero. -/
def AllFit {K b : ℕ} (ω : ℝ) (x : Pt K b → Feat N × ℝ) : Prop :=
  ∀ k : Fin K, ∃ θ, Trained ω (trainSet x k) θ ∧ (∀ θ', Trained ω (trainSet x k) θ' → θ' = θ) ∧ trainLoss (trainSet x k) θ = 0

end Train

/-! ## What the analyst sees -/

section Analyst
variable {N K b : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- All labels, all `K × n` predictions and an independent seed. -/
abbrev Obs (K b : ℕ) (𝒰 : Type*) := (Pt K b → ℝ) × (Fin K → Pt K b → ℝ) × 𝒰

/-- Probability that a confidence set `C` computed from `Obs` covers the target `R̄`. -/
noncomputable def covI (ω : ℝ) (P : Measure (Feat N × ℝ)) (ν : Measure 𝒰) (C : Set (Obs K b 𝒰 × ℝ)) : ℝ :=
  ((sampleLaw K b P).prod ν).real {q | ((labels q.1, predTab ω q.1, q.2), Rbar (flowRule N ω) P q.1) ∈ C}

/-- Expected width of such a confidence set. -/
noncomputable def widI (ω : ℝ) (P : Measure (Feat N × ℝ)) (ν : Measure 𝒰) (C : Set (Obs K b 𝒰 × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((labels q.1, predTab ω q.1, q.2), r) ∈ C} ∂((sampleLaw K b P).prod ν)

/-- Held-out losses as a function of what the analyst sees. -/
def lossObs (o : Obs K b 𝒰) (i : Pt K b) : ℝ := (o.1 i - o.2.1 i.1 i) ^ 2

/-- The conventional interval `R̂ ± t √(D̂/n)` as a confidence set. -/
def convI (K b : ℕ) (𝒰 : Type*) (t : ℝ) : Set (Obs K b 𝒰 × ℝ) :=
  {q | |Rhat (lossObs q.1) - q.2| ≤ t * √(Dhat (lossObs q.1) / ((K : ℝ) * b))}

end Analyst

/-! ## The interpolation equations -/

section Equations
variable {q K b : ℕ}

/-- `A ∑ⱼ s_j + a ∑ᵤ sinh(s·ζ_u) ζ_{u,i}`: the shift of the margin of point `i` caused by training. -/
noncomputable def Phi (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (s : Pt K b → ℝ) (i : Pt K b) : ℝ :=
  A * ∑ j, s j + a * ∑ u, Real.sinh (∑ j, s j * ζ u j) * ζ u i

/-- `s` solves the interpolation equations of fold `k`: it lives on the training points, and all training residuals are `0`. -/
def IsSol (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (r : Pt K b → ℝ) (k : Fin K) (s : Pt K b → ℝ) : Prop :=
  (∀ j, j.1 = k → s j = 0) ∧ ∀ j, j.1 ≠ k → Phi A a ζ s j = r j

/-- Every sign pattern occurs among the columns `ζ_u`. -/
def AllPat (ζ : Fin q → Pt K b → ℝ) : Prop := ∀ σ : Typ K b, ∃ u, ζ u = sv σ

open Classical in
/-- The solution (`0` if there is none). -/
noncomputable def sol (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (r : Pt K b → ℝ) (k : Fin K) : Pt K b → ℝ :=
  if h : ∃ s, IsSol A a ζ r k s then h.choose else 0

/-- Held-out residual `1 - y_i f_{k(i)}(x_i)`. -/
noncomputable def resI (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (r : Pt K b → ℝ) (i : Pt K b) : ℝ :=
  r i - Phi A a ζ (sol A a ζ r i.1) i

/-- Mean of the residual of the fold-`k` model at a new point whose residual before training has mean `m`. -/
noncomputable def meanI (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (r : Pt K b → ℝ) (m : ℝ) (k : Fin K) : ℝ :=
  m - A * ∑ j, sol A a ζ r k j

/-- Variance of the residual of the fold-`k` model at a new point whose residual before training has variance `v`. -/
noncomputable def varI (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (r : Pt K b → ℝ) (v : ℝ) (k : Fin K) : ℝ :=
  v + a ^ 2 * ∑ u, Real.sinh (∑ j, sol A a ζ r k j * ζ u j) ^ 2

/-- The target: average of the `K` risks. -/
noncomputable def rskI (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (r : Pt K b → ℝ) (m v : ℝ) : ℝ :=
  (∑ k : Fin K, (meanI A a ζ r m k ^ 2 + varI A a ζ r v k)) / K

end Equations

/-! ## Constants of the two families -/

/-- `A`, `θ`: strengths of the good feature and of the noise features; `s₀`: common value of the multipliers in the limit;
`σ₀`: spread of the base score; `τH`: spread of the location of the hard family. -/
structure IPrm where
  A : ℝ
  θ : ℝ
  s₀ : ℝ
  σ₀ : ℝ
  τH : ℝ

namespace IPrm
variable (π : IPrm) (K b : ℕ)

/-- `sinh s₀`, `cosh s₀`, `cosh 2s₀`. -/
noncomputable def sh : ℝ := Real.sinh π.s₀
noncomputable def ch : ℝ := Real.cosh π.s₀
noncomputable def c2 : ℝ := Real.cosh (2 * π.s₀)

/-- Mean held-out residual `λ₀ = θ sinh s₀ cosh^{L-1} s₀`. -/
noncomputable def lam0 : ℝ := π.θ * (π.sh * π.ch ^ ((K - 1) * b - 1))
/-- `g₁ = A L / (A L + θ cosh^{L-2} s₀ (1 + L sinh² s₀))`: the share of a common shift that training takes back. -/
noncomputable def g1 : ℝ :=
  π.A * Lr K b / (π.A * Lr K b + π.θ * (π.ch ^ ((K - 1) * b - 2) * (1 + Lr K b * π.sh ^ 2)))
/-- `E_n = (cosh^L 2s₀ - 1)/2`. -/
noncomputable def En : ℝ := (π.c2 ^ ((K - 1) * b) - 1) / 2
/-- `Γ_n = sinh² s₀ cosh^{2b-2} s₀ (cosh^m 2s₀ + 1)/2`. -/
noncomputable def Gn : ℝ := π.sh ^ 2 * π.ch ^ (2 * b - 2) * (π.c2 ^ ((K - 2) * b) + 1) / 2
/-- `D = σ₀² + θ² E_n`. -/
noncomputable def D : ℝ := π.σ₀ ^ 2 + π.θ ^ 2 * π.En K b
/-- `C = θ² L Γ_n`. -/
noncomputable def C : ℝ := π.θ ^ 2 * (Lr K b * π.Gn K b)

/-- `S_k(σ) sinh(s₀ S_k(σ))` with `S_k` the sum of the signs over the training points of fold `k`. -/
noncomputable def Hk {K b : ℕ} (k : Fin K) (s : Pt K b → ℝ) : ℝ :=
  (∑ j ∈ outFold K b k, s j) * Real.sinh (π.s₀ * ∑ j ∈ outFold K b k, s j)

/-- Coefficients of the counts in the limit (`none`: target, `some i`: held-out residual of point `i`). -/
noncomputable def psi {K b : ℕ} (t : Option (Pt K b)) (s : Pt K b → ℝ) : ℝ :=
  match t with
  | some i => π.θ * (Real.sinh (π.s₀ * ∑ j ∈ outFold K b i.1, s j) * s i) - π.g1 K b * π.θ / Lr K b * π.Hk i.1 s
  | none => -(π.g1 K b * π.θ / Lr K b * ((∑ k : Fin K, π.Hk k s) / K))

/-- Coefficients of the normal numbers in the limit (`none`: the location). -/
noncomputable def mco {K b : ℕ} (t c : Option (Pt K b)) : ℝ :=
  match t, c with
  | some _, none => (1 - π.g1 K b) * π.τH
  | some i, some j => π.σ₀ * ((if i = j then 1 else 0) - if j.1 = i.1 then 0 else π.g1 K b / Lr K b)
  | none, none => (1 - π.g1 K b) * π.τH
  | none, some _ => -(π.g1 K b * π.σ₀ / (K * b))

/-- The limit vector as a linear image of independent standard normal numbers. -/
noncomputable def uu {K b : ℕ} (t : Option (Pt K b)) (c : Typ K b ⊕ Option (Pt K b)) : ℝ :=
  c.elim (fun σ => (√(Fintype.card (Typ K b) : ℝ))⁻¹ * (π.psi t (sv σ) - Av fun τ : Typ K b => π.psi t (sv τ))) (π.mco t)

/-- The conditions on the constants. `norm`: before training the base score of the hard family carries no information on the
label. -/
structure Valid : Prop where
  A_pos : 0 < π.A
  θ_pos : 0 < π.θ
  s₀_pos : 0 < π.s₀
  σ₀_pos : 0 < π.σ₀
  τH_pos : 0 < π.τH
  norm : π.A * Lr K b * π.s₀ + π.lam0 K b = 1

/-- The calibration `(★)`: held-out residuals of points in different folds have the same covariance as in one fold. -/
def Star : Prop := ∀ i j : Pt K b, i.1 ≠ j.1 → ∀ i' j' : Pt K b, i' ≠ j' → i'.1 = j'.1 →
    ∑ c, π.uu (some i) c * π.uu (some j) c = ∑ c, π.uu (some i') c * π.uu (some j') c

end IPrm

/-! ## The two families of populations -/

section Pops
variable (p q : ℕ)

/-- A point of the hard family. The base score `x₀ = y σ g` is independent of the label `y`; the good feature is `ν y`; the
first `p` features are `y ζ_u`; the last `q` features are `0`. -/
noncomputable def ptH (ν σ : ℝ) (z : ℝ × ℝ × (Fin p → ℝ)) : Feat (p + q) × ℝ :=
  dat ν z.1 (1 - σ * z.2.1) (Fin.append z.2.2 fun _ => 0)

/-- A point of the easy family. The base score already has the margin `1 - m + σ g`; there is no good feature; the first `p`
features are `0`; the last `q` features are `d y ζ_u`. -/
noncomputable def ptE (m σ d : ℝ) (z : ℝ × ℝ × (Fin q → ℝ)) : Feat (p + q) × ℝ :=
  dat 0 z.1 (m - σ * z.2.1) (Fin.append (fun _ => 0) fun u => d * z.2.2 u)

/-- The hard population. -/
noncomputable def popH (ν σ : ℝ) : Measure (Feat (p + q) × ℝ) := (ptLaw p).map (ptH p q ν σ)
/-- The easy population. -/
noncomputable def popE (m σ d : ℝ) : Measure (Feat (p + q) × ℝ) := (ptLaw q).map (ptE p q m σ d)

end Pops

namespace IPrm
variable (π : IPrm) (K b p : ℕ)

/-- Scale of the starting point: `ω² / 2 = θ / p`. -/
noncomputable def om : ℝ := √(2 * π.θ / p)
/-- Strength of the good feature at location `ϑ`: `ν² / 2 = A (1 + ε ϑ / (2 (1 - λ₀)))²`. -/
noncomputable def nuH (ϑ : ℝ) : ℝ := √(2 * π.A) * (1 + eps p * ϑ / (2 * (1 - π.lam0 K b)))
/-- The hard family, `p` active features out of `p + p²`. -/
noncomputable def PH (ϑ : ℝ) : Measure (Feat (p + p ^ 2) × ℝ) := popH p (p ^ 2) (π.nuH K b p ϑ) (eps p * π.σ₀)
/-- The easy family, `p²` active features of size `1/p` out of `p + p²`. -/
noncomputable def PE (ϑ : ℝ) : Measure (Feat (p + p ^ 2) × ℝ) :=
  popE p (p ^ 2) (π.lam0 K b - eps p * ϑ) (eps p * √(π.D K b)) (1 / p)

variable {K b p}

/-- Table of held-out residuals and target on the hard family at location `ϑ`. -/
noncomputable def outH (ϑ : ℝ) (g : Pt K b → ℝ) (ζ : Fin p → Pt K b → ℝ) : (Pt K b → ℝ) × ℝ :=
  let A' := π.A * (1 + eps p * ϑ / (2 * (1 - π.lam0 K b))) ^ 2
  let r := fun j => 1 - eps p * π.σ₀ * g j
  (resI A' (π.θ / p) ζ r, rskI A' (π.θ / p) ζ r 1 ((eps p * π.σ₀) ^ 2))

/-- Table of held-out residuals and target on the easy family at location `ϑ`. -/
noncomputable def outE (ϑ : ℝ) (g : Pt K b → ℝ) (ζ : Fin (p ^ 2) → Pt K b → ℝ) : (Pt K b → ℝ) × ℝ :=
  let r := fun j => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g j)
  (resI 0 (π.θ / (p : ℝ) ^ 2) ζ r,
    rskI 0 (π.θ / (p : ℝ) ^ 2) ζ r (π.lam0 K b - eps p * ϑ) ((eps p * √(π.D K b)) ^ 2))

/-- From the `n + 1` centred numbers to (table, target). -/
noncomputable def post (p : ℕ) (y : Option (Pt K b) → ℝ) : (Pt K b → ℝ) × ℝ :=
  (fun i => π.lam0 K b - eps p * y (some i), π.lam0 K b ^ 2 - 2 * π.lam0 K b * eps p * y none)

/-- Losses minus target in their own units: `(ρ_i² - R̄) / (-2 λ₀ ε)`. -/
noncomputable def piv (p : ℕ) (o : (Pt K b → ℝ) × ℝ) (i : Pt K b) : ℝ := (o.1 i ^ 2 - o.2) / (-(2 * π.lam0 K b * eps p))

end IPrm

/-- The factor at a finite number of points: `L sinh² s cosh^{2b-2} s (cosh^m 2s + 1) / (cosh^L 2s - 1)`. -/
noncomputable def ratioS (K b : ℕ) (s : ℝ) : ℝ :=
  Lr K b * (Real.sinh s ^ 2 * Real.cosh s ^ (2 * b - 2) * (Real.cosh (2 * s) ^ ((K - 2) * b) + 1))
    / (Real.cosh (2 * s) ^ ((K - 1) * b) - 1)

/-- The factor with many points: `r_K(x) = x cosh((K-2)x/(K-1)) / sinh x`. -/
noncomputable def rK (K : ℕ) (x : ℝ) : ℝ := x * Real.cosh (((K : ℝ) - 2) / (K - 1) * x) / Real.sinh x

end OpenInterp
