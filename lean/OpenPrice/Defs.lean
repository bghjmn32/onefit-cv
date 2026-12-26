import PriceLean.TwoSteps.Restate
import PriceLean.LimitPair
/-! # The open rule: definitions and the closed form shared by the two halves of the proof

Features `x = (x₀, x', x_1, …, x_p)`. The predictor is a fixed base score plus one trainable scalar weight plus a
diagonal linear adapter with `h + 1` layers. Training is two full-batch gradient steps on the average squared loss
from one public deterministic starting point; scoring uses the same squared loss. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable

/-- Features: a base score, one good feature and `p` further features. -/
abbrev Feat (p : ℕ) := ℝ × ℝ × (Fin p → ℝ)

/-- Trainable parameters. `none` is the weight `c` of the good feature; `some (u, l)` is layer `l` of the adapter of
feature `u`, where `l = 0` is the output layer `a_u` and `l = 1, …, h` are the hidden layers `w_{l,u}`. -/
abbrev Par (p h : ℕ) := EuclideanSpace ℝ (Option (Fin p × Fin (h + 1)))

variable {p h : ℕ}

/-- `f(x) = x₀ + c x' + ∑ᵤ a_u w_{1,u} ⋯ w_{h,u} x_u`. -/
noncomputable def predict (θ : Par p h) (x : Feat p) : ℝ :=
  x.1 + θ none * x.2.1 + ∑ u, (∏ l, θ (some (u, l))) * x.2.2 u

/-- Average squared loss on a training sample of pairs `(x, y)`. -/
noncomputable def trainLoss (S : Multiset (Feat p × ℝ)) (θ : Par p h) : ℝ :=
  (S.map fun z => (z.2 - predict θ z.1) ^ 2).sum / Multiset.card S

/-- One full-batch gradient step with one step size for all parameters. -/
noncomputable def gdStep (η : ℝ) (S : Multiset (Feat p × ℝ)) (θ : Par p h) : Par p h :=
  θ - η • gradient (trainLoss S) θ

/-- The public starting point: `c = 0`, `a = 0`, `w_{l,u} = ω_l`. -/
noncomputable def start (p : ℕ) (ω : Fin h → ℝ) : Par p h :=
  WithLp.toLp 2 fun i => match i with
    | none => 0
    | some (_, l) => (Fin.cons 0 ω : Fin (h + 1) → ℝ) l

/-- The trained model: two steps from the public starting point. -/
noncomputable def fit (η : ℝ) (ω : Fin h → ℝ) (S : Multiset (Feat p × ℝ)) : Par p h :=
  gdStep η S (gdStep η S (start p ω))

/-- The learning rule: the squared loss of the trained model at a new point. -/
noncomputable def openRule (p : ℕ) (η : ℝ) (ω : Fin h → ℝ) : Rule (Feat p × ℝ) := fun S z =>
  (z.2 - predict (fit η ω S) z.1) ^ 2

/-- The held-out predictions `f_{k(i)}(x_i)`. -/
noncomputable def heldOut {K b : ℕ} (η : ℝ) (ω : Fin h → ℝ) (x : Pt K b → Feat p × ℝ) (i : Pt K b) : ℝ :=
  predict (fit η ω (trainSet x i.1)) (x i).1

/-! ## The closed form

Write a data point as `x₀ = y (1 - r)`, `x' = ν' y`, `x_u = y ζ_u` with a sign `y`. The residual `1 - y f(x)` starts at
`r`; everything below is a function of the residuals `r : Pt K b → ℝ` and of the signs `ζ : Fin p → Pt K b → ℝ`. -/

/-- Constants of the dynamics: `A = 2 η ν'²`, `a₀ = 2 η ∏ ω_l²`, `t_l = (2 η ∏ ω / ω_l)²`. -/
structure Cst (h : ℕ) where
  A : ℝ
  a₀ : ℝ
  t : Fin h → ℝ

section Closed
variable {K b : ℕ}

/-- Average over the training points of fold `k`. -/
noncomputable def avgOut (k : Fin K) (v : Pt K b → ℝ) : ℝ :=
  (∑ j ∈ outFold K b k, v j) / (((K - 1) * b : ℕ) : ℝ)

variable (c : Cst h) (ζ : Fin p → Pt K b → ℝ) (r : Pt K b → ℝ) (k : Fin K)

/-- `m_u`: average of `r_j ζ_{u,j}`. -/
noncomputable def mOne (u : Fin p) : ℝ := avgOut k fun j => r j * ζ u j

/-- Residuals after the first step. -/
noncomputable def resOne (j : Pt K b) : ℝ :=
  r j - c.A * avgOut k r - c.a₀ * ∑ u, mOne ζ r k u * ζ u j

/-- `n_u`: average of `r_j^{(1)} ζ_{u,j}`. -/
noncomputable def mTwo (u : Fin p) : ℝ := avgOut k fun j => resOne c ζ r k j * ζ u j

/-- Slope of the adapter of feature `u` after the second step. -/
noncomputable def slope (u : Fin p) : ℝ :=
  c.a₀ * (mOne ζ r k u + mTwo c ζ r k u) * ∏ l, (1 + c.t l * (mOne ζ r k u * mTwo c ζ r k u))

/-- `ν' c`: the shift from the good feature after the second step. -/
noncomputable def shiftK : ℝ := c.A * (avgOut k r + avgOut k (resOne c ζ r k))

/-- Residual `1 - y_i f_{k(i)}(x_i)` of a held-out point. -/
noncomputable def resOut (i : Pt K b) : ℝ :=
  r i - shiftK c ζ r i.1 - ∑ u, slope c ζ r i.1 u * ζ u i

/-- Risk of the fold-`k` model at a new point whose residual before training has mean `s` and variance `v`, and whose
noise signs are fair coins. -/
noncomputable def riskK (s v : ℝ) : ℝ := (s - shiftK c ζ r k) ^ 2 + v + ∑ u, slope c ζ r k u ^ 2

/-- The target: average of the `K` risks. -/
noncomputable def riskBar (s v : ℝ) : ℝ := (∑ k : Fin K, riskK c ζ r k s v) / K

end Closed

end OpenPrice
