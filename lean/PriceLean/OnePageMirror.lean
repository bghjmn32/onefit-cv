import PriceLean.OnePageTwoClass
/-! # One page on mirror descent -/
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OnePage

section Defs
variable {ι : Type} [Fintype ι]

/-- Dual variable of mirror descent, started at `0`: at every step the weights are `θ_j^s`, and
`θ` moves by minus the step size `h` times the gradient of the average squared loss at these
weights. -/
noncomputable def dual (s : ℕ) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i => dual s h S t i - h * grad 0 S (fun j => dual s h S t j ^ s) i

/-- The weights after `t` steps, `w_j = θ_j^s`. -/
noncomputable def mirror (s : ℕ) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) : ι → ℝ := fun j => dual s h S t j ^ s

/-- The potential `ψ(w) = (1/q)∑_j |w_j|^q`, `q = (s+1)/s`. -/
noncomputable def potential (s : ℕ) (w : ι → ℝ) : ℝ := ∑ j, ((s : ℝ) / (s + 1)) * |w j| ^ (((s : ℝ) + 1) / s)

/-- The function minimised by step `t+1` of mirror descent: `h⟨∇F_S(w_t), w⟩ + B(w, w_t)`, with
the Bregman distance `B(w,w_t) = ψ(w) - ψ(w_t) - ⟨θ_t, w - w_t⟩`. -/
noncomputable def stepObj (s : ℕ) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) (w : ι → ℝ) : ℝ :=
  h * ∑ j, grad 0 S (mirror s h S t) j * w j
    + (potential s w - potential s (mirror s h S t) - ∑ j, dual s h S t j * (w j - mirror s h S t j))

/-- Classifying by the sign of the prediction, every held-out point `x_p` is classified correctly
by the model of its own fold (label and prediction have the same sign) with probability at least
`1-η`. -/
def Accurate (K b : ℕ) (fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ) (η : ℝ) (P : Measure (ℝ × (ι → ℝ))) : Prop :=
  ∀ p : Ix K b, 1 - η ≤ (sample K b P).real {x | 0 < (x p).1 * ∑ j, (x p).2 j * fit (train x p.1) j}

end Defs

/-- `(2j-1)!! = 1·3·5⋯(2j-1)`, the moment of order `2j` of the standard normal. -/
def oddFact : ℕ → ℕ
  | 0 => 1
  | j + 1 => (2 * j + 1) * oddFact j

/-- The ratio of cross-fold covariance to within-fold variance for mirror descent with `s =
2k+1`; `r = (K-2)/(K-1)` is the overlap ratio of two training sets. -/
noncomputable def gain (K k : ℕ) : ℝ :=
  (2 * k + 1) ^ 2 * (∑ i ∈ Finset.range (k + 1), ((2 * k).choose (2 * i) : ℝ) * ((((K : ℝ) - 2) / (K - 1)) ^ 2) ^ i
    * (1 - (((K : ℝ) - 2) / (K - 1)) ^ 2) ^ (k - i) * oddFact (k + i) * oddFact (k - i)) / oddFact (2 * k + 1)

/-- All conclusions for one learning rule and one pair of populations, with errors at most `η`;
under `P₁` the cross-fold covariance is almost `c` and the price is `√(1+c)`. (`c = 1` is
`PairAt`.) -/
structure PairTo (K b : ℕ) {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z) (α z c η : ℝ) (P₀ P₁ : Measure Z) : Prop where
  square₀ : Square K b ℓ P₀
  square₁ : Square K b ℓ P₁
  /-- the within-fold variance is almost 1 on both sides; the cross-fold covariance is almost 0
  under `P₀` and almost `c` under `P₁` -/
  D₀ : |D K b ℓ P₀ - 1| ≤ η
  D₁ : |D K b ℓ P₁ - 1| ≤ η
  C₀ : |C K b ℓ P₀| ≤ η
  C₁ : |C K b ℓ P₁ - c| ≤ η
  /-- the laws of the two loss tables almost agree -/
  tables : ∀ S : Set (Ix K b → ℝ), MeasurableSet S →
    |(sample K b P₀).real {x | table ℓ x ∈ S} - (sample K b P₁).real {x | table ℓ x ∈ S}| ≤ η
  /-- the textbook interval is valid under `P₀` and undercovers under `P₁` -/
  usual₀ : 1 - α - η ≤ (sample K b P₀).real {x | |cv (table ℓ x) - target ℓ P₀ x| ≤ z * √(D K b ℓ P₀ / ((K : ℝ) * b))}
  usual₁ : (sample K b P₁).real {x | |cv (table ℓ x) - target ℓ P₁ x| ≤ z * √(D K b ℓ P₁ / ((K : ℝ) * b))}
    ≤ 2 * Phi (z / √(1 + c)) - 1 + η
  /-- every interval `[lo, hi]` that reads only the loss table (and possibly an independent seed
  `u`) and covers `R̄` with probability at least `1-α` under `P₁` has expected width at least
  `√(1+c) - η` times the textbook width under `P₀` -/
  width : ∀ (U : Type) (_ : MeasurableSpace U) (ν : Measure U), IsProbabilityMeasure ν →
    ∀ lo hi : (Ix K b → ℝ) × U → ℝ, Measurable lo → Measurable hi →
      1 - α ≤ ((sample K b P₁).prod ν).real
        {q | lo (table ℓ q.1, q.2) ≤ target ℓ P₁ q.1 ∧ target ℓ P₁ q.1 ≤ hi (table ℓ q.1, q.2)} →
      ENNReal.ofReal ((√(1 + c) - η) * (2 * z * √(D K b ℓ P₀ / ((K : ℝ) * b))))
        ≤ ∫⁻ q, ENNReal.ofReal (hi (table ℓ q.1, q.2) - lo (table ℓ q.1, q.2)) ∂((sample K b P₀).prod ν)

/-- For all `K ≥ 2`, `b ≥ 1`, `0 < α < 1`, `η > 0`, all `k`, step sizes `h > 0` and numbers of
steps `t ≥ 1`, for mirror descent with `s = 2k+1`: there are finitely many features and two
balanced two-class populations whose labels almost take only the values `±A` for which all
conclusions of `PairTo` hold with `c = gain K k`; and on both populations the trained models
classify almost everything correctly by sign (`Accurate`). -/
def MirrorPrice : Prop :=
  ∀ (K b : ℕ), 2 ≤ K → 1 ≤ b → ∀ α z η : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 → 0 < η →
    ∀ (k : ℕ) (h : ℝ) (t : ℕ), 0 < h → 1 ≤ t →
      ∃ (ι : Type) (_ : Fintype ι) (P₀ P₁ : Measure (ℝ × (ι → ℝ))), TwoClass η P₀ ∧ TwoClass η P₁ ∧
        Accurate K b (fun S => mirror (2 * k + 1) h S t) η P₀ ∧ Accurate K b (fun S => mirror (2 * k + 1) h S t) η P₁ ∧
        PairTo K b (squareRule fun S => mirror (2 * k + 1) h S t) α z (gain K k) η P₀ P₁

/-- Numbers. For `k = 0` (gradient descent) the price is `√2` for every number of folds; from
four folds on, `k = 1` (`q = 4/3`) already exceeds `√2`; for five folds and `k = 3` (`q = 8/7`)
it is about 1.604; for ten folds and `k = 8` (`q = 18/17`) about 2.099. For comparison, the
extremal value `√(1+μ_K)` over all learners is about 1.639 for five folds and 2.123 for ten. -/
def MirrorNumbers : Prop :=
  (∀ K : ℕ, 2 ≤ K → gain K 0 = 1) ∧ (∀ K : ℕ, 4 ≤ K → 1 < gain K 1) ∧
  gain 5 3 = 172823 / 109824 ∧ 1.604 ≤ √(1 + gain 5 3) ∧ √(1 + gain 5 3) ≤ 1.6044 ∧
  2.099 ≤ √(1 + gain 10 8) ∧ √(1 + gain 10 8) ≤ 2.1

/-- `𝓕` is mirror descent with potential exponent `q = (s+1)/s`, `s = 2k+1`; step size and number
of steps may vary arbitrarily with the fold size. -/
def IsMirror (k : ℕ) (𝓕 : Trainer) : Prop :=
  ∃ (h : ℕ → ℝ) (t : ℕ → ℕ), ∀ b, 1 ≤ b → 0 < h b ∧ 1 ≤ t b ∧
    ∀ (ι : Type) [Fintype ι] (S : Multiset (ℝ × (ι → ℝ))), 𝓕 b ι S = mirror (2 * k + 1) (h b) S (t b)

/-- The limit `n → ∞` for a method that knows in advance which mirror descent the learner is
(potential, step size, number of steps) and that the data are a balanced two-class Gaussian
mixture. A method that reads only the loss table and is asymptotically valid on these problems
has asymptotic cost at least `√(1 + gain K k)` (1.604 for five folds and `k = 3`). The interval
`R̂ ± √(1+μ_{K,b})·z√(D̂/n)` is asymptotically valid with cost `√(1+μ_K)` (about 1.639 for five
folds), so the least asymptotic cost lies between these two numbers. There is a sequence of such
problems along which the coverage of the textbook interval `R̂ ± z√(D̂/n)` tends to `2Φ(z/√(1 +
gain K k)) - 1` (about 77.8% for five folds, `k = 3`, nominal 95%). -/
def MirrorClass : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ (k : ℕ) (𝓕 : Trainer), IsMirror k 𝓕 → ∀ α z : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 →
    (∀ (M : Method K) (r : ℝ), M.ValidOnTwoClass 𝓕 α → M.CostOnTwoClass 𝓕 z r → √(1 + gain K k) ≤ r) ∧
    (∃ M : Method K, (∀ b, 1 ≤ b → ∀ T u r, ((T, u), r) ∈ M.region b ↔
        |cv T - r| ≤ √(1 + mu K b) * (z * √(varHat T / ((K : ℝ) * b)))) ∧
      M.ValidOnTwoClass 𝓕 α ∧ M.CostOnTwoClass 𝓕 z √(1 + muLim K)) ∧
    ∃ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (Q : ∀ m, Measure (ℝ × (ι m → ℝ))), TwoClassSeq K 𝓕 b Q ∧
      Tendsto (fun m => usual K (b m) (squareRule (𝓕 (b m) (ι m))) (Q m) z) atTop
        (𝓝 (2 * Phi (z / √(1 + gain K k)) - 1))

end OnePage
