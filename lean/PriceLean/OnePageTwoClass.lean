import PriceLean.OnePageRidge
/-! # One page on ridge regression and gradient descent for two classes -/
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OnePage

section Defs
variable {ι : Type} [Fintype ι]

/-- The `i`-th partial derivative of the objective `ridgeObj lam S`; for `lam = 0` it is that of
the average squared loss. (`grad_isDeriv` proves that it is the partial derivative.) -/
noncomputable def grad (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) (i : ι) : ℝ :=
  (S.map fun z => (∑ j, z.2 j * w j - z.1) * z.2 i).sum / Multiset.card S + lam * w i

/-- Full-batch gradient descent: `t` steps of step size `h`, started at `0`. -/
noncomputable def descend (h lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i => descend h lam S t i - h * grad lam S (descend h lam S t) i

/-- Two classes of weight one half each: points of one class have law `P`, points of the other
are points of `P` negated as a whole, `(y,x) ↦ (-y,-x)`. -/
noncomputable def mix (P : Measure (ℝ × (ι → ℝ))) : Measure (ℝ × (ι → ℝ)) :=
  (2⁻¹ : ENNReal) • P + (2⁻¹ : ENNReal) • P.map fun z => -z

/-- A balanced two-class Gaussian mixture whose label almost takes only the values `±A`: label
and features are jointly Gaussian within each class, and there is `A > 0` such that `|y|/A` is
further than `η` from 1 with probability at most `η`. -/
structure TwoClass (η : ℝ) (Q : Measure (ℝ × (ι → ℝ))) : Prop where
  mixture : ∃ P, IsGaussian P ∧ Q = mix P
  labels : ∃ A : ℝ, 0 < A ∧ Q.real {z | η < |(|z.1| / A) - 1|} ≤ η

end Defs

/-- All conclusions for one learning rule and one pair of populations, with errors at most `η`;
`z` is the `1-α/2` quantile of the standard normal. -/
structure PairAt (K b : ℕ) {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z) (α z η : ℝ) (P₀ P₁ : Measure Z) : Prop where
  square₀ : Square K b ℓ P₀
  square₁ : Square K b ℓ P₁
  /-- the within-fold variance is almost 1 on both sides; the cross-fold covariance is almost 0
  under `P₀` and almost 1 under `P₁` -/
  D₀ : |D K b ℓ P₀ - 1| ≤ η
  D₁ : |D K b ℓ P₁ - 1| ≤ η
  C₀ : |C K b ℓ P₀| ≤ η
  C₁ : |C K b ℓ P₁ - 1| ≤ η
  /-- the laws of the two loss tables almost agree -/
  tables : ∀ S : Set (Ix K b → ℝ), MeasurableSet S →
    |(sample K b P₀).real {x | table ℓ x ∈ S} - (sample K b P₁).real {x | table ℓ x ∈ S}| ≤ η
  /-- the textbook interval is valid under `P₀` and undercovers under `P₁` -/
  usual₀ : 1 - α - η ≤ (sample K b P₀).real {x | |cv (table ℓ x) - target ℓ P₀ x| ≤ z * √(D K b ℓ P₀ / ((K : ℝ) * b))}
  usual₁ : (sample K b P₁).real {x | |cv (table ℓ x) - target ℓ P₁ x| ≤ z * √(D K b ℓ P₁ / ((K : ℝ) * b))}
    ≤ 2 * Phi (z / √2) - 1 + η
  /-- every interval `[lo, hi]` that reads only the loss table (and possibly an independent seed
  `u`) and covers `R̄` with probability at least `1-α` under `P₁` has expected width at least `√2
  - η` times the textbook width under `P₀` -/
  width : ∀ (U : Type) (_ : MeasurableSpace U) (ν : Measure U), IsProbabilityMeasure ν →
    ∀ lo hi : (Ix K b → ℝ) × U → ℝ, Measurable lo → Measurable hi →
      1 - α ≤ ((sample K b P₁).prod ν).real
        {q | lo (table ℓ q.1, q.2) ≤ target ℓ P₁ q.1 ∧ target ℓ P₁ q.1 ≤ hi (table ℓ q.1, q.2)} →
      ENNReal.ofReal ((√2 - η) * (2 * z * √(D K b ℓ P₀ / ((K : ℝ) * b))))
        ≤ ∫⁻ q, ENNReal.ofReal (hi (table ℓ q.1, q.2) - lo (table ℓ q.1, q.2)) ∂((sample K b P₀).prod ν)

/-- For all `K ≥ 2`, `b ≥ 1`, `0 < α < 1` and `η > 0`: for ridge regression with any penalty `lam
> 0`, and for gradient descent with any step size `h > 0`, weight decay `lam ≥ 0` (`h·lam < 2`)
and number of steps `t ≥ 1`, there are finitely many features and two balanced two-class
populations whose labels almost take only the values `±A` for which all conclusions of `PairAt`
hold. -/
def TwoClassPrice : Prop :=
  ∀ (K b : ℕ), 2 ≤ K → 1 ≤ b → ∀ α z η : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 → 0 < η →
    (∀ lam : ℝ, 0 < lam → ∃ (ι : Type) (_ : Fintype ι) (P₀ P₁ : Measure (ℝ × (ι → ℝ))), TwoClass η P₀ ∧ TwoClass η P₁ ∧
      ∀ fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ, IsRidge lam fit → PairAt K b (squareRule fit) α z η P₀ P₁) ∧
    (∀ (h lam : ℝ) (t : ℕ), 0 < h → 0 ≤ lam → h * lam < 2 → 1 ≤ t →
      ∃ (ι : Type) (_ : Fintype ι) (P₀ P₁ : Measure (ℝ × (ι → ℝ))), TwoClass η P₀ ∧ TwoClass η P₁ ∧
        PairAt K b (squareRule fun S => descend h lam S t) α z η P₀ P₁)

/-- A family of training procedures, one for every fold size `b` and every feature index set `ι`;
`𝓕 b ι S` are the weights trained on the sample `S`. -/
abbrev Trainer : Type 1 := ∀ (_ : ℕ) (ι : Type) [Fintype ι], Multiset (ℝ × (ι → ℝ)) → ι → ℝ

/-- `𝓕` is ridge regression or gradient descent. Penalty, step size, weight decay and number of
steps may vary arbitrarily with the fold size. -/
def IsRidgeOrGD (𝓕 : Trainer) : Prop :=
  (∃ lam : ℕ → ℝ, ∀ b, 1 ≤ b → 0 < lam b ∧ ∀ (ι : Type) [Fintype ι], IsRidge (lam b) (𝓕 b ι)) ∨
  (∃ (h lam : ℕ → ℝ) (t : ℕ → ℕ), ∀ b, 1 ≤ b → 0 < h b ∧ 0 ≤ lam b ∧ h b * lam b < 2 ∧ 1 ≤ t b ∧
    ∀ (ι : Type) [Fintype ι] (S : Multiset (ℝ × (ι → ℝ))), 𝓕 b ι S = descend (h b) (lam b) S (t b))

/-- A sequence of two-class problems: the learner is `𝓕` and the loss is the squared loss; the
populations are balanced two-class Gaussian mixtures whose labels tend to take only the values
`±A`; and the sequence lies in `InClass`, the class on which the textbook interval is meant to
work. The number of features, the fold size and the population may vary with `m`. -/
structure TwoClassSeq (K : ℕ) (𝓕 : Trainer) (b : ℕ → ℕ) {ι : ℕ → Type} [∀ m, Fintype (ι m)]
    (Q : ∀ m, Measure (ℝ × (ι m → ℝ))) : Prop where
  twoClass : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, TwoClass η (Q m)
  inClass : InClass K b (fun m => squareRule (𝓕 (b m) (ι m))) Q

/-- Asymptotic validity on these problems: for every sequence of them the lower limit of the
probability of covering `R̄` is at least `1-α`. -/
def Method.ValidOnTwoClass {K : ℕ} (M : Method K) (𝓕 : Trainer) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (Q : ∀ m, Measure (ℝ × (ι m → ℝ))), TwoClassSeq K 𝓕 b Q →
    ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, 1 - α - η ≤ ((sample K (b m) (Q m)).prod (M.law (b m))).real
      {q | ((table (squareRule (𝓕 (b m) (ι m))) q.1, q.2), target (squareRule (𝓕 (b m) (ι m))) (Q m) q.1) ∈ M.region (b m)}

/-- For every such sequence, the upper limit of expected width divided by the textbook width
`2z√(D/n)` is at most `r`. -/
def Method.CostOnTwoClass {K : ℕ} (M : Method K) (𝓕 : Trainer) (z r : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (Q : ∀ m, Measure (ℝ × (ι m → ℝ))), TwoClassSeq K 𝓕 b Q →
    ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      ∫⁻ q, volume {s : ℝ | ((table (squareRule (𝓕 (b m) (ι m))) q.1, q.2), s) ∈ M.region (b m)}
          ∂((sample K (b m) (Q m)).prod (M.law (b m)))
        ≤ ENNReal.ofReal ((r + η) * (2 * z * √(D K (b m) (squareRule (𝓕 (b m) (ι m))) (Q m) / ((K : ℝ) * b m))))

/-- Knowing in advance whether the learner is ridge regression or gradient descent, knowing all
hyperparameters and knowing that the data are a balanced two-class Gaussian mixture does not
help. For every number of folds, a method that reads only the loss table and is asymptotically
valid on these problems has asymptotic cost at least `√2`. For two and three folds `√2` is
attained, by the interval `R̂ ± √(1+μ_{K,b})·z√(D̂/n)`, and the worst asymptotic coverage of the
textbook interval `R̂ ± z√(D̂/n)` on these problems is exactly `2Φ(z/√2) - 1` (about 83.4% at
nominal 95%). -/
def TwoClassExact : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ 𝓕 : Trainer, IsRidgeOrGD 𝓕 → ∀ α z : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 →
    (∀ (M : Method K) (r : ℝ), M.ValidOnTwoClass 𝓕 α → M.CostOnTwoClass 𝓕 z r → √2 ≤ r) ∧
    (K ≤ 3 → ∃ M : Method K, (∀ b, 1 ≤ b → ∀ T u r, ((T, u), r) ∈ M.region b ↔
        |cv T - r| ≤ √(1 + mu K b) * (z * √(varHat T / ((K : ℝ) * b)))) ∧
      M.ValidOnTwoClass 𝓕 α ∧ M.CostOnTwoClass 𝓕 z √2) ∧
    (K ≤ 3 →
      (∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (Q : ∀ m, Measure (ℝ × (ι m → ℝ))), TwoClassSeq K 𝓕 b Q →
        ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
          2 * Phi (z / √2) - 1 - η ≤ usual K (b m) (squareRule (𝓕 (b m) (ι m))) (Q m) z) ∧
      ∃ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (Q : ∀ m, Measure (ℝ × (ι m → ℝ))), TwoClassSeq K 𝓕 b Q ∧
        Tendsto (fun m => usual K (b m) (squareRule (𝓕 (b m) (ι m))) (Q m) z) atTop (𝓝 (2 * Phi (z / √2) - 1)))

end OnePage
