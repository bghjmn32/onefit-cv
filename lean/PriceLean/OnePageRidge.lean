import PriceLean.OnePage
/-! # One page on ridge regression -/
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OnePage

section Ridge
variable {ι : Type} [Fintype ι]

/-- Squared loss `½(y - ⟨x,w⟩)²`. -/
noncomputable def sqLoss (w : ι → ℝ) (z : ℝ × (ι → ℝ)) : ℝ := (z.1 - ∑ i, z.2 i * w i) ^ 2 / 2

/-- Objective of ridge regression: average squared loss over the training sample `S` plus
`(lam/2)·|w|²`. -/
noncomputable def ridgeObj (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) : ℝ :=
  (S.map (sqLoss w)).sum / Multiset.card S + lam / 2 * ∑ i, w i ^ 2

/-- `fit` is ridge regression with penalty `lam`: on every training sample `S`, `fit S` attains
the minimum of the objective. -/
def IsRidge (lam : ℝ) (fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ) : Prop :=
  ∀ S w, ridgeObj lam S (fit S) ≤ ridgeObj lam S w

/-- The learning rule "train first, then compute the squared loss at the test point". -/
noncomputable def squareRule (fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ) : Rule (ℝ × (ι → ℝ)) :=
  fun S z => sqLoss (fit S) z

end Ridge

/-- For all `K ≥ 2`, `b ≥ 1`, penalty `lam > 0`, `0 < α < 1` (`z` is the `1-α/2` quantile of the
standard normal) and `η > 0` there are finitely many features and two Gaussian populations `P₀`,
`P₁` such that, for ridge regression with penalty `lam`: `D` is within `η` of 1 on both sides,
and `C` is within `η` of 0 under `P₀` and of 1 under `P₁`; the laws of the two loss tables almost
agree, the probabilities of every measurable event differing by at most `η`; the textbook
interval `R̂ ± z√(D/n)` covers `R̄` with probability at least `1-α-η` under `P₀` but at most
`2Φ(z/√2) - 1 + η` under `P₁`; and every interval `[lo, hi]` that reads only the loss table (and
possibly an independent seed `u`) and covers `R̄` with probability at least `1-α` under `P₁` has
expected width at least `√2 - η` times the textbook width under `P₀`. -/
def RidgePrice : Prop :=
  ∀ (K b : ℕ), 2 ≤ K → 1 ≤ b → ∀ lam α z η : ℝ, 0 < lam → 0 < α → α < 1 → Phi z = 1 - α / 2 → 0 < η →
  ∃ (ι : Type) (_ : Fintype ι) (P₀ P₁ : Measure (ℝ × (ι → ℝ))), IsGaussian P₀ ∧ IsGaussian P₁ ∧
    ∀ fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ, IsRidge lam fit →
      Square K b (squareRule fit) P₀ ∧ Square K b (squareRule fit) P₁ ∧
      |D K b (squareRule fit) P₀ - 1| ≤ η ∧ |D K b (squareRule fit) P₁ - 1| ≤ η ∧
      |C K b (squareRule fit) P₀| ≤ η ∧ |C K b (squareRule fit) P₁ - 1| ≤ η ∧
      (∀ S : Set (Ix K b → ℝ), MeasurableSet S → |(sample K b P₀).real {x | table (squareRule fit) x ∈ S}
        - (sample K b P₁).real {x | table (squareRule fit) x ∈ S}| ≤ η) ∧
      1 - α - η ≤ (sample K b P₀).real {x | |cv (table (squareRule fit) x) - target (squareRule fit) P₀ x|
        ≤ z * √(D K b (squareRule fit) P₀ / ((K : ℝ) * b))} ∧
      (sample K b P₁).real {x | |cv (table (squareRule fit) x) - target (squareRule fit) P₁ x|
        ≤ z * √(D K b (squareRule fit) P₁ / ((K : ℝ) * b))} ≤ 2 * Phi (z / √2) - 1 + η ∧
      ∀ (U : Type) (_ : MeasurableSpace U) (ν : Measure U), IsProbabilityMeasure ν →
        ∀ lo hi : (Ix K b → ℝ) × U → ℝ, Measurable lo → Measurable hi →
          1 - α ≤ ((sample K b P₁).prod ν).real
            {q | lo (table (squareRule fit) q.1, q.2) ≤ target (squareRule fit) P₁ q.1 ∧
              target (squareRule fit) P₁ q.1 ≤ hi (table (squareRule fit) q.1, q.2)} →
          ENNReal.ofReal ((√2 - η) * (2 * z * √(D K b (squareRule fit) P₀ / ((K : ℝ) * b))))
            ≤ ∫⁻ q, ENNReal.ofReal (hi (table (squareRule fit) q.1, q.2) - lo (table (squareRule fit) q.1, q.2))
                ∂((sample K b P₀).prod ν)

/-- A sequence of ridge regression problems: the learner is always ridge regression, with penalty
`lam b` at fold size `b`; the loss is always the squared loss and the data are always Gaussian;
the number of features, the fold size and the population may vary with `m`; and the sequence lies
in `InClass`, the class on which the textbook interval is meant to work. -/
structure RidgeSeq (K : ℕ) (lam : ℕ → ℝ) (b : ℕ → ℕ) {ι : ℕ → Type} [∀ m, Fintype (ι m)]
    (fit : ∀ m, Multiset (ℝ × (ι m → ℝ)) → ι m → ℝ) (P : ∀ m, Measure (ℝ × (ι m → ℝ))) : Prop where
  ridge : ∀ m, IsRidge (lam (b m)) (fit m)
  gauss : ∀ m, IsGaussian (P m)
  inClass : InClass K b (fun m => squareRule (fit m)) P

/-- Asymptotic validity on ridge regression problems: for every sequence of them the lower limit
of the probability of covering `R̄` is at least `1-α`. -/
def Method.ValidOnRidge {K : ℕ} (M : Method K) (lam : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (fit : ∀ m, Multiset (ℝ × (ι m → ℝ)) → ι m → ℝ)
    (P : ∀ m, Measure (ℝ × (ι m → ℝ))), RidgeSeq K lam b fit P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ ((sample K (b m) (P m)).prod (M.law (b m))).real
        {q | ((table (squareRule (fit m)) q.1, q.2), target (squareRule (fit m)) (P m) q.1) ∈ M.region (b m)}

/-- For every sequence of ridge regression problems, the upper limit of expected width divided by
the textbook width `2z√(D/n)` is at most `r`. -/
def Method.CostOnRidge {K : ℕ} (M : Method K) (lam : ℕ → ℝ) (z r : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (fit : ∀ m, Multiset (ℝ × (ι m → ℝ)) → ι m → ℝ)
    (P : ∀ m, Measure (ℝ × (ι m → ℝ))), RidgeSeq K lam b fit P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      ∫⁻ q, volume {t : ℝ | ((table (squareRule (fit m)) q.1, q.2), t) ∈ M.region (b m)}
          ∂((sample K (b m) (P m)).prod (M.law (b m)))
        ≤ ENNReal.ofReal ((r + η) * (2 * z * √(D K (b m) (squareRule (fit m)) (P m) / ((K : ℝ) * b m))))

/-- Knowing in advance that the learner is ridge regression, knowing `lam` and knowing that the
data are Gaussian does not help. Here `lam` is an arbitrary positive function of the fold size: a
constant gives the objective "average loss + (lam/2)|w|²", and `a/((K-1)b)` gives "½·residual sum
of squares + (a/2)|w|²". For every number of folds, a method that reads only the loss table and
is asymptotically valid on ridge regression problems has asymptotic cost at least `√2`. For two
and three folds `√2` is attained, by the interval `R̂ ± √(1+μ_{K,b})·z√(D̂/n)`; `√2` is also the
number for the whole class, since `μ_2 = μ_3 = 1`. -/
def RidgeExactPrice : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ lam : ℕ → ℝ, (∀ b, 1 ≤ b → 0 < lam b) → ∀ α z : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 →
    (∀ (M : Method K) (r : ℝ), M.ValidOnRidge lam α → M.CostOnRidge lam z r → √2 ≤ r) ∧
    (K ≤ 3 → ∃ M : Method K, (∀ b, 1 ≤ b → ∀ T u r, ((T, u), r) ∈ M.region b ↔
        |cv T - r| ≤ √(1 + mu K b) * (z * √(varHat T / ((K : ℝ) * b)))) ∧
      M.ValidOnRidge lam α ∧ M.CostOnRidge lam z √2)

/-- For ridge regression the textbook interval fails and the loss table does not show it. For
every number of folds and every positive function `lam` there are two sequences of ridge
regression problems with the same learner and with loss-table laws whose distance tends to 0 such
that the coverage of the textbook interval `R̂ ± z√(D̂/n)` tends to the nominal `1-α` along one
of them and to `2Φ(z/√2) - 1` along the other (about 83.4% at nominal 95%). -/
def RidgeSilent : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ lam : ℕ → ℝ, (∀ b, 1 ≤ b → 0 < lam b) → ∀ α z : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 →
    ∃ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (fit : ∀ m, Multiset (ℝ × (ι m → ℝ)) → ι m → ℝ)
      (P₀ P₁ : ∀ m, Measure (ℝ × (ι m → ℝ))), RidgeSeq K lam b fit P₀ ∧ RidgeSeq K lam b fit P₁ ∧
      (∀ m : ℕ, ∀ S : Set (Ix K (b m) → ℝ), MeasurableSet S →
        |(sample K (b m) (P₀ m)).real {x | table (squareRule (fit m)) x ∈ S}
          - (sample K (b m) (P₁ m)).real {x | table (squareRule (fit m)) x ∈ S}| ≤ 1 / ((m : ℝ) + 1)) ∧
      Tendsto (fun m => usual K (b m) (squareRule (fit m)) (P₀ m) z) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun m => usual K (b m) (squareRule (fit m)) (P₁ m) z) atTop (𝓝 (2 * Phi (z / √2) - 1))

end OnePage
