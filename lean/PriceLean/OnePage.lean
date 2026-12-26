import Mathlib
/-! # One page: definitions and statements, from Mathlib only -/
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OnePage

/-- Index of a point: its fold and its position inside the fold. -/
abbrev Ix (K b : ℕ) := Fin K × Fin b

/-- A learning rule: `ℓ S z` is the loss at the point `z` of the model trained on the sample `S`.
`S` is a multiset, so the rule sees neither the order of the sample nor the split into folds;
there is no random seed. -/
abbrev Rule (Z : Type) := Multiset Z → Z → ℝ

section Defs
variable {Z : Type} {K b : ℕ}

/-- Training sample of the `k`-th model: all points outside fold `k`. -/
def train (x : Ix K b → Z) (k : Fin K) : Multiset Z :=
  (Finset.univ.filter fun q : Ix K b => q.1 ≠ k).val.map x

/-- The loss table: every point is scored by the model that has not seen its fold. -/
def table (ℓ : Rule Z) (x : Ix K b → Z) : Ix K b → ℝ := fun p => ℓ (train x p.1) (x p)

/-- The cross-validation estimate `R̂`: average of the whole table. -/
noncomputable def cv (T : Ix K b → ℝ) : ℝ := (∑ p, T p) / ((K : ℝ) * b)

/-- The within-fold variance estimate `D̂`: average of the fold sample variances (divided by
`b-1`). -/
noncomputable def varHat (T : Ix K b → ℝ) : ℝ :=
  (∑ k : Fin K, ∑ i : Fin b, (T (k, i) - (∑ j : Fin b, T (k, j)) / b) ^ 2) / ((K : ℝ) * (b - 1))

variable [MeasurableSpace Z]

/-- An i.i.d. sample. -/
noncomputable def sample (K b : ℕ) (P : Measure Z) : Measure (Ix K b → Z) := Measure.pi fun _ => P

/-- Risk of the `k`-th model: expected loss at an independent new point. -/
noncomputable def risk (ℓ : Rule Z) (P : Measure Z) (x : Ix K b → Z) (k : Fin K) : ℝ := ∫ z, ℓ (train x k) z ∂P

/-- The target `R̄`: average of the risks of the `K` models. -/
noncomputable def target (ℓ : Rule Z) (P : Measure Z) (x : Ix K b → Z) : ℝ := (∑ k, risk ℓ P x k) / K

/-- Centred loss: the loss minus the risk of the model that produced it. -/
noncomputable def cent (ℓ : Rule Z) (P : Measure Z) (x : Ix K b → Z) (p : Ix K b) : ℝ :=
  table ℓ x p - risk ℓ P x p.1

/-- The within-fold variance `D`. -/
noncomputable def D (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : ℝ :=
  (∑ p : Ix K b, ∫ x, cent ℓ P x p ^ 2 ∂sample K b P) / ((K : ℝ) * b)

/-- The cross-fold covariance `C`: only pairs of points from different folds are summed. -/
noncomputable def C (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : ℝ :=
  (∑ p : Ix K b, ∑ q : Ix K b, if p.1 = q.1 then 0 else ∫ x, cent ℓ P x p * cent ℓ P x q ∂sample K b P)
    / ((K : ℝ) * b)

/-- The loss table is measurable and every entry is square integrable. It follows that the
centred losses are square integrable too (`memLp_resid_gen`), so the integrals in `D` and `C` are
genuine and not the conventional value 0 of a non-integrable function. -/
structure Square (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : Prop where
  meas : Measurable (table (K := K) (b := b) ℓ)
  loss : ∀ p : Ix K b, MemLp (fun x => table ℓ x p) 2 (sample K b P)

end Defs

/-- `μ_{K,b} = L·C((K-2)b, K-2) / C(L, K-1)` with `L = (K-1)b`. -/
noncomputable def mu (K b : ℕ) : ℝ :=
  (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1)

/-- The limit `μ_K = (K-1)((K-2)/(K-1))^{K-2}` as `b → ∞`. For five folds it equals 27/16, and
`√(1+27/16) = 1.639…`. -/
noncomputable def muLim (K : ℕ) : ℝ := ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2)

/-- Standard normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

/-- For all `K ≥ 2`, `b ≥ 1`, `0 < α < 1` (`z` is the `1-α/2` quantile of the standard normal)
and `η > 0` there are a rule and two populations `P₀`, `P₁` such that: `D = 1` on both sides and
`C = 0` under `P₀`; the laws of the two loss tables almost agree, the probabilities of every
measurable event differing by at most `η`; under `P₀` the textbook interval `R̂ ± z/√n` covers
`R̄` with probability at least `1-α-η`; and every interval `[lo, hi]` computed from the loss
table and an independent seed `u` that covers `R̄` with probability at least `1-α` under `P₁` has
expected width at least `√(1+μ_{K,b}) - η` times the textbook width `2z/√n` under `P₀`. -/
def FinitePrice : Prop :=
  ∀ (K b : ℕ), 2 ≤ K → 1 ≤ b → ∀ α z η : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 → 0 < η →
  ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P₀ P₁ : Measure Z),
    IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ Square K b ℓ P₀ ∧ Square K b ℓ P₁ ∧
    D K b ℓ P₀ = 1 ∧ D K b ℓ P₁ = 1 ∧ C K b ℓ P₀ = 0 ∧
    (∀ S : Set (Ix K b → ℝ), MeasurableSet S →
      |(sample K b P₀).real {x | table ℓ x ∈ S} - (sample K b P₁).real {x | table ℓ x ∈ S}| ≤ η) ∧
    1 - α - η ≤ (sample K b P₀).real {x | |cv (table ℓ x) - target ℓ P₀ x| ≤ z * √(1 / ((K : ℝ) * b))} ∧
    ∀ (U : Type) (_ : MeasurableSpace U) (ν : Measure U), IsProbabilityMeasure ν →
      ∀ lo hi : (Ix K b → ℝ) × U → ℝ, Measurable lo → Measurable hi →
        1 - α ≤ ((sample K b P₁).prod ν).real
          {q | lo (table ℓ q.1, q.2) ≤ target ℓ P₁ q.1 ∧ target ℓ P₁ q.1 ≤ hi (table ℓ q.1, q.2)} →
        ENNReal.ofReal ((√(1 + mu K b) - η) * (2 * z * √(1 / ((K : ℝ) * b))))
          ≤ ∫⁻ q, ENNReal.ofReal (hi (table ℓ q.1, q.2) - lo (table ℓ q.1, q.2)) ∂((sample K b P₀).prod ν)

/-- `-D ≤ C ≤ μ_{K,b}·D`, where `μ_{K,b}` cannot be replaced by a smaller number nor `-1` by a
larger one. -/
def CovarianceRange : Prop :=
  ∀ (K b : ℕ), 2 ≤ K → 1 ≤ b →
    IsLeast {κ : ℝ | ∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P : Measure Z), IsProbabilityMeasure P →
      Square K b ℓ P → C K b ℓ P ≤ κ * D K b ℓ P} (mu K b) ∧
    IsGreatest {κ : ℝ | ∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P : Measure Z), IsProbabilityMeasure P →
      Square K b ℓ P → κ * D K b ℓ P ≤ C K b ℓ P} (-1)

/-- A sequence of problems in the class: the fold size `b m` tends to infinity, the losses are
square integrable, `D̂/D → 1` in probability, and the standardised error converges in
distribution to the standard normal. -/
structure InClass (K : ℕ) (b : ℕ → ℕ) {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    (ℓ : ∀ m, Rule (Z m)) (P : ∀ m, Measure (Z m)) : Prop where
  prob : ∀ m, IsProbabilityMeasure (P m)
  size : Tendsto b atTop atTop
  two : ∀ m, 2 ≤ b m
  square : ∀ m, Square K (b m) (ℓ m) (P m)
  posD : ∀ m, 0 < D K (b m) (ℓ m) (P m)
  posS : ∀ m, 0 < D K (b m) (ℓ m) (P m) + C K (b m) (ℓ m) (P m)
  consistent : ∀ s : ℝ, 0 < s → Tendsto (fun m => (sample K (b m) (P m)).real
    {x | s * D K (b m) (ℓ m) (P m) < |varHat (table (ℓ m) x) - D K (b m) (ℓ m) (P m)|}) atTop (𝓝 0)
  normal : ∀ t : ℝ, Tendsto (fun m => (sample K (b m) (P m)).real
    {x | cv (table (ℓ m) x) - target (ℓ m) (P m) x
      ≤ t * √((D K (b m) (ℓ m) (P m) + C K (b m) (ℓ m) (P m)) / ((K : ℝ) * b m))}) atTop (𝓝 (Phi t))

/-- A method that reads only the loss table: for every fold size a measurable confidence set,
possibly with an independent seed. It knows neither the rule nor the population. -/
structure Method (K : ℕ) where
  Seed : ℕ → Type
  mSeed : ∀ b, MeasurableSpace (Seed b)
  law : ∀ b, @Measure (Seed b) (mSeed b)
  prob : ∀ b, @IsProbabilityMeasure (Seed b) (mSeed b) (law b)
  region : ∀ b, Set (((Ix K b → ℝ) × Seed b) × ℝ)
  meas : ∀ b, @MeasurableSet _ (@Prod.instMeasurableSpace _ _
    (@Prod.instMeasurableSpace _ _ inferInstance (mSeed b)) inferInstance) (region b)

attribute [instance] Method.mSeed Method.prob

/-- Asymptotic validity: for every sequence of problems in the class the lower limit of the
probability of covering `R̄` is at least `1-α`. -/
def Method.Valid {K : ℕ} (M : Method K) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ ((sample K (b m) (P m)).prod (M.law (b m))).real
        {q | ((table (ℓ m) q.1, q.2), target (ℓ m) (P m) q.1) ∈ M.region (b m)}

/-- For every sequence of problems in the class, the upper limit of expected width divided by the
textbook width `2z√(D/n)` is at most `lam`. -/
def Method.Cost {K : ℕ} (M : Method K) (z lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      ∫⁻ q, volume {r : ℝ | ((table (ℓ m) q.1, q.2), r) ∈ M.region (b m)} ∂((sample K (b m) (P m)).prod (M.law (b m)))
        ≤ ENNReal.ofReal ((lam + η) * (2 * z * √(D K (b m) (ℓ m) (P m) / ((K : ℝ) * b m))))

/-- The same requirement for sequences with `C = 0` only; there the textbook interval is
asymptotically valid. -/
def Method.CostEasy {K : ℕ} (M : Method K) (z lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → (∀ m, C K (b m) (ℓ m) (P m) = 0) → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      ∫⁻ q, volume {r : ℝ | ((table (ℓ m) q.1, q.2), r) ∈ M.region (b m)} ∂((sample K (b m) (P m)).prod (M.law (b m)))
        ≤ ENNReal.ofReal ((lam + η) * (2 * z * √(D K (b m) (ℓ m) (P m) / ((K : ℝ) * b m))))

/-- The asymptotic price is exactly `√(1+μ_K)`. Sufficient: the interval `R̂ ±
√(1+μ_{K,b})·z√(D̂/n)` is asymptotically valid and its cost is at most `√(1+μ_K)`. Necessary:
every asymptotically valid method that reads only the loss table costs at least `√(1+μ_K)`, even
if widths are counted on sequences with `C = 0` only. -/
def ExactPrice : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ α z : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 →
    (∃ M : Method K, (∀ b, 1 ≤ b → ∀ T u r, ((T, u), r) ∈ M.region b ↔
        |cv T - r| ≤ √(1 + mu K b) * (z * √(varHat T / ((K : ℝ) * b)))) ∧ M.Valid α ∧ M.Cost z √(1 + muLim K)) ∧
    ∀ (M : Method K) (lam : ℝ), M.Valid α → M.CostEasy z lam → √(1 + muLim K) ≤ lam

/-- Probability that the textbook interval `R̂ ± z√(D̂/n)` covers `R̄`. -/
noncomputable def usual {Z : Type} [MeasurableSpace Z] (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) (z : ℝ) : ℝ :=
  (sample K b P).real {x | |cv (table ℓ x) - target ℓ P x| ≤ z * √(varHat (table ℓ x) / ((K : ℝ) * b))}

/-- The worst asymptotic coverage of the textbook interval on this class is exactly
`2Φ(z/√(1+μ_K)) - 1` (about 76.8% for five folds at nominal 95%), and the loss table does not
show it. For every sequence of problems in the class the lower limit of the coverage is at least
this number. There are two sequences of problems `P₀`, `P₁` in the class with the same rules,
with `D = 1` for both and with loss-table laws whose distance tends to 0, such that the coverage
of the textbook interval tends to the nominal `1-α` under `P₀` and to this worst value under
`P₁`. -/
def WorstCoverage : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ α z : ℝ, 0 < α → α < 1 → Phi z = 1 - α / 2 →
    (∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
      (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
        2 * Phi (z / √(1 + muLim K)) - 1 - η ≤ usual K (b m) (ℓ m) (P m) z) ∧
    ∃ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m)) (P₀ P₁ : ∀ m, Measure (Z m)),
      InClass K b ℓ P₀ ∧ InClass K b ℓ P₁ ∧
      (∀ m, D K (b m) (ℓ m) (P₀ m) = 1) ∧ (∀ m, D K (b m) (ℓ m) (P₁ m) = 1) ∧
      (∀ m, ∀ S : Set (Ix K (b m) → ℝ), MeasurableSet S → |(sample K (b m) (P₀ m)).real {x | table (ℓ m) x ∈ S}
        - (sample K (b m) (P₁ m)).real {x | table (ℓ m) x ∈ S}| ≤ 1 / ((m : ℝ) + 1)) ∧
      Tendsto (fun m => usual K (b m) (ℓ m) (P₀ m) z) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun m => usual K (b m) (ℓ m) (P₁ m) z) atTop (𝓝 (2 * Phi (z / √(1 + muLim K)) - 1))

/-- Numbers for five folds: `√(1+μ_5) > 1.639`, and `μ_{5,b} ≥ μ_5` for every fold size `b ≥ 1`. -/
def FiveFold : Prop := 1.639 < √(1 + muLim 5) ∧ ∀ b : ℕ, 1 ≤ b → muLim 5 ≤ mu 5 b

end OnePage
