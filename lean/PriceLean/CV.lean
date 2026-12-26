import PriceLean.Interval
import PriceLean.Mu
/-! # `K`-fold cross-validation and the lower bound for methods that read only the loss table -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- Index of a data point: its fold and its position inside the fold; `n = K·b`. -/
abbrev Pt (K b : ℕ) := Fin K × Fin b

/-- A learning rule: the loss as a function of the training sample (a multiset) and the test
point. Public, non-random, invariant under permutations of the training sample. -/
abbrev Rule (Z : Type*) := Multiset Z → Z → ℝ

/-- Points outside fold `k`. -/
def outFold (K b : ℕ) (k : Fin K) : Finset (Pt K b) := Finset.univ.filter fun p => p.1 ≠ k

section Defs
variable {Z : Type*} {K b : ℕ}

/-- Training sample of fold `k`. -/
def trainSet (x : Pt K b → Z) (k : Fin K) : Multiset Z := (outFold K b k).val.map x

/-- The loss table: every point is scored by the model trained without its fold. -/
def lossTable (ℓ : Rule Z) (x : Pt K b → Z) : Pt K b → ℝ := fun p => ℓ (trainSet x p.1) (x p)

/-- The cross-validation estimate: average of the whole table. -/
noncomputable def Rhat (T : Pt K b → ℝ) : ℝ := (∑ p, T p) / ((K : ℝ) * b)

variable [MeasurableSpace Z]

/-- Risk of the fold-`k` model at an independent new point. -/
noncomputable def foldRisk (ℓ : Rule Z) (P : Measure Z) (x : Pt K b → Z) (k : Fin K) : ℝ :=
  ∫ z, ℓ (trainSet x k) z ∂P

/-- The target: average of the `K` fold risks (random). -/
noncomputable def Rbar (ℓ : Rule Z) (P : Measure Z) (x : Pt K b → Z) : ℝ :=
  (∑ k, foldRisk ℓ P x k) / K

/-- Centred loss `J_p = e_p - R_{k(p)}`. -/
noncomputable def resid (ℓ : Rule Z) (P : Measure Z) (x : Pt K b → Z) (p : Pt K b) : ℝ :=
  lossTable ℓ x p - foldRisk ℓ P x p.1

/-- Law of an i.i.d. sample. -/
noncomputable def sampleLaw (K b : ℕ) (P : Measure Z) : Measure (Pt K b → Z) := Measure.pi fun _ => P

instance (P : Measure Z) [IsProbabilityMeasure P] : IsProbabilityMeasure (sampleLaw K b P) := by
  unfold sampleLaw; infer_instance

/-- `D = n⁻¹ ∑ E J_p²`: average conditional within-fold variance. -/
noncomputable def Dn (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : ℝ :=
  (∑ p : Pt K b, ∫ x, resid ℓ P x p ^ 2 ∂sampleLaw K b P) / ((K : ℝ) * b)

/-- `C = n⁻¹ ∑_{different folds} E J_p J_q`: the cross-fold covariance term. -/
noncomputable def Cn (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : ℝ :=
  (∑ p : Pt K b, ∑ q : Pt K b,
    if p.1 = q.1 then 0 else ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P) / ((K : ℝ) * b)

/-- Law of the loss table. -/
noncomputable def tableLaw (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : Measure (Pt K b → ℝ) :=
  (sampleLaw K b P).map (lossTable ℓ)

/-- Joint law of (loss table, target). -/
noncomputable def jointLaw (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : Measure ((Pt K b → ℝ) × ℝ) :=
  (sampleLaw K b P).map fun x => (lossTable ℓ x, Rbar ℓ P x)

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Probability that a confidence set `C`, computed from the loss table and an independent seed
`u ~ ν`, covers the target `R̄`. -/
noncomputable def coverage (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ :=
  ((sampleLaw K b P).prod ν).real {q | ((lossTable ℓ q.1, q.2), Rbar ℓ P q.1) ∈ C}

/-- Expected width of a confidence set (expected Lebesgue measure, with values in `[0,∞]`). -/
noncomputable def meanWidth (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((lossTable ℓ q.1, q.2), r) ∈ C} ∂((sampleLaw K b P).prod ν)

end Defs

variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

lemma measurable_Rhat : Measurable (Rhat : (Pt K b → ℝ) → ℝ) := by unfold Rhat; fun_prop

theorem cv_width_lower_bound (ℓ : Rule Z) (P₀ P₁ : Measure Z)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hR : Measurable (Rbar (K := K) (b := b) ℓ P₁))
    (Q : Measure (Pt K b → ℝ)) [IsProbabilityMeasure Q] {v : ℝ≥0} (hv : v ≠ 0) {α ε₁ ε₂ : ℝ}
    (hT : TVLe Q (tableLaw K b ℓ P₀) ε₁)
    (hJ : TVLe (jointLaw K b ℓ P₁) (gaussTarget Q Rhat v) ε₂)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ coverage K b ℓ P₁ ν C) :
    ENNReal.ofReal (2 * √v * zq ((α + ε₁ + ε₂) / 2)) ≤ meanWidth K b ℓ P₀ ν C := by
  have m1 : Measurable fun x : Pt K b → Z => (lossTable ℓ x, Rbar ℓ P₁ x) := hℓ.prodMk hR
  have : IsProbabilityMeasure (jointLaw K b ℓ P₁) := by unfold jointLaw; infer_instance
  have : IsProbabilityMeasure (tableLaw K b ℓ P₀) := by unfold tableLaw; infer_instance
  have mS : MeasurableSet {q : ((Pt K b → ℝ) × ℝ) × 𝒰 | ((q.1.1, q.2), q.1.2) ∈ C} := by
    have : Measurable (fun q : ((Pt K b → ℝ) × ℝ) × 𝒰 => ((q.1.1, q.2), q.1.2)) := by fun_prop
    exact this hC
  have h := width_lower_bound (tableLaw K b ℓ P₀) Q (jointLaw K b ℓ P₁) ν measurable_Rhat hv
    (α := α) hT hJ hC (by
      refine hcov.trans (le_of_eq ?_)
      have e : (jointLaw K b ℓ P₁).prod ν
          = ((sampleLaw K b P₁).prod ν).map (Prod.map (fun x => (lossTable ℓ x, Rbar ℓ P₁ x)) id) := by
        rw [jointLaw]
        have := Measure.map_prod_map (sampleLaw K b P₁) ν m1 measurable_id
        rwa [Measure.map_id] at this
      rw [e, map_measureReal_apply (m1.prodMap measurable_id) mS]
      rfl)
  refine h.trans (le_of_eq ?_)
  have e : (tableLaw K b ℓ P₀).prod ν = ((sampleLaw K b P₀).prod ν).map (Prod.map (lossTable ℓ) id) := by
    rw [tableLaw]
    have := Measure.map_prod_map (sampleLaw K b P₀) ν hℓ measurable_id
    rwa [Measure.map_id] at this
  have mf : Measurable fun p : (Pt K b → ℝ) × 𝒰 => volume {r : ℝ | (p, r) ∈ C} :=
    measurable_measure_prodMk_left hC
  rw [e, lintegral_map mf (hℓ.prodMap measurable_id)]
  rfl

end PriceOfTable
