import PriceLean.CV
/-! # The black-box protocol: all data, all fold models and the final model are public -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- A black-box learning rule: labelled training sample (a multiset) ↦ model (input ↦ output). -/
abbrev BBRule (X Y O : Type*) := Multiset (X × Y) → X → O

/-- What the analyst observes, in three parts: all `n = K·b` labelled data points (numbered by
fold and position inside the fold, so the split is included); the values of the `K` fold models
on the whole input space; the values on the whole input space of the final model trained on all
`n` points. -/
abbrev ObsSpace (K b : ℕ) (X Y O : Type*) := (Pt K b → X × Y) × (Fin K → X → O) × (X → O)

/-- All `n` data points as a training set. -/
def fullSet {Z : Type*} {K b : ℕ} (d : Pt K b → Z) : Multiset Z :=
  (Finset.univ : Finset (Pt K b)).val.map d

section Defs
variable {X Y O : Type*} {K b : ℕ}

/-- A black-box rule together with an evaluation loss: train on `S`, score at the labelled point
`z = (x, y)`. -/
def lossOf (A : BBRule X Y O) (ev : O → Y → ℝ) : Rule (X × Y) := fun S z => ev (A S z.1) z.2

/-- Everything the analyst sees in one experiment: the data; for every fold `k`, the model
trained on the data outside fold `k`; and the final model trained on all the data. -/
def obs (A : BBRule X Y O) (d : Pt K b → X × Y) : ObsSpace K b X Y O :=
  (d, fun k => A (trainSet d k), A (fullSet d))

/-- Reads the loss table off the observation: point `p` is scored by the model that does not
contain its fold. -/
def tblOf (ev : O → Y → ℝ) (o : ObsSpace K b X Y O) : Pt K b → ℝ :=
  fun p => ev (o.2.1 p.1 (o.1 p).1) (o.1 p).2

lemma tblOf_obs (A : BBRule X Y O) (ev : O → Y → ℝ) (d : Pt K b → X × Y) :
    tblOf ev (obs A d) = lossTable (lossOf A ev) d := rfl

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace O]
  {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Coverage: the probability that the confidence set `C`, determined by the observation and an
independent seed `u ~ ν`, contains the target `R̄`. -/
noncomputable def bbCover (A : BBRule X Y O) (ev : O → Y → ℝ) (P : Measure (X × Y)) (ν : Measure 𝒰)
    (C : Set ((ObsSpace K b X Y O × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ((sampleLaw K b P).prod ν) {q | ((obs A q.1, q.2), Rbar (lossOf A ev) P q.1) ∈ C}

/-- Expected width: the expectation of the Lebesgue measure of the confidence set, with values in
`[0,∞]` (infinite when not integrable; no conventional value). -/
noncomputable def bbWidth (A : BBRule X Y O) (P : Measure (X × Y)) (ν : Measure 𝒰)
    (C : Set ((ObsSpace K b X Y O × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((obs A q.1, q.2), r) ∈ C} ∂((sampleLaw K b P).prod ν)

lemma measurable_tblOf {ev : O → Y → ℝ} (hev : Measurable (Function.uncurry ev))
    [Countable X] [MeasurableSingletonClass X] :
    Measurable (tblOf (K := K) (b := b) (X := X) ev) := by
  refine Measurable.of_eval fun p => ?_
  have h1 : Measurable fun o : ObsSpace K b X Y O => o.2.1 p.1 (o.1 p).1 := by
    have h2 : Measurable fun q : X × (X → O) => q.2 q.1 :=
      measurable_from_prod_countable_right fun x => measurable_pi_apply x
    exact h2.comp (f := fun o : ObsSpace K b X Y O => ((o.1 p).1, o.2.1 p.1)) (by fun_prop)
  exact hev.comp (h1.prodMk (by fun_prop))

end Defs
end PriceOfTable.BB
