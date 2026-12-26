import PolyPrice.Duo
/-! # Arbitrary measurable confidence sets -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable CVNet
universe u v

/-- The interval with endpoints `A`, `B`, as a measurable set. -/
def Between {X : Type*} (A B : X → ℝ) : Set (X × ℝ) := {w | A w.1 ≤ w.2 ∧ w.2 ≤ B w.1}

lemma measurableSet_between {X : Type*} [MeasurableSpace X] {A B : X → ℝ} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet (Between A B) :=
  (measurableSet_le (hA.comp measurable_fst) measurable_snd).inter (measurableSet_le measurable_snd (hB.comp measurable_fst))

lemma volume_between {X : Type*} (A B : X → ℝ) (p : X) : volume {r : ℝ | (p, r) ∈ Between A B} = ENNReal.ofReal (B p - A p) :=
  Real.volume_Icc (a := A p) (b := B p)

section
variable {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- Probability that a confidence set `C`, computed from the loss table, covers `R̄`. -/
noncomputable def tableSetCover (ν : Measure 𝒰) (C : Set (((Pt κ.K I.b → ℝ) × 𝒰) × ℝ)) : ℝ :=
  (I.law.prod ν).real {q | ((tbl I q.1, q.2), I.cv.Rbar I.P q.1) ∈ C}

/-- Expected length (Lebesgue measure) of the same set; values in `[0, ∞]`, equal to `∞` when not
integrable. -/
noncomputable def tableSetSize (ν : Measure 𝒰) (C : Set (((Pt κ.K I.b → ℝ) × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((tbl I q.1, q.2), r) ∈ C} ∂I.law.prod ν

lemma tableSetCover_between (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) :
    tableSetCover I ν (Between A B) = tableCover I ν A B := rfl

lemma tableSetSize_between (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) :
    tableSetSize I ν (Between A B) = tableWidth I ν A B :=
  lintegral_congr fun q => volume_between A B (tbl I q.1, q.2)

end

/-- The loss tables of the two populations cannot be told apart: every measurable event about the
loss table and an independent seed has probabilities on the hard and easy side that differ by at
most `ε`. -/
def TableAlike {κ : Const} {b : ℕ} (D : Duo κ b) (ε : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (W : Set ((Pt κ.K b → ℝ) × 𝒰)), MeasurableSet W →
    |(D.hard.law.prod ν).real {q | (tbl D.hard q.1, q.2) ∈ W} - (D.easy.law.prod ν).real {q | (tbl D.easy q.1, q.2) ∈ W}| ≤ ε
end PolyPrice
