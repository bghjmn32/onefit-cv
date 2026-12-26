import BW.Link
import BW.BlackBox01
import ZO.Exact01
/-! # Black-box interval methods for classification problems -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

/-- A black-box interval method: for every `m` a pair of measurable endpoints that read the whole
observation of experiment `m`, possibly with an independent seed. -/
structure BBInterval (K : ℕ) (b : ℕ → ℕ) (X : ℕ → Type) [∀ m, MeasurableSpace (X m)] where
  seed : ℕ → Type
  mSeed : ∀ m, MeasurableSpace (seed m)
  law : ∀ m, @Measure (seed m) (mSeed m)
  probLaw : ∀ m, @IsProbabilityMeasure (seed m) (mSeed m) (law m)
  lo : ∀ m, ObsSpace K (b m) (X m) Bool Bool × seed m → ℝ
  hi : ∀ m, ObsSpace K (b m) (X m) Bool Bool × seed m → ℝ
  mlo : ∀ m, @Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (mSeed m)) inferInstance (lo m)
  mhi : ∀ m, @Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (mSeed m)) inferInstance (hi m)

attribute [instance] BBInterval.mSeed BBInterval.probLaw

section
variable {K : ℕ} {b : ℕ → ℕ} {X : ℕ → Type} [∀ m, MeasurableSpace (X m)]

/-- A sequence of black-box classification problems (number `m` consists of a rule and a
population on `X m`) belongs to the class "blind to the split, `D̂` consistent, normal limit". It
is the same class as the one used for table-only methods. -/
abbrev BBClass01 (K : ℕ) (b : ℕ → ℕ) (q : ∀ m, BProb (X m)) : Prop :=
  InClass01 K b (fun m => (q m).rule) (fun m => (q m).law)

/-- Asymptotic validity on the class: the lower limit of the coverage is at least `1-α`. -/
def BBInterval.Valid (M : BBInterval K b X) (α : ℝ) : Prop :=
  ∀ q : ∀ m, BProb (X m), BBClass01 K b q → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
    ENNReal.ofReal (1 - α - η) ≤ bbCover (q m).rule ev01 (q m).law (M.law m) (Reg (M.lo m) (M.hi m))

/-- On the class, the upper limit of expected width divided by the textbook width
`2z_{α/2}√(D/n)` is at most `c`. -/
def BBInterval.CostLe (M : BBInterval K b X) (α c : ℝ) : Prop :=
  ∀ q : ∀ m, BProb (X m), BBClass01 K b q → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
    bbWidth (q m).rule (q m).law (M.law m) (Reg (M.lo m) (M.hi m))
      ≤ ENNReal.ofReal ((c + η) * plainWidth ((K : ℝ) * b m) α ((q m).D K (b m)))

/-- The same, with widths counted only on sequences with `C/D → 0`, on which the textbook
interval is asymptotically valid. -/
def BBInterval.CostLeEasy (M : BBInterval K b X) (α c : ℝ) : Prop :=
  ∀ q : ∀ m, BProb (X m), BBClass01 K b q → Tendsto (fun m => (q m).C K (b m) / (q m).D K (b m)) atTop (𝓝 0) →
    ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
    bbWidth (q m).rule (q m).law (M.law m) (Reg (M.lo m) (M.hi m))
      ≤ ENNReal.ofReal ((c + η) * plainWidth ((K : ℝ) * b m) α ((q m).D K (b m)))

lemma BBInterval.CostLe.easy {M : BBInterval K b X} {α c : ℝ} (h : M.CostLe α c) : M.CostLeEasy α c :=
  fun q hq _ => h q hq

/-- An interval method that reads only the loss table, used as a black-box method: it first reads
the loss table off the observation. -/
noncomputable def ofTableI (b : ℕ → ℕ) (X : ℕ → Type) [∀ m, MeasurableSpace (X m)] [∀ m, Countable (X m)]
    [∀ m, MeasurableSingletonClass (X m)] (T : TableInterval K) : BBInterval K b X where
  seed m := T.seed (b m)
  mSeed m := T.mSeed (b m)
  law m := T.law (b m)
  probLaw m := T.probLaw (b m)
  lo m x := T.lo (b m) (tblOf ev01 x.1, x.2)
  hi m x := T.hi (b m) (tblOf ev01 x.1, x.2)
  mlo m := (T.mlo (b m)).comp (((measurable_tblOf (Measurable.of_discrete)).comp measurable_fst).prodMk measurable_snd)
  mhi m := (T.mhi (b m)).comp (((measurable_tblOf (Measurable.of_discrete)).comp measurable_fst).prodMk measurable_snd)

theorem widened_bb01 (hK : 2 ≤ K) [∀ m, Countable (X m)] [∀ m, MeasurableSingletonClass (X m)] {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) : (ofTableI b X (widenedI K α)).Valid α ∧ (ofTableI b X (widenedI K α)).CostLe α √(1 + muLim K) := by
  refine ⟨fun q h η hη => ?_, fun q h η hη => ?_⟩
  · filter_upwards [widenedI_valid hK hα hα1 b X _ (fun m => (q m).rule) (fun m => (q m).law) h η hη] with m hm
    have := h.prob m
    refine (ENNReal.ofReal_le_ofReal hm).trans (le_of_eq ?_)
    exact ofReal_measureReal
  · filter_upwards [widenedI_cost hK hα hα1 b X _ (fun m => (q m).rule) (fun m => (q m).law) h η hη] with m hm
    exact hm

end
end PriceOfTable.BW
