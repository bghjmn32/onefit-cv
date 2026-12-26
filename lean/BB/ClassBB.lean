import BB.Pack
import PriceLean.Class
/-! # Classes of problems in the black-box setting -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- A sequence of public environments: environment `m` has `b m` points per fold, input space
`Fin (N m)`, label space `Y m`, output space `O m` and evaluation loss `ev m`. -/
structure Env where
  b : ℕ → ℕ
  N : ℕ → ℕ
  Y : ℕ → Type
  O : ℕ → Type
  mY : ∀ m, MeasurableSpace (Y m)
  mO : ∀ m, MeasurableSpace (O m)
  ev : ∀ m, O m → Y m → ℝ
  mev : ∀ m, @Measurable _ _ (@Prod.instMeasurableSpace _ _ (mO m) (mY m)) _ (Function.uncurry (ev m))

attribute [instance] Env.mY Env.mO

/-- A black-box method in the environment `S`: for every `m` a measurable confidence set that
reads the whole observation of experiment `m` (the data and the function values of the `K` fold
models and of the final model), possibly with an independent seed. The method may depend on the
environment; it knows neither the rule nor the population. -/
structure BBMethod (K : ℕ) (S : Env) where
  seed : ℕ → Type
  mSeed : ∀ m, MeasurableSpace (seed m)
  law : ∀ m, @Measure (seed m) (mSeed m)
  probLaw : ∀ m, @IsProbabilityMeasure (seed m) (mSeed m) (law m)
  region : ∀ m, Set ((ObsSpace K (S.b m) (Fin (S.N m)) (S.Y m) (S.O m) × seed m) × ℝ)
  meas : ∀ m, @MeasurableSet _ (@Prod.instMeasurableSpace _ _
    (@Prod.instMeasurableSpace _ _ inferInstance (mSeed m)) inferInstance) (region m)

attribute [instance] BBMethod.mSeed BBMethod.probLaw

section
variable {K : ℕ} {S : Env}

/-- A sequence of problems in the environment `S` (for every `m` a black-box rule `A m` and a
population `P m`) lies in the class: every layer is regular (uniform inputs, measurability,
genuine integrals) and the sequence satisfies `InClass`. The type `BBRule` guarantees that a rule
is blind to the split and to the order. -/
structure BBClass (K : ℕ) (S : Env) (A : ∀ m, BBRule (Fin (S.N m)) (S.Y m) (S.O m))
    (P : ∀ m, Measure (Fin (S.N m) × S.Y m)) : Prop where
  reg : ∀ m, Regular K (S.b m) (S.ev m) (A m) (P m)
  cls : InClass K S.b (fun m => lossOf (A m) (S.ev m)) P

/-- Asymptotic validity on the whole class: for every sequence of problems in the class the lower
limit of the coverage is at least `1-α`. -/
def BBMethod.Valid (M : BBMethod K S) (α : ℝ) : Prop :=
  ∀ A P, BBClass K S A P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
    ENNReal.ofReal (1 - α - η) ≤ bbCover (A m) (S.ev m) (P m) (M.law m) (M.region m)

/-- For every sequence of problems in the class, the upper limit of expected width divided by the
textbook width `2z_{α/2}√(D_n/n)` is at most `lam`. -/
def BBMethod.CostLe (M : BBMethod K S) (α lam : ℝ) : Prop :=
  ∀ A P, BBClass K S A P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
    bbWidth (A m) (P m) (M.law m) (M.region m) ≤ ENNReal.ofReal
      ((lam + η) * plainWidth ((K : ℝ) * S.b m) α (Dn K (S.b m) (lossOf (A m) (S.ev m)) (P m)))

/-- The same, required only for sequences with `C_n/D_n → 0`, on which the textbook interval is
asymptotically valid. -/
def BBMethod.CostLeEasy (M : BBMethod K S) (α lam : ℝ) : Prop :=
  ∀ A P, BBClass K S A P →
    Tendsto (fun m => Cn K (S.b m) (lossOf (A m) (S.ev m)) (P m)
      / Dn K (S.b m) (lossOf (A m) (S.ev m)) (P m)) atTop (𝓝 0) →
    ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
    bbWidth (A m) (P m) (M.law m) (M.region m) ≤ ENNReal.ofReal
      ((lam + η) * plainWidth ((K : ℝ) * S.b m) α (Dn K (S.b m) (lossOf (A m) (S.ev m)) (P m)))

lemma BBMethod.CostLe.easy {M : BBMethod K S} {α lam : ℝ} (h : M.CostLe α lam) : M.CostLeEasy α lam :=
  fun A P hc _ => h A P hc

/-- A method that reads only the loss table, used as a black-box method: it first reads the loss
table off the observation. -/
def ofTable (S : Env) (T : TableOnly K) : BBMethod K S where
  seed m := T.seed (S.b m)
  mSeed m := T.mSeed _
  law m := T.law (S.b m)
  probLaw m := T.probLaw _
  region m := {q | ((tblOf (S.ev m) q.1.1, q.1.2), q.2) ∈ T.region (S.b m)}
  meas m := by
    have m1 : Measurable fun q : (ObsSpace K (S.b m) (Fin (S.N m)) (S.Y m) (S.O m) × T.seed (S.b m)) × ℝ =>
        ((tblOf (S.ev m) q.1.1, q.1.2), q.2) :=
      (((measurable_tblOf (S.mev m)).comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact m1 (T.meas _)

/-- In every environment, the widened interval `R̂ ± √(1+μ_{K,b})·z_{α/2}√(D̂/n)`, which reads
only the loss table, is asymptotically valid on the whole class, with expected width
asymptotically at most `√(1+μ_K)` times the textbook width. -/
theorem widened_bb (hK : 2 ≤ K) (S : Env) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (ofTable S (widened K α)).Valid α ∧ (ofTable S (widened K α)).CostLe α √(1 + muLim K) := by
  refine ⟨fun A P h η hη => ?_, fun A P h η hη => ?_⟩
  · filter_upwards [widened_valid hK hα hα1 S.b _ _ _ P h.cls η hη] with m hm
    have := (h.reg m).prob
    refine (ENNReal.ofReal_le_ofReal hm).trans (le_of_eq ?_)
    exact ofReal_measureReal
  · filter_upwards [widened_cost hK hα hα1 S.b _ _ _ P h.cls η hη] with m hm
    exact hm

end

lemma diagonal {p : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ m in atTop, p m k) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ m in atTop, p m (k m) := by
  classical
  refine ⟨fun m => Nat.findGreatest (p m) m, tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [h j, eventually_ge_atTop j] with m h1 h2
    exact Nat.le_findGreatest h2 h1
  · filter_upwards [h 0] with m h0
    exact Nat.findGreatest_spec (Nat.zero_le m) h0

end PriceOfTable.BB
