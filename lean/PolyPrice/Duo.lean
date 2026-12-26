import CVNet.TraceMain
import PriceLean.Interval
import PriceLean.MuLimit
import Mathlib.Analysis.Calculus.Gradient.Basic
/-! # Hard pairs and intervals: the terms used in the statements -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable CVNet
universe u v

/-- Two populations, `PH` (hard) and `PE` (easy), under one training rule `S`, one sample size
`b` and one set of constants `κ`. The remaining fields are ordinary properties of the training
rule: every step uses the gradient of the pointwise training loss `trainLoss`; full batch (all
weights one); one initial value for all folds; no momentum and no decay. `cE` (completeness)
holds automatically in finite dimension and is listed only so that `HasGradientAt` applies. -/
structure Duo (κ : Const) (b : ℕ) where
  two_le_b : 2 ≤ b
  Z : Type
  Θ : Type
  E : Type
  [mZ : MeasurableSpace Z]
  [nΘ : NormedAddCommGroup Θ]
  [iΘ : InnerProductSpace ℝ Θ]
  [fΘ : FiniteDimensional ℝ Θ]
  [mΘ : MeasurableSpace Θ]
  [bΘ : BorelSpace Θ]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  [fE : FiniteDimensional ℝ E]
  [cE : CompleteSpace E]
  [mE : MeasurableSpace E]
  [bE : BorelSpace E]
  S : GDSpec Z Θ E κ.K b
  PH : Measure Z
  PE : Measure Z
  [hPH : IsProbabilityMeasure PH]
  [hPE : IsProbabilityMeasure PE]
  hypH : GDHyp S PH κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp
  hypE : GDHyp S PE κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp
  trainLoss : Z → E → ℝ
  isGrad : ∀ z e, HasGradientAt (trainLoss z) (S.grad z e) e
  fullBatch : ∀ k t s, S.wt k t s = 1
  sameInit : ∀ k k', S.init k = S.init k'
  noMomentum : ∀ t, S.mom t = 0
  noDecay : ∀ t, S.keep t = 1 ∧ S.ext t = 0

namespace Duo
variable {κ : Const} {b : ℕ} (D : Duo κ b)

attribute [instance] Duo.mZ Duo.nΘ Duo.iΘ Duo.fΘ Duo.mΘ Duo.bΘ Duo.nE Duo.iE Duo.fE Duo.cE Duo.mE Duo.bE Duo.hPH Duo.hPE

/-- The hard population as an instance of the class with constants `κ`. -/
abbrev hard : Inst.{0} κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PH, S := D.S, hyp := D.hypH }

/-- The easy population as an instance of the class with constants `κ`; training rule and sample
size as for `hard`. -/
abbrev easy : Inst.{0} κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PE, S := D.S, hyp := D.hypE }

/-- True variance `s² = E[(√n (R̂ - R̄))²]` on the hard side. -/
noncomputable def s2H : ℝ := D.hard.cv.s2 D.PH

/-- True variance on the easy side. -/
noncomputable def s2E : ℝ := D.easy.cv.s2 D.PE

/-- Within-fold variance `D_n` on the hard side (what the textbook estimate targets). -/
noncomputable def dH : ℝ := D.hard.cv.Dn D.PH

/-- Within-fold variance `D_n` on the easy side. -/
noncomputable def dE : ℝ := D.easy.cv.Dn D.PE

end Duo

section
variable {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- The loss table: the loss of every sample point under the model of its fold. -/
noncomputable def tbl (x : Pt κ.K I.b → I.Z) : Pt κ.K I.b → ℝ := fun p => I.cv.loss x p ∅

/-- Probability that the interval `[A, B]` covers `R̄`; the endpoints read only the loss table
and an independent seed `ν`. -/
noncomputable def tableCover (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ :=
  (I.law.prod ν).real {q | A (tbl I q.1, q.2) ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ B (tbl I q.1, q.2)}

/-- Expected width of the same interval (a reversed interval counts as width zero), with values
in `[0, ∞]`; it is `∞` when not integrable. -/
noncomputable def tableWidth (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (B (tbl I q.1, q.2) - A (tbl I q.1, q.2)) ∂I.law.prod ν

/-- The two settings of the readout: `b^ρ ≤ h ≤ b^{1-ρ}` sources per fold, and a compensation
factor of the curvature with `|w-1| ≤ 2h/b` (both `w = 1` and `w = 1/(1-h/b)`, `h ≤ b/2`,
qualify). -/
def ReadOK (ρ : ℝ) (b h : ℕ) (w : ℝ) : Prop := (b : ℝ) ^ ρ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - ρ) ∧ |w - 1| ≤ 2 * h / b

/-- Probability that the readout interval `R̂ ± z√(V̂/n)` covers `R̄`, averaged over the data,
the draw of `h` sources per fold and the signs. -/
noncomputable def readCover (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ :=
  srcMean h fun a => signMean fun e => I.law.real
    {x | I.cv.Rhat x - z * √(I.Vtr h w all a e x / I.n) ≤ I.cv.Rbar I.P x ∧
      I.cv.Rbar I.P x ≤ I.cv.Rhat x + z * √(I.Vtr h w all a e x / I.n)}

/-- Mean distance between the readout variance estimate `V̂` and a number `s`, averaged over the
data, the draw of sources and the signs; values in `[0, ∞]`, equal to `∞` when not integrable. -/
noncomputable def readErr (h : ℕ) (w : ℝ) (all : Bool) (s : ℝ) : ℝ≥0∞ :=
  (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool,
      ∫⁻ x, ENNReal.ofReal |I.Vtr h w all a e x - s| ∂I.law)
    / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))

/-- Expected width of the same interval; values in `[0, ∞]`, equal to `∞` when not integrable. -/
noncomputable def readWidth (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ≥0∞ :=
  (∑ a ∈ srcs κ.K I.b h, ∑ e : Pt κ.K I.b → Bool,
      ∫⁻ x, ENNReal.ofReal (2 * (z * √(I.Vtr h w all a e x / I.n))) ∂I.law)
    / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b))

end
end PolyPrice
