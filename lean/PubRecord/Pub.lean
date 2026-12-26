import PubRecord.Stat
import PolyPrice.Path
/-! # Public records: the terms used in the statements -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- Loss column of the first learner after step `t`, `t = 0, …, T₁`; the last one is the column
usually published. -/
noncomputable def lossA (x : Pt κ₁.K J.b → J.Z) : Fin (κ₁.T + 1) → Pt κ₁.K J.b → ℝ := fun t p => (J.S.toCV t).loss x p ∅

/-- Loss column of the second learner after step `t`, `t = 0, …, T₂`. -/
noncomputable def lossB (x : Pt κ₁.K J.b → J.Z) : Fin (κ₂.T + 1) → Pt κ₁.K J.b → ℝ := fun t p => (J.S'.toCV t).loss x p ∅

/-- Format of the public record: the loss columns of both learners at every step and two exact
values of `s²`. -/
abbrev PubIn (K b T₁ T₂ : ℕ) : Type :=
  ((Fin (T₁ + 1) → Pt K b → ℝ) × (Fin (T₂ + 1) → Pt K b → ℝ)) × (ℝ × ℝ)

/-- The public record: the loss columns of both learners at every step together with the exact
`s² = E[(√n(R̂ - R̄))²]` of each learner (so both true standard errors `√(s²/n)` are known
exactly). -/
noncomputable def pub (x : Pt κ₁.K J.b → J.Z) : PubIn κ₁.K J.b κ₁.T κ₂.T :=
  ((lossA J x, lossB J x), (J.cvA.s2 J.P, J.cvB.s2 J.P))

/-- The quantity to be covered: the difference of the true risks, `R̄¹ - R̄²`. -/
noncomputable def gap (x : Pt κ₁.K J.b → J.Z) : ℝ := J.cvA.Rbar J.P x - J.cvB.Rbar J.P x

/-- Probability that a confidence set `C`, computed from the public record and an independent
seed `ν`, covers `R̄¹ - R̄²`: given the record `r` and the seed `u`, the reported set is `{t |
((r, u), t) ∈ C}`. -/
noncomputable def pubSetCover (ν : Measure 𝒰) (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) : ℝ :=
  (J.law.prod ν).real {q | ((pub J q.1, q.2), gap J q.1) ∈ C}

/-- Expected length (Lebesgue measure) of the same set; values in `[0, ∞]`, equal to `∞` when not
integrable. -/
noncomputable def pubSetSize (ν : Measure 𝒰) (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {t : ℝ | ((pub J q.1, q.2), t) ∈ C} ∂J.law.prod ν

/-- Probability that an interval `[A, B]`, computed from the public record and an independent
seed `ν`, covers `R̄¹ - R̄²`. -/
noncomputable def pubCover (ν : Measure 𝒰) (A B : PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰 → ℝ) : ℝ :=
  (J.law.prod ν).real {q | A (pub J q.1, q.2) ≤ gap J q.1 ∧ gap J q.1 ≤ B (pub J q.1, q.2)}

/-- Expected width of the same interval (a reversed interval counts as width zero); values in
`[0, ∞]`, equal to `∞` when not integrable. -/
noncomputable def pubWidth (ν : Measure 𝒰) (A B : PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (B (pub J q.1, q.2) - A (pub J q.1, q.2)) ∂J.law.prod ν

lemma pubSetCover_between (ν : Measure 𝒰) (A B : PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰 → ℝ) :
    pubSetCover J ν (Between A B) = pubCover J ν A B := rfl

lemma pubSetSize_between (ν : Measure 𝒰) (A B : PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰 → ℝ) :
    pubSetSize J ν (Between A B) = pubWidth J ν A B :=
  lintegral_congr fun q => volume_between A B (pub J q.1, q.2)

end

/-- Two learners with the same training rule `S₁`, `S₂` (they differ only in the score, see
`same`), one sample size, and two populations `PH` (hard) and `PE` (easy); all four pairs
(learner, population) satisfy `GDHyp` with the same constants `κ`. The remaining fields are the
ordinary properties of the training rule listed in `PolyPrice.Duo`. -/
structure Pair (κ : Const) (b : ℕ) where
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
  S₁ : GDSpec Z Θ E κ.K b
  S₂ : GDSpec Z Θ E κ.K b
  /-- the two learners differ only in the score -/
  same : S₂ = { S₁ with score := S₂.score, meas_score := S₂.meas_score }
  PH : Measure Z
  PE : Measure Z
  [hPH : IsProbabilityMeasure PH]
  [hPE : IsProbabilityMeasure PE]
  hyp₁H : GDHyp S₁ PH κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp
  hyp₂H : GDHyp S₂ PH κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp
  hyp₁E : GDHyp S₁ PE κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp
  hyp₂E : GDHyp S₂ PE κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp
  trainLoss : Z → E → ℝ
  isGrad : ∀ z e, HasGradientAt (trainLoss z) (S₁.grad z e) e
  fullBatch : ∀ k t s, S₁.wt k t s = 1
  sameInit : ∀ k k', S₁.init k = S₁.init k'
  noMomentum : ∀ t, S₁.mom t = 0
  noDecay : ∀ t, S₁.keep t = 1 ∧ S₁.ext t = 0

namespace Pair
variable {κ : Const} {b : ℕ} (D : Pair κ b)

attribute [instance] Pair.mZ Pair.nΘ Pair.iΘ Pair.fΘ Pair.mΘ Pair.bΘ Pair.nE Pair.iE Pair.fE Pair.cE Pair.mE Pair.bE Pair.hPH Pair.hPE

/-- The two runs on the hard population. -/
abbrev hard : Duel.{0} κ κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PH, S := D.S₁, hyp := D.hyp₁H,
    Θ' := D.Θ, E' := D.E, S' := D.S₂, hyp' := D.hyp₂H }

/-- The two runs on the easy population; training rule, scores and sample size as for `hard`. -/
abbrev easy : Duel.{0} κ κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PE, S := D.S₁, hyp := D.hyp₁E,
    Θ' := D.Θ, E' := D.E, S' := D.S₂, hyp' := D.hyp₂E }

end Pair

/-- The price of reading only the public record: every measurable confidence set `C`, possibly
with an independent seed, that reads the public record (the loss columns of both learners at
every step and both exact standard errors) and covers `R̄¹ - R̄²` with probability at least
`1-α-δ` on the hard population has expected length at least `q` times the textbook width
`2z_{α/2}√(D_diff/n)` of the difference on the easy one. -/
def PubPays {κ : Const} {b : ℕ} (D : Pair κ b) (α δ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ)),
    MeasurableSet C → 1 - α - δ ≤ pubSetCover D.hard ν C →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n))) ≤ pubSetSize D.easy ν C

lemma PubPays.interval {κ : Const} {b : ℕ} {D : Pair κ b} {α δ q : ℝ} (h : PubPays.{v} D α δ q) (𝒰 : Type v) [MeasurableSpace 𝒰]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : PubIn κ.K b κ.T κ.T × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hc : 1 - α - δ ≤ pubCover D.hard ν A B) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n))) ≤ pubWidth D.easy ν A B :=
  (h 𝒰 ν (Between A B) (measurableSet_between hA hB) hc).trans_eq (pubSetSize_between D.easy ν A B)

/-- The numbers of the two learners on the two populations. `s2_*`: the four true variances are
exactly equal, so neither standard error carries information on which population is present. `d₁H
… d₂E`: the four within-fold variances are close to 1. `dH`, `dE`: the within-fold variance of
the difference is close to 2. `cH`, `cE`: the ratio `C/D` of the difference is close to `c` on
the hard side and to 0 on the easy side (`s² = D + C` always holds). -/
structure Pair.Near {κ : Const} {b : ℕ} (D : Pair κ b) (c ε : ℝ) : Prop where
  s2_AB : D.hard.cvA.s2 D.PH = D.hard.cvB.s2 D.PH
  s2_HE : D.hard.cvA.s2 D.PH = D.easy.cvA.s2 D.PE
  s2_HE' : D.hard.cvA.s2 D.PH = D.easy.cvB.s2 D.PE
  d₁H : |D.hard.cvA.Dn D.PH - 1| ≤ ε
  d₂H : |D.hard.cvB.Dn D.PH - 1| ≤ ε
  d₁E : |D.easy.cvA.Dn D.PE - 1| ≤ ε
  d₂E : |D.easy.cvB.Dn D.PE - 1| ≤ ε
  dH : |D.hard.diff.Dn D.PH - 2| ≤ ε
  dE : |D.easy.diff.Dn D.PE - 2| ≤ ε
  cH : |D.hard.diff.Cn D.PH / D.hard.diff.Dn D.PH - c| ≤ ε
  cE : |D.easy.diff.Cn D.PE / D.easy.diff.Dn D.PE| ≤ ε

end PubRecord
