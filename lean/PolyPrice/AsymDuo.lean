import PolyPrice.Path
/-! # Training rules whose batches are fixed by index -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable CVNet
universe u v

/-- Batches fixed by sample index, one training algorithm shared by the `K` folds. At step `t`
the model `k` uses the single fold `turn k t` as batch. A round has `K-1` steps; inside a round
the fold numbers strictly decrease and the held-out fold is never used, so every training fold is
used exactly once per round. The samples of fold `j` always carry the same weight `ω j ∈ [1,
1+γ]`, whatever fold is held out and whatever the step. The data values play no role. -/
def ByIndex {K b : ℕ} (γ : ℝ) (wt : Fin K → ℕ → Pt K b → ℝ) : Prop :=
  ∃ (ω : Fin K → ℝ) (turn : Fin K → ℕ → Fin K), (∀ j, 1 ≤ ω j ∧ ω j ≤ 1 + γ) ∧ (∀ k t, turn k t ≠ k) ∧
    (∀ k t, turn k (t + (K - 1)) = turn k t) ∧ (∀ k t t', t < t' → t' < K - 1 → turn k t' < turn k t) ∧
    ∀ k t (s : Pt K b), wt k t s = if s.1 = turn k t then ω s.1 else 0

/-- Two populations, `PH` (hard) and `PE` (easy), under one training rule `S`, one sample size
`b` and one set of constants `κ`. The remaining fields are properties of the training rule: every
step uses the gradient of the pointwise training loss `trainLoss`; batches are fixed by sample
index (`ByIndex γ`); one initial value for all folds; no momentum and no decay. -/
structure BatchDuo (γ : ℝ) (κ : Const) (b : ℕ) where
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
  byIndex : ByIndex γ S.wt
  sameInit : ∀ k k', S.init k = S.init k'
  noMomentum : ∀ t, S.mom t = 0
  noDecay : ∀ t, S.keep t = 1 ∧ S.ext t = 0

namespace BatchDuo
variable {γ : ℝ} {κ : Const} {b : ℕ} (D : BatchDuo γ κ b)

attribute [instance] BatchDuo.mZ BatchDuo.nΘ BatchDuo.iΘ BatchDuo.fΘ BatchDuo.mΘ BatchDuo.bΘ BatchDuo.nE BatchDuo.iE BatchDuo.fE
  BatchDuo.cE BatchDuo.mE BatchDuo.bE BatchDuo.hPH BatchDuo.hPE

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

/-- The numbers of the two populations: the within-fold variances are one and the same number,
close to 1; the true variance is close to `1+c` on the hard side and to 1 on the easy side; the
three lower bounds serve the coverage theorem. -/
structure Near (c ε : ℝ) : Prop where
  dH_eq : D.dH = D.dE
  dH : |D.dH - 1| ≤ ε
  dE : |D.dE - 1| ≤ ε
  s2H : |D.s2H - (1 + c)| ≤ ε
  s2E : |D.s2E - 1| ≤ ε
  s2E_dE : |D.s2E - D.dE| ≤ ε
  s2H_ge : 1 ≤ D.s2H
  s2E_ge : 1 ≤ D.s2E
  dE_ge : 1 ≤ D.dE

/-- Lower bound when only loss tables are kept; the confidence set may read all `T+1` loss tables
along the training path. Every measurable confidence set (an independent seed is allowed) that
covers `R̄` with probability at least `1-α-δ` on the hard population has expected length at least
`q` times the textbook width `2z_{α/2}√(D/n)` on the easy one. -/
def PathPays (α δ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ)),
    MeasurableSet C → 1 - α - δ ≤ setCover D.hard ν C →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ setSize D.easy ν C

/-- The same statement with the true width `2z_{α/2}√(s²/n)` of the easy side as unit. -/
def PathPaysTrue (α δ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C → 1 - α - δ ≤ setCover D.hard ν C →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.s2E / D.easy.n))) ≤ setSize D.easy ν C

/-- The loss tables along the whole training path cannot be told apart: every measurable event
about the `T+1` tables and an independent seed has probabilities on the two populations that
differ by at most `ε`. -/
def PathAlike (ε : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (W : Set ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰)), MeasurableSet W →
    |(D.hard.law.prod ν).real {q | (pathTbl D.hard q.1, q.2) ∈ W} - (D.easy.law.prod ν).real {q | (pathTbl D.easy q.1, q.2) ∈ W}| ≤ ε

variable {D}

lemma Near.mono {c ε ε' : ℝ} (h : D.Near c ε) (hε : ε ≤ ε') : D.Near c ε' :=
  ⟨h.dH_eq, h.dH.trans hε, h.dE.trans hε, h.s2H.trans hε, h.s2E.trans hε, h.s2E_dE.trans hε, h.s2H_ge, h.s2E_ge, h.dE_ge⟩

lemma PathPays.mono {α δ q q' : ℝ} (hz : 0 ≤ zq (α / 2)) (h : PathPays.{v} D α δ q) (hq : q' ≤ q) : PathPays.{v} D α δ q' :=
  fun 𝒰 _ ν _ C hC hc =>
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hq (by positivity))).trans (h 𝒰 ν C hC hc)

lemma PathAlike.mono {ε ε' : ℝ} (h : PathAlike.{v} D ε) (hε : ε ≤ ε') : PathAlike.{v} D ε' :=
  fun 𝒰 _ ν _ W hW => (h 𝒰 ν W hW).trans hε

lemma PathPays.table {α δ q : ℝ} (h : PathPays.{v} D α δ q) (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {C : Set (((Pt κ.K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hc : 1 - α - δ ≤ tableSetCover D.hard ν C) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ tableSetSize D.easy ν C := by
  have m : Measurable fun w : ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ => ((w.1.1 (Fin.last κ.T), w.1.2), w.2) := by fun_prop
  exact h 𝒰 ν {w | ((w.1.1 (Fin.last κ.T), w.1.2), w.2) ∈ C} (m hC) hc

lemma PathPays.interval {α δ q : ℝ} (h : PathPays.{v} D α δ q) (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {A B : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hc : 1 - α - δ ≤ pathCover D.hard ν A B) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ pathWidth D.easy ν A B :=
  (h 𝒰 ν (Between A B) (measurableSet_between hA hB) hc).trans_eq (setSize_between D.easy ν A B)

end BatchDuo
end PolyPrice
