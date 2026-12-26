import PolyPrice.SetRead
/-! # Keeping the loss table of every step -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable CVNet
universe u v

section
variable {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- All loss tables along the training path: the loss at every sample point of the held-out model
after step `t`, for `t = 0, …, T`. -/
noncomputable def pathTbl (x : Pt κ.K I.b → I.Z) : Fin (κ.T + 1) → Pt κ.K I.b → ℝ := fun t p => (I.S.toCV t).loss x p ∅

lemma pathTbl_last (x : Pt κ.K I.b → I.Z) : pathTbl I x (Fin.last κ.T) = tbl I x := rfl

/-- Probability that a confidence set `C`, computed from all `T+1` tables, covers `R̄`: given the
tables `t` and the seed `u`, the reported set is `{r | ((t, u), r) ∈ C}`. -/
noncomputable def setCover (ν : Measure 𝒰) (C : Set (((Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰) × ℝ)) : ℝ :=
  (I.law.prod ν).real {q | ((pathTbl I q.1, q.2), I.cv.Rbar I.P q.1) ∈ C}

/-- Expected length (Lebesgue measure) of the same set; values in `[0, ∞]`, equal to `∞` when not
integrable. -/
noncomputable def setSize (ν : Measure 𝒰) (C : Set (((Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((pathTbl I q.1, q.2), r) ∈ C} ∂I.law.prod ν

/-- Probability that an interval `[A, B]`, computed from all `T+1` tables, covers `R̄`. -/
noncomputable def pathCover (ν : Measure 𝒰) (A B : (Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ :=
  (I.law.prod ν).real {q | A (pathTbl I q.1, q.2) ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ B (pathTbl I q.1, q.2)}

/-- Expected width of the same interval; values in `[0, ∞]`, equal to `∞` when not integrable. -/
noncomputable def pathWidth (ν : Measure 𝒰) (A B : (Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (B (pathTbl I q.1, q.2) - A (pathTbl I q.1, q.2)) ∂I.law.prod ν

lemma measurable_last {K b T : ℕ} : Measurable fun q : (Fin (T + 1) → Pt K b → ℝ) × 𝒰 => (q.1 (Fin.last T), q.2) := by fun_prop

lemma pathCover_last (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) :
    pathCover I ν (fun q => A (q.1 (Fin.last κ.T), q.2)) (fun q => B (q.1 (Fin.last κ.T), q.2)) = tableCover I ν A B := rfl

lemma pathWidth_last (ν : Measure 𝒰) (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) :
    pathWidth I ν (fun q => A (q.1 (Fin.last κ.T), q.2)) (fun q => B (q.1 (Fin.last κ.T), q.2)) = tableWidth I ν A B := rfl

lemma setCover_between (ν : Measure 𝒰) (A B : (Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰 → ℝ) :
    setCover I ν (Between A B) = pathCover I ν A B := rfl

lemma setSize_between (ν : Measure 𝒰) (A B : (Fin (κ.T + 1) → Pt κ.K I.b → ℝ) × 𝒰 → ℝ) :
    setSize I ν (Between A B) = pathWidth I ν A B :=
  lintegral_congr fun q => volume_between A B (pathTbl I q.1, q.2)

end

/-- Lower bound when only the loss table is kept, for one `Duo`: every measurable confidence set
(an independent seed is allowed) that covers `R̄` with probability at least `1-α-δ` on the hard
population has expected length at least `q` times the textbook width `2z_{α/2}√(D/n)` on the easy
one. -/
def TablePays {κ : Const} {b : ℕ} (D : Duo κ b) (α δ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set (((Pt κ.K b → ℝ) × 𝒰) × ℝ)),
    MeasurableSet C → 1 - α - δ ≤ tableSetCover D.hard ν C →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ tableSetSize D.easy ν C

/-- The same statement for confidence sets that read all `T+1` loss tables along the training
path. -/
def PathPays {κ : Const} {b : ℕ} (D : Duo κ b) (α δ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ)),
    MeasurableSet C → 1 - α - δ ≤ setCover D.hard ν C →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ setSize D.easy ν C

/-- The loss tables along the whole training path cannot be told apart: every measurable event
about the `T+1` tables and an independent seed has probabilities on the two populations that
differ by at most `ε`. In particular no test based on the loss tables separates the two
populations. -/
def PathAlike {κ : Const} {b : ℕ} (D : Duo κ b) (ε : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (W : Set ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰)), MeasurableSet W →
    |(D.hard.law.prod ν).real {q | (pathTbl D.hard q.1, q.2) ∈ W} - (D.easy.law.prod ν).real {q | (pathTbl D.easy q.1, q.2) ∈ W}| ≤ ε

lemma PathAlike.mono {κ : Const} {b : ℕ} {D : Duo κ b} {ε ε' : ℝ} (h : PathAlike.{v} D ε) (hε : ε ≤ ε') : PathAlike.{v} D ε' :=
  fun 𝒰 _ ν _ W hW => (h 𝒰 ν W hW).trans hε

lemma PathPays.table {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q : ℝ} (h : PathPays.{v} D α δ q) : TablePays.{v} D α δ q := by
  intro 𝒰 _ ν _ C hC hc
  have m : Measurable fun w : ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ => ((w.1.1 (Fin.last κ.T), w.1.2), w.2) := by fun_prop
  exact h 𝒰 ν {w | ((w.1.1 (Fin.last κ.T), w.1.2), w.2) ∈ C} (m hC) hc

lemma TablePays.interval {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q : ℝ} (h : TablePays.{v} D α δ q) (𝒰 : Type v) [MeasurableSpace 𝒰]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Pt κ.K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hc : 1 - α - δ ≤ tableCover D.hard ν A B) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ tableWidth D.easy ν A B :=
  (h 𝒰 ν (Between A B) (measurableSet_between hA hB) hc).trans_eq (tableSetSize_between D.easy ν A B)

lemma PathPays.interval {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q : ℝ} (h : PathPays.{v} D α δ q) (𝒰 : Type v) [MeasurableSpace 𝒰]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hc : 1 - α - δ ≤ pathCover D.hard ν A B) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.dE / D.easy.n))) ≤ pathWidth D.easy ν A B :=
  (h 𝒰 ν (Between A B) (measurableSet_between hA hB) hc).trans_eq (setSize_between D.easy ν A B)

lemma TablePays.mono {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q q' : ℝ} (hz : 0 ≤ zq (α / 2)) (h : TablePays.{v} D α δ q)
    (hq : q' ≤ q) : TablePays.{v} D α δ q' := fun 𝒰 _ ν _ C hC hc =>
  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hq (by positivity))).trans (h 𝒰 ν C hC hc)

lemma PathPays.mono {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q q' : ℝ} (hz : 0 ≤ zq (α / 2)) (h : PathPays.{v} D α δ q)
    (hq : q' ≤ q) : PathPays.{v} D α δ q' := fun 𝒰 _ ν _ C hC hc =>
  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hq (by positivity))).trans (h 𝒰 ν C hC hc)

/-- The numbers of the two populations: the within-fold variances are one and the same number,
close to 1; the true variance is close to `1+c` on the hard side and to 1 on the easy side; the
three lower bounds serve the coverage theorem. -/
structure Duo.Near {κ : Const} {b : ℕ} (D : Duo κ b) (c ε : ℝ) : Prop where
  dH_eq : D.dH = D.dE
  dH : |D.dH - 1| ≤ ε
  dE : |D.dE - 1| ≤ ε
  s2H : |D.s2H - (1 + c)| ≤ ε
  s2E : |D.s2E - 1| ≤ ε
  s2E_dE : |D.s2E - D.dE| ≤ ε
  s2H_ge : 1 ≤ D.s2H
  s2E_ge : 1 ≤ D.s2E
  dE_ge : 1 ≤ D.dE

lemma Duo.Near.mono {κ : Const} {b : ℕ} {D : Duo κ b} {c ε ε' : ℝ} (h : D.Near c ε) (hε : ε ≤ ε') : D.Near c ε' :=
  ⟨h.dH_eq, h.dH.trans hε, h.dE.trans hε, h.s2H.trans hε, h.s2E.trans hε, h.s2E_dE.trans hε, h.s2H_ge, h.s2E_ge, h.dE_ge⟩

end PolyPrice
