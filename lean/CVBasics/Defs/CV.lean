import Mathlib

/-! # Samples, folds, learners, loss tables and the variance decomposition -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CVBasics

/-- A slot: fold number `t : Fin K` and position inside the fold `r : Fin b`. -/
abbrev Slot (K b : ℕ) := Fin K × Fin b

/-- The test fold `I_t`. -/
def testFold {K b : ℕ} (t : Fin K) : Finset (Slot K b) := univ.filter (fun i => i.1 = t)

/-- The training set `S_t = [n] \ I_t`. -/
def trainSet {K b : ℕ} (t : Fin K) : Finset (Slot K b) := univ.filter (fun i => i.1 ≠ t)

/-- The set of ordered pairs of points from different folds, `𝒫 = {(i,j) : t(i) ≠ t(j)}`. -/
def pairSet (K b : ℕ) : Finset (Slot K b × Slot K b) := univ.filter (fun p => p.1.1 ≠ p.2.1)

/-- All random inputs of one layer: the data in the slots and a seed from an arbitrary seed
space. -/
abbrev Sample (K b : ℕ) (𝒵 𝒰 : Type*) := (Slot K b → 𝒵) × 𝒰

section Sample
variable {K b : ℕ} {𝒵 𝒰 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]

/-- The joint law `μ^{⊗n} ⊗ ν`: data rows are i.i.d. with law `μ`, and the seed is independent of
the data. -/
noncomputable def sampleLaw (μ : Measure 𝒵) (ν : Measure 𝒰) :
    Measure (Sample K b 𝒵 𝒰) :=
  (Measure.pi fun _ : Slot K b => μ).prod ν

instance (μ : Measure 𝒵) [IsProbabilityMeasure μ] (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (sampleLaw (K := K) (b := b) μ ν) := by
  unfold sampleLaw; infer_instance

/-- `f` reads only the data rows with index in `s`. -/
def ReadsOnly {α : Type*} (s : Finset (Slot K b)) (f : (Slot K b → 𝒵) → α) : Prop :=
  ∀ z z' : Slot K b → 𝒵, (∀ i ∈ s, z i = z' i) → f z = f z'

end Sample

/-- A learner given fold by fold: the full fit of fold `t` is a function of the training rows and
the seed that reads only `S_t`; the fit after deleting `j` reads only `S_t \ {j}` and the same
seed. Folds may use different rules. All folds read the same seed `u : 𝒰`, and the learner
decides which part of it belongs to which fold; the setting "fold `t` reads only its own seed" is
given by `Learner.ofFoldSeeds`. -/
structure Learner (K b : ℕ) (𝒵 𝒰 H : Type*) where
  fit : Fin K → (Slot K b → 𝒵) → 𝒰 → H
  fitDel : Fin K → Slot K b → (Slot K b → 𝒵) → 𝒰 → H
  fit_reads : ∀ t u, ReadsOnly (trainSet t) (fun z => fit t z u)
  fitDel_reads : ∀ t j u, ReadsOnly (trainSet t \ {j}) (fun z => fitDel t j z u)
  /-- if the deleted row is not a training row (`j` lies in the test fold), the fit after
  deletion is the original fit -/
  fitDel_of_not_mem : ∀ t j z u, j ∉ trainSet t → fitDel t j z u = fit t z u

/-- A cross-validation problem at one layer: law of the data, law of the seed (`ν : Measure 𝒰`),
learner and loss (score), with their measurability. Boundedness or moment conditions on the loss
are not part of the structure; they are given by the predicates `BoundedLoss` and `LossMemLp`. -/
structure CVProblem (K b : ℕ) (𝒵 𝒰 H : Type*) [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] where
  μ : Measure 𝒵
  [isProb_μ : IsProbabilityMeasure μ]
  ν : Measure 𝒰
  [isProb_ν : IsProbabilityMeasure ν]
  learner : Learner K b 𝒵 𝒰 H
  loss : H → 𝒵 → ℝ
  measurable_fit : ∀ t, Measurable
    (fun p : ((Slot K b → 𝒵) × 𝒰) × 𝒵 => loss (learner.fit t p.1.1 p.1.2) p.2)
  measurable_fitDel : ∀ t j, Measurable
    (fun p : ((Slot K b → 𝒵) × 𝒰) × 𝒵 => loss (learner.fitDel t j p.1.1 p.1.2) p.2)

attribute [instance] CVProblem.isProb_μ CVProblem.isProb_ν

namespace CVProblem
variable {K b : ℕ} {𝒵 𝒰 H : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
variable (P : CVProblem K b 𝒵 𝒰 H)

/-- Sample size `n = K b`. -/
def n (_P : CVProblem K b 𝒵 𝒰 H) : ℕ := K * b

/-- The joint law. -/
noncomputable def law : Measure (Sample K b 𝒵 𝒰) := sampleLaw P.μ P.ν

/-- The product law under which a fit is evaluated: data `μ^{⊗n}` × seed `ν` × new point `μ` (the
same for all folds, i.e. `law ⊗ μ`). -/
noncomputable def fitLaw : Measure (((Slot K b → 𝒵) × 𝒰) × 𝒵) :=
  ((Measure.pi fun _ : Slot K b => P.μ).prod P.ν).prod P.μ

/-- Bounded loss: `|loss h x| ≤ M`. -/
def BoundedLoss (M : ℝ) : Prop := ∀ h x, |P.loss h x| ≤ M

/-- Moment condition of order `p` on the loss: for every fold, the evaluation `(data, seed, new
point) ↦ loss(fit, new point)` of the full fit and of every fit after a deletion belongs to `L^p`
under `fitLaw`. For `b ≥ 1` this is equivalent to every `e_i` and `e_i^{(-j)}` being in `L^p`
under the law of the sample. -/
def LossMemLp (p : ℝ≥0∞) : Prop :=
  (∀ t, MemLp (fun q : ((Slot K b → 𝒵) × 𝒰) × 𝒵 => P.loss (P.learner.fit t q.1.1 q.1.2) q.2) p
    P.fitLaw) ∧
  (∀ t j, MemLp (fun q : ((Slot K b → 𝒵) × 𝒰) × 𝒵 => P.loss (P.learner.fitDel t j q.1.1 q.1.2) q.2) p
    P.fitLaw)

/-- Loss of the model of fold `t` at the new point `x`. -/
def foldLoss (t : Fin K) (ω : Sample K b 𝒵 𝒰) (x : 𝒵) : ℝ :=
  P.loss (P.learner.fit t ω.1 ω.2) x

/-- Loss of the model of fold `t` after deleting `j`, at the new point `x`. -/
def foldLossDel (t : Fin K) (j : Slot K b) (ω : Sample K b 𝒵 𝒰) (x : 𝒵) : ℝ :=
  P.loss (P.learner.fitDel t j ω.1 ω.2) x

/-- The held-out loss `e_i`: loss of the model of fold `t(i)` at row `i`. -/
def e (i : Slot K b) (ω : Sample K b 𝒵 𝒰) : ℝ := P.foldLoss i.1 ω (ω.1 i)

/-- The held-out loss after a deletion, `e_i^{(-j)}`. -/
def eDel (i j : Slot K b) (ω : Sample K b 𝒵 𝒰) : ℝ := P.foldLossDel i.1 j ω (ω.1 i)

/-- The risk `R_t` of the model of every fold: integrates over an independent new point `Z_0 ∼ μ`
only. -/
noncomputable def R (t : Fin K) (ω : Sample K b 𝒵 𝒰) : ℝ := ∫ x, P.foldLoss t ω x ∂P.μ

/-- The risk `R_t^{(-j)}` of the model after a deletion. -/
noncomputable def RDel (t : Fin K) (j : Slot K b) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  ∫ x, P.foldLossDel t j ω x ∂P.μ

/-- The held-out mean of fold `t`, `r̂_t = b⁻¹ ∑_{i∈I_t} e_i`. -/
noncomputable def rHat (t : Fin K) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  (b : ℝ)⁻¹ * ∑ i ∈ testFold t, P.e i ω

/-- `R̂ = n⁻¹ ∑_i e_i`. -/
noncomputable def RHat (ω : Sample K b 𝒵 𝒰) : ℝ := ((K * b : ℕ) : ℝ)⁻¹ * ∑ i, P.e i ω

/-- The random target `R̄ = K⁻¹ ∑_t R_t`. -/
noncomputable def RBar (ω : Sample K b 𝒵 𝒰) : ℝ := (K : ℝ)⁻¹ * ∑ t, P.R t ω

/-- `F_n = √n (R̂ − R̄)`. -/
noncomputable def F (ω : Sample K b 𝒵 𝒰) : ℝ := Real.sqrt (K * b) * (P.RHat ω - P.RBar ω)

/-- `s_n² = E F_n²`. -/
noncomputable def sSq : ℝ := ∫ ω, P.F ω ^ 2 ∂P.law

/-- `J_i = e_i − R_{t(i)}`. -/
noncomputable def J (i : Slot K b) (ω : Sample K b 𝒵 𝒰) : ℝ := P.e i ω - P.R i.1 ω

/-- `J_i^{(-j)} = e_i^{(-j)} − R_{t(i)}^{(-j)}`. -/
noncomputable def JDel (i j : Slot K b) (ω : Sample K b 𝒵 𝒰) : ℝ := P.eDel i j ω - P.RDel i.1 j ω

/-- The effect of a deletion, `Δ_{ij} = J_i − J_i^{(-j)}`. -/
noncomputable def Δ (i j : Slot K b) (ω : Sample K b 𝒵 𝒰) : ℝ := P.J i ω - P.JDel i j ω

/-- Conditional variance of the loss of the fold-`t` model at a new point, `Var_0(e_0 ∣ 𝒢_t)`.
For 0–1 losses it equals `R_t(1-R_t)`. -/
noncomputable def condVar (t : Fin K) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  ∫ x, (P.foldLoss t ω x - P.R t ω) ^ 2 ∂P.μ

/-- `D_* = K⁻¹ ∑_t Var_0(e_0 ∣ 𝒢_t)` for a general score; `K⁻¹∑_t g(R_t)` is the special case of
0–1 losses. -/
noncomputable def DStar (ω : Sample K b 𝒵 𝒰) : ℝ := (K : ℝ)⁻¹ * ∑ t, P.condVar t ω

/-- `D = E D_*`. -/
noncomputable def D : ℝ := ∫ ω, P.DStar ω ∂P.law

/-- `C = n⁻¹ ∑_{(i,j)∈𝒫} E[J_i J_j]`. -/
noncomputable def C : ℝ :=
  ((K * b : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairSet K b, ∫ ω, P.J p.1 ω * P.J p.2 ω ∂P.law

end CVProblem

end CVBasics
