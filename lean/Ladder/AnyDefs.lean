import Mathlib
/-! # K-fold cross-validation with an arbitrary learner: definitions

Everything the statements in `Ladder.Any*` refer to is defined in this file, and nothing else is needed to read them.

* `Pt K b`: an observation is indexed by its fold and its position in the fold; there are `n = K b` of them.
* `KFold Z Ω K b`: a `K`-fold procedure. `Ω` carries everything random that is independent of the data
  (seeds, the random split, the order of presentation). The learner may be asymmetric, may see the fold labels, and may use a
  different rule in every fold; the only requirement is that the model scored on fold `k` was not trained on fold `k`.
* `Rhat`, `Rbar`, `s2`, `D`, `C`: the cross-validation estimate, its target, the variance `n E(Rhat - Rbar)²`,
  its within-fold part and its cross-fold part.
* `gap`, `meanGap`: how much two fold models disagree on one fresh observation. -/

open MeasureTheory ProbabilityTheory Finset

namespace Ladder

/-- An observation: its fold and its position inside the fold. -/
abbrev Pt (K b : ℕ) := Fin K × Fin b

/-- The law of the data: `n = K b` independent observations from `P`. -/
noncomputable def dataLaw {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (P : Measure Z) : Measure (Pt K b → Z) :=
  Measure.pi fun _ => P

instance {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (dataLaw K b P) := by unfold dataLaw; infer_instance

/-- A `K`-fold procedure with an arbitrary learner. `loss k x ω z` is the loss at `z` of the model scored on fold `k`, when the
data are `x` and all exogenous randomness is `ω`. `blind`: that model does not depend on the observations of fold `k`. -/
structure KFold (Z Ω : Type*) [MeasurableSpace Z] [MeasurableSpace Ω] (K b : ℕ) where
  loss : Fin K → (Pt K b → Z) → Ω → Z → ℝ
  meas : ∀ k, Measurable fun q : (Pt K b → Z) × (Ω × Z) => loss k q.1 q.2.1 q.2.2
  blind : ∀ (k : Fin K) (x x' : Pt K b → Z) (ω : Ω), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) → loss k x ω = loss k x' ω

namespace KFold
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : KFold Z Ω K b) (P : Measure Z) (ν : Measure Ω)

/-- True risk of the model scored on fold `k`: its mean loss on a fresh observation. -/
noncomputable def risk (k : Fin K) (x : Pt K b → Z) (ω : Ω) : ℝ := ∫ z, A.loss k x ω z ∂P

/-- Centred loss of the model scored on fold `k`. -/
noncomputable def cent (k : Fin K) (x : Pt K b → Z) (ω : Ω) (z : Z) : ℝ := A.loss k x ω z - A.risk P k x ω

/-- Centred held-out loss of observation `p`. -/
noncomputable def J (x : Pt K b → Z) (ω : Ω) (p : Pt K b) : ℝ := A.cent P p.1 x ω (x p)

/-- The cross-validation estimate: the mean of the `n` held-out losses. -/
noncomputable def Rhat (x : Pt K b → Z) (ω : Ω) : ℝ := (∑ p, A.loss p.1 x ω (x p)) / ((K : ℝ) * b)

/-- The target: the mean true risk of the `K` trained models. -/
noncomputable def Rbar (x : Pt K b → Z) (ω : Ω) : ℝ := (∑ k, A.risk P k x ω) / K

/-- `s² = n E(Rhat - Rbar)²`. -/
noncomputable def s2 : ℝ := ((K : ℝ) * b) * ∫ q, (A.Rhat q.1 q.2 - A.Rbar P q.1 q.2) ^ 2 ∂(dataLaw K b P).prod ν

/-- Within-fold part: the variance of the loss on a fresh observation, averaged over the `K` models. -/
noncomputable def D : ℝ := (∑ k, ∫ q, A.cent P k q.1 q.2.1 q.2.2 ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K

/-- Cross-fold part: `n⁻¹ ∑ E J_p J_q` over ordered pairs of observations in different folds. -/
noncomputable def C : ℝ := (∑ p : Pt K b, ∑ q : Pt K b,
  if p.1 = q.1 then 0 else ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν) / ((K : ℝ) * b)

/-- Disagreement of the models of folds `k` and `l`: the mean squared difference of their centred losses at one fresh observation. -/
noncomputable def gap (k l : Fin K) : ℝ :=
  ∫ q, (A.cent P k q.1 q.2.1 q.2.2 - A.cent P l q.1 q.2.1 q.2.2) ^ 2 ∂(dataLaw K b P).prod (ν.prod P)

/-- The disagreement averaged over pairs of folds. -/
noncomputable def meanGap : ℝ := (∑ k, ∑ l, if k = l then 0 else A.gap P ν k l) / ((K : ℝ) * ((K : ℝ) - 1))

/-- The only integrability assumption: every fold model has a square-integrable loss at a fresh observation. -/
def SqInt : Prop := ∀ k, Integrable (fun q : (Pt K b → Z) × (Ω × Z) => A.loss k q.1 q.2.1 q.2.2 ^ 2) ((dataLaw K b P).prod (ν.prod P))

end KFold
end Ladder
