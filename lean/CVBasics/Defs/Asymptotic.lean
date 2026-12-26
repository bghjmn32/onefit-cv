import Mathlib

/-! # Asymptotics along triangular arrays -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace CVBasics

/-- Standard normal distribution function `Φ`. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

section Asymptotic
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Convergence to zero in probability: along `l`, `X_i` is eventually almost everywhere
measurable, and `P_i(|X_i| ≥ ε) → 0` for every `ε > 0`. Measurability is only required
eventually, since finitely many small layers do not matter for a limit. -/
def TendstoInProbZero (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) : Prop :=
  (∀ᶠ i in l, AEMeasurable (X i) (P i)) ∧
  ∀ ε > 0, Tendsto (fun i => (P i).real {ω | ε ≤ |X i ω|}) l (𝓝 0)

/-- Convergence in probability to the constant `c`. -/
def TendstoInProb (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (c : ℝ) : Prop :=
  TendstoInProbZero l P (fun i ω => X i ω - c)

/-- Convergence to zero in `L^p`: along `l`, `|X_i|^p` is eventually integrable, and `E|X_i|^p →
0`. Integrability is part of the definition because the integral of a non-integrable function is
0 by convention, and the statement would otherwise be satisfied vacuously. -/
def TendstoInLpZero (p : ℝ) (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) : Prop :=
  (∀ᶠ i in l, Integrable (fun ω => |X i ω| ^ p) (P i)) ∧
  Tendsto (fun i => ∫ ω, |X i ω| ^ p ∂(P i)) l (𝓝 0)

/-- The distribution function of `X_i` at `x`, `P_i(X_i ≤ x)`. -/
noncomputable def cdfAt (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (i : ι) (x : ℝ) : ℝ :=
  (P i).real {ω | X i ω ≤ x}

/-- Convergence in distribution to `N(0,1)`: along `l` eventually measurable, with distribution
functions converging pointwise to `Φ` (the limit is continuous, so pointwise convergence is
equivalent to weak convergence). -/
def ConvDistStdNormal (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) : Prop :=
  (∀ᶠ i in l, AEMeasurable (X i) (P i)) ∧
  ∀ x : ℝ, Tendsto (fun i => cdfAt P X i x) l (𝓝 (stdNormalCdf x))

/-- Kolmogorov distance `d_K(X_i, N(0,1)) = sup_x |P_i(X_i ≤ x) − Φ(x)|` (the quantity under the
supremum lies in `[0,2]`, hence is bounded). -/
noncomputable def kolmogorovDist (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (i : ι) : ℝ :=
  ⨆ x : ℝ, |cdfAt P X i x - stdNormalCdf x|

/-- Positive lower limit: there is `c > 0` such that `s_i ≥ c` eventually along `l`. For
sequences this is equivalent to `liminf s_b > 0` and avoids the boundedness side conditions of a
real `liminf`. -/
def LiminfPos (l : Filter ι) (s : ι → ℝ) : Prop := ∃ c > 0, ∀ᶠ i in l, c ≤ s i

/-- Convergence in distribution to a given limit law `ν`: along `l`, `X_i` is eventually almost
everywhere measurable, and `∫ f(X_i) dP_i → ∫ f dν` for every bounded continuous function `f`.
The definition does not go through `Measure.map`, which returns 0 for non-measurable maps. `E` is
usually a finite-dimensional Euclidean space (for a multivariate normal limit take `ν :=
multivariateGaussian m S`, see `ConvDistGaussian`); `[OpensMeasurableSpace E]` makes bounded
continuous functions measurable. For the trivial filter `l = ⊥` everything holds trivially, by
the convention of Mathlib; `atTop` is not `⊥`. -/
def ConvDist {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] (l : Filter ι)
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (ν : Measure E) : Prop :=
  (∀ᶠ i in l, AEMeasurable (X i) (P i)) ∧
  ∀ f : E →ᵇ ℝ, Tendsto (fun i => ∫ ω, f (X i ω) ∂(P i)) l (𝓝 (∫ x, f x ∂ν))

/-- Convergence in distribution to the multivariate normal `N(m, S)`
(`ProbabilityTheory.multivariateGaussian` of Mathlib). -/
def ConvDistGaussian {κ : Type*} [Fintype κ] [DecidableEq κ] (l : Filter ι)
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → EuclideanSpace ℝ κ)
    (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) : Prop :=
  ConvDist l P X (multivariateGaussian m S)

/-- Bounded Lipschitz distance `d_BL(X, ν) = sup { |E f(X) − ∫ f dν| : ‖f‖_∞ ≤ 1, f 1-Lipschitz
}`, with values in `ℝ≥0∞`. It integrates `f ∘ X` directly against `P`. The premises are part of
the definition: if `P` and `ν` are probability measures and `X` is almost everywhere measurable
the value is the supremum above (each term is at most 2); otherwise it is `⊤`. A statement
`blDist … ≤ ε` therefore carries these premises, and the conventions for non-measurable or
infinite cases cannot produce a small value. -/
noncomputable def blDist {Ω' E : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    (P : Measure Ω') (X : Ω' → E) (ν : Measure E) : ℝ≥0∞ :=
  open Classical in
  if IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ AEMeasurable X P then
    ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      ENNReal.ofReal |∫ ω, f.1 (X ω) ∂P - ∫ x, f.1 x ∂ν|
  else ⊤

/-- One-dimensional Wasserstein-1 distance in the Kantorovich–Rubinstein dual form, `sup_{f
1-Lipschitz} |E f(X) − ∫ f dν|`, with values in `ℝ≥0∞`. The premises are part of the definition:
if `P` and `ν` are probability measures with finite first moments (`X` integrable under `P`, the
identity integrable under `ν`) the value is the supremum above; otherwise it is `⊤`. Without
these premises the conventions for non-integrable functions could produce false finite values. -/
noncomputable def wasserstein1 {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') (X : Ω' → ℝ)
    (ν : Measure ℝ) : ℝ≥0∞ :=
  open Classical in
  if IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ Integrable X P ∧ Integrable (fun x : ℝ => x) ν then
    ⨆ f : {f : ℝ → ℝ // LipschitzWith 1 f}, ENNReal.ofReal |∫ ω, f.1 (X ω) ∂P - ∫ x, f.1 x ∂ν|
  else ⊤

/-- Difference of characteristic functions `|E e^{i⟨X, t⟩} − φ_ν(t)|`, where `φ_ν` is
`MeasureTheory.charFun ν`, with values in `ℝ≥0∞`. It integrates directly against `P`. If `P` and
`ν` are probability measures and `X` is almost everywhere measurable the value is the expression
above (at most 2); otherwise it is `⊤`. -/
noncomputable def charFunDiff {Ω' E : Type*} [MeasurableSpace Ω'] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω') (X : Ω' → E) (ν : Measure E) (t : E) : ℝ≥0∞ :=
  open Classical in
  if IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ AEMeasurable X P then
    ENNReal.ofReal ‖(∫ ω, Complex.exp (((inner ℝ (X ω) t : ℝ) : ℂ) * Complex.I) ∂P) - charFun ν t‖
  else ⊤

end Asymptotic

end CVBasics
