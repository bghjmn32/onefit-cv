import CVNet.Unbounded.CoverRate
/-! # Leave-one-out structure of a statistic and of a variance estimator

`x : ι → Z` is an i.i.d. sample with law `Measure.pi fun _ : ι => P`, and `n = Fintype.card ι`.
The two structures below contain the hypotheses of the normal approximation with rate `n^{-1/2}`
for a sum of centred terms and for the same sum divided by an estimated standard deviation. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

section
variable {ι Z Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω]

/-- `s² = E F²`. -/
noncomputable def secondMoment (P : Measure Z) (F : (ι → Z) → ℝ) : ℝ :=
  ∫ x, F x ^ 2 ∂Measure.pi fun _ : ι => P

/-- The Stein kernel `n^{-1/2} ∑ i, J_i (F - F_i)`. -/
noncomputable def steinKernel (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
    (x : ι → Z) : ℝ := (∑ i, J i x * (F x - F' i x)) / √(Fintype.card ι)

/-- A sum `F = n^{-1/2} ∑ i, J_i` with leave-one-out versions `F' i` and a good event `G`. -/
structure LeaveOneOut (P : Measure Z) (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ)
    (F' : ι → (ι → Z) → ℝ) (G : Set (ι → Z)) (A c₀ r : ℝ) : Prop where
  c₀_pos : 0 < c₀
  r_pos : 0 < r
  meas_J : ∀ i, Measurable (J i)
  /-- the summands are bounded by `A` -/
  abs_J_le : ∀ i x, |J i x| ≤ A
  /-- the `i`-th summand has mean zero given all other observations -/
  centered : ∀ i x, ∫ z, J i (Function.update x i z) ∂P = 0
  F_eq : ∀ x, F x = (∑ i, J i x) / √(Fintype.card ι)
  /-- `F' i` is bounded and measurable (its bound does not enter the conclusions) -/
  bm_F' : ∀ i, BM (F' i)
  /-- `F' i` does not use observation `i` -/
  F'_free : ∀ i x z, F' i (Function.update x i z) = F' i x
  s2_ge : c₀ ≤ secondMoment P F
  s2_le : secondMoment P F ≤ A ^ 2
  /-- the Stein kernel is within `r` of `s²` in the mean -/
  kernel : ∫ x, |steinKernel J F F' x - secondMoment P F| ∂(Measure.pi fun _ : ι => P) ≤ r
  meas_G : MeasurableSet G
  /-- the good event fails with probability at most `r / √n` -/
  bad : √(Fintype.card ι) * (Measure.pi fun _ : ι => P).real Gᶜ ≤ r
  /-- on the good event one observation moves `F` by at most `r` -/
  close : ∀ x ∈ G, ∀ i, |F x - F' i x| ≤ r

/-- A variance estimator `v x ω` that uses the sample `x` and an independent random element `ω`
with law `Q`, leave-one-out versions `v' i`, and their averages `m`, `m' i` over `ω`. -/
structure VarianceEstimate (P : Measure Z) (Q : Measure Ω) (F : (ι → Z) → ℝ) (G : Set (ι → Z))
    (v : (ι → Z) → Ω → ℝ) (v' : ι → (ι → Z) → Ω → ℝ) (m : (ι → Z) → ℝ) (m' : ι → (ι → Z) → ℝ)
    (r ς ℓ : ℝ) : Prop where
  /-- `v` and `v' i` are bounded and measurable (the bounds do not enter the conclusions) -/
  bm_v : BM fun q : (ι → Z) × Ω => v q.1 q.2
  bm_v' : ∀ i, BM fun q : (ι → Z) × Ω => v' i q.1 q.2
  /-- `v' i` does not use observation `i` -/
  v'_free : ∀ i x z ω, v' i (Function.update x i z) ω = v' i x ω
  mean : ∀ x, ∫ ω, v x ω ∂Q = m x
  mean' : ∀ i x, ∫ ω, v' i x ω ∂Q = m' i x
  /-- mean squared error of `m` -/
  mse : ∫ x, (m x - secondMoment P F) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤ r ^ 2
  F_le : ∀ x ∈ G, |F x| ≤ ℓ
  /-- on the good event `m` is stable -/
  stable : ∀ x ∈ G, ∑ i, (m x - m' i x) ^ 2 ≤ r ^ 2
  /-- on the good event the conditional variance of `v` given the sample is at most `ς²` -/
  noise : ∀ x ∈ G, ∫ ω, (v x ω - m x) ^ 2 ∂Q ≤ ς ^ 2
  noise_stable : ∀ x ∈ G, ∑ i, ∫ ω, (v x ω - v' i x ω - (m x - m' i x)) ^ 2 ∂Q ≤ ς ^ 2
  r_le : r ≤ ς
  one_le : 1 ≤ ℓ
  /-- `ς` is not smaller than `exp (-ℓ²)` -/
  log_le : Real.log (1 / ς) ≤ ℓ ^ 2

end

end CVNet.AnyLearner
