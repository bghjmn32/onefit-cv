import CVNet.AnyLearner.Studentized.SeparateRadiiMain
/-! # Independent observations with different laws

Here `x i : Z i` are independent observations and `x i` has law `P i`; the space and the law may depend on `i`.
The theorems for identically distributed observations are applied to the sample `y`, whose observations
`y i : ∀ j, Z j` are independent with the common law `Measure.pi P`, and to functions that read only the
coordinate `i` of `y i`: the vector `fun i => y i i` has the law of `x`. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet.AnyLearner.IndependentObservations

section
variable {ι Ω : Type*} {Z : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Z i)] [MeasurableSpace Ω]

/-- `s² = E F²`. -/
noncomputable def secondMoment (P : ∀ i, Measure (Z i)) (F : (∀ i, Z i) → ℝ) : ℝ := ∫ x, F x ^ 2 ∂Measure.pi P

/-- The Stein kernel `n^{-1/2} ∑ i, J_i (F - F_i)`. -/
noncomputable def steinKernel (J : ι → (∀ i, Z i) → ℝ) (F : (∀ i, Z i) → ℝ) (F' : ι → (∀ i, Z i) → ℝ)
    (x : ∀ i, Z i) : ℝ := (∑ i, J i x * (F x - F' i x)) / √(Fintype.card ι)

/-- A sum `F = n^{-1/2} ∑ i, J_i` with leave-one-out versions `F' i` and a good event `G`; radii `r₀` (Stein
kernel and bad event) and `r₁` (leave-one-out differences). The observations are independent. -/
structure LeaveOneOut (P : ∀ i, Measure (Z i)) (J : ι → (∀ i, Z i) → ℝ) (F : (∀ i, Z i) → ℝ)
    (F' : ι → (∀ i, Z i) → ℝ) (G : Set (∀ i, Z i)) (A c₀ r₀ r₁ : ℝ) : Prop where
  c₀_pos : 0 < c₀
  r₁_pos : 0 < r₁
  meas_J : ∀ i, Measurable (J i)
  /-- the summands are bounded by `A` -/
  abs_J_le : ∀ i x, |J i x| ≤ A
  /-- the `i`-th summand has mean zero given all other observations -/
  centered : ∀ i x, ∫ z, J i (Function.update x i z) ∂(P i) = 0
  F_eq : ∀ x, F x = (∑ i, J i x) / √(Fintype.card ι)
  /-- `F' i` is bounded and measurable (its bound does not enter the conclusions) -/
  bm_F' : ∀ i, BM (F' i)
  /-- `F' i` does not use observation `i` -/
  F'_free : ∀ i x z, F' i (Function.update x i z) = F' i x
  s2_ge : c₀ ≤ secondMoment P F
  s2_le : secondMoment P F ≤ A ^ 2
  /-- the Stein kernel is within `r₀` of `s²` in the mean -/
  kernel : ∫ x, |steinKernel J F F' x - secondMoment P F| ∂Measure.pi P ≤ r₀
  meas_G : MeasurableSet G
  /-- the good event fails with probability at most `r₀ / √n` -/
  bad : √(Fintype.card ι) * (Measure.pi P).real Gᶜ ≤ r₀
  /-- on the good event one observation moves `F` by at most `r₁` -/
  close : ∀ x ∈ G, ∀ i, |F x - F' i x| ≤ r₁

/-- A variance estimator `v x ω` that uses the sample `x` and an independent random element `ω`
with law `Q`, leave-one-out versions `v' i`, and their averages `m`, `m' i` over `ω`. -/
structure VarianceEstimate (P : ∀ i, Measure (Z i)) (Q : Measure Ω) (F : (∀ i, Z i) → ℝ) (G : Set (∀ i, Z i))
    (v : (∀ i, Z i) → Ω → ℝ) (v' : ι → (∀ i, Z i) → Ω → ℝ) (m : (∀ i, Z i) → ℝ) (m' : ι → (∀ i, Z i) → ℝ)
    (r₂ ς ℓ : ℝ) : Prop where
  /-- `v` and `v' i` are bounded and measurable (the bounds do not enter the conclusions) -/
  bm_v : BM fun q : (∀ i, Z i) × Ω => v q.1 q.2
  bm_v' : ∀ i, BM fun q : (∀ i, Z i) × Ω => v' i q.1 q.2
  /-- `v' i` does not use observation `i` -/
  v'_free : ∀ i x z ω, v' i (Function.update x i z) ω = v' i x ω
  mean : ∀ x, ∫ ω, v x ω ∂Q = m x
  mean' : ∀ i x, ∫ ω, v' i x ω ∂Q = m' i x
  /-- mean squared error of `m` -/
  mse : ∫ x, (m x - secondMoment P F) ^ 2 ∂Measure.pi P ≤ r₂ ^ 2
  F_le : ∀ x ∈ G, |F x| ≤ ℓ
  /-- on the good event `m` is stable -/
  stable : ∀ x ∈ G, ∑ i, (m x - m' i x) ^ 2 ≤ r₂ ^ 2
  /-- on the good event the conditional variance of `v` given the sample is at most `ς²` -/
  noise : ∀ x ∈ G, ∫ ω, (v x ω - m x) ^ 2 ∂Q ≤ ς ^ 2
  noise_stable : ∀ x ∈ G, ∑ i, ∫ ω, (v x ω - v' i x ω - (m x - m' i x)) ^ 2 ∂Q ≤ ς ^ 2
  r_le : r₂ ≤ ς
  one_le : 1 ≤ ℓ
  /-- `ς` is not smaller than `exp (-ℓ²)` -/
  log_le : Real.log (1 / ς) ≤ ℓ ^ 2

/-- Read the coordinate `i` of the `i`-th entry. -/
def diag (y : ι → ∀ i, Z i) : ∀ i, Z i := fun i => y i i

omit [Fintype ι] in
theorem diag_update (y : ι → ∀ i, Z i) (i : ι) (z : ∀ j, Z j) :
    diag (Function.update y i z) = Function.update (diag y) i (z i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [diag]
  · simp [diag, Function.update_of_ne h]

variable {P : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (P i)] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {J : ι → (∀ i, Z i) → ℝ} {F : (∀ i, Z i) → ℝ} {F' : ι → (∀ i, Z i) → ℝ} {G : Set (∀ i, Z i)}
  {v : (∀ i, Z i) → Ω → ℝ} {v' : ι → (∀ i, Z i) → Ω → ℝ} {m : (∀ i, Z i) → ℝ} {m' : ι → (∀ i, Z i) → ℝ}
  {A c₀ r₀ r₁ r₂ ς ℓ : ℝ}

omit [DecidableEq ι] in
/-- If the entries `y i` are independent with common law `Measure.pi P`, then `diag y` has law `Measure.pi P`. -/
theorem measurePreserving_diag :
    MeasurePreserving (diag : (ι → ∀ i, Z i) → ∀ i, Z i) (Measure.pi fun _ : ι => Measure.pi P) (Measure.pi P) :=
  measurePreserving_pi (fun _ : ι => Measure.pi P) P fun i => measurePreserving_eval P i

omit [DecidableEq ι] in
theorem integral_diag {f : (∀ i, Z i) → ℝ} (hf : Measurable f) :
    ∫ y, f (diag y) ∂(Measure.pi fun _ : ι => Measure.pi P) = ∫ x, f x ∂Measure.pi P := by
  have h := measurePreserving_diag (P := P)
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

omit [DecidableEq ι] in
theorem secondMoment_diag (hF : Measurable F) :
    CVNet.AnyLearner.secondMoment (Measure.pi P) (fun y : ι → ∀ i, Z i => F (diag y)) = secondMoment P F := by
  unfold CVNet.AnyLearner.secondMoment secondMoment
  exact integral_diag (P := P) (f := fun x => F x ^ 2) (hF.pow_const 2)

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem LeaveOneOut.measurable_F (h : LeaveOneOut P J F F' G A c₀ r₀ r₁) : Measurable F := by
  rw [show F = fun x => (∑ i, J i x) / √(Fintype.card ι) from funext h.F_eq]
  exact (Finset.measurable_sum _ fun i _ => h.meas_J i).div_const _

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem VarianceEstimate.measurable_m (hv : VarianceEstimate P Q F G v v' m m' r₂ ς ℓ) : Measurable m := by
  rw [show m = fun x => ∫ ω, v x ω ∂Q from funext fun x => (hv.mean x).symm]
  exact (hv.bm_v.1.stronglyMeasurable.integral_prod_right').measurable

/-- The hypotheses pass to the sample `y` with identically distributed entries. -/
theorem LeaveOneOut.identical (h : LeaveOneOut P J F F' G A c₀ r₀ r₁) :
    LeaveOneOutRadii (Measure.pi P) (fun i (y : ι → ∀ i, Z i) => J i (diag y)) (fun y => F (diag y))
      (fun i y => F' i (diag y)) (diag ⁻¹' G) A c₀ r₀ r₁ := by
  have hd := measurePreserving_diag (P := P)
  have hF := h.measurable_F
  have hs := secondMoment_diag (P := P) hF
  have hK : Measurable (steinKernel J F F') :=
    (Finset.measurable_sum _ fun i _ => (h.meas_J i).mul (hF.sub (h.bm_F' i).1)).div_const _
  exact
  { c₀_pos := h.c₀_pos
    r₁_pos := h.r₁_pos
    meas_J := fun i => (h.meas_J i).comp hd.measurable
    abs_J_le := fun i y => h.abs_J_le i _
    centered := fun i y => by
      have he := measurePreserving_eval P i
      have hg : Measurable fun z : Z i => J i (Function.update (diag y) i z) := (h.meas_J i).comp (measurable_update _)
      have h1 := integral_map (μ := Measure.pi P) he.measurable.aemeasurable
        (f := fun z : Z i => J i (Function.update (diag y) i z)) hg.aestronglyMeasurable
      rw [he.map_eq, h.centered i (diag y)] at h1
      simp only [diag_update]
      exact h1.symm
    F_eq := fun y => h.F_eq _
    bm_F' := fun i => (h.bm_F' i).comp hd.measurable
    F'_free := fun i y z => by simp only [diag_update]; exact h.F'_free i _ _
    s2_ge := by rw [hs]; exact h.s2_ge
    s2_le := by rw [hs]; exact h.s2_le
    kernel := by
      rw [hs]
      exact (integral_diag (P := P) (f := fun x => |steinKernel J F F' x - secondMoment P F|) (hK.sub_const _).abs).trans_le h.kernel
    meas_G := hd.measurable h.meas_G
    bad := by
      rw [← Set.preimage_compl, hd.measureReal_preimage h.meas_G.compl.nullMeasurableSet]
      exact h.bad
    close := fun y hy i => h.close _ hy i }

theorem VarianceEstimate.identical (h : LeaveOneOut P J F F' G A c₀ r₀ r₁) (hv : VarianceEstimate P Q F G v v' m m' r₂ ς ℓ) :
    CVNet.AnyLearner.VarianceEstimate (Measure.pi P) Q (fun y : ι → ∀ i, Z i => F (diag y)) (diag ⁻¹' G)
      (fun y ω => v (diag y) ω) (fun i y ω => v' i (diag y) ω) (fun y => m (diag y)) (fun i y => m' i (diag y)) r₂ ς ℓ := by
  have hd := measurePreserving_diag (P := P)
  have hs := secondMoment_diag (P := P) h.measurable_F
  have hp : Measurable fun q : (ι → ∀ i, Z i) × Ω => (diag q.1, q.2) := (hd.measurable.comp measurable_fst).prodMk measurable_snd
  exact
  { bm_v := hv.bm_v.comp hp
    bm_v' := fun i => (hv.bm_v' i).comp hp
    v'_free := fun i y z ω => by simp only [diag_update]; exact hv.v'_free i _ _ _
    mean := fun y => hv.mean _
    mean' := fun i y => hv.mean' i _
    mse := by
      rw [hs]
      exact (integral_diag (P := P) (f := fun x => (m x - secondMoment P F) ^ 2) ((hv.measurable_m.sub_const _).pow_const 2)).trans_le hv.mse
    F_le := fun y hy => hv.F_le _ hy
    stable := fun y hy => hv.stable _ hy
    noise := fun y hy => hv.noise _ hy
    noise_stable := fun y hy => hv.noise_stable _ hy
    r_le := hv.r_le
    one_le := hv.one_le
    log_le := hv.log_le }

omit [DecidableEq ι] in
/-- An event of `(x, ω)` has the same probability when `x` is replaced by `diag y`. -/
theorem prob_diag {S : Set ((∀ i, Z i) × Ω)} (hS : MeasurableSet S) :
    ((Measure.pi fun _ : ι => Measure.pi P).prod Q).real {q | (diag q.1, q.2) ∈ S} = ((Measure.pi P).prod Q).real S :=
  ((measurePreserving_diag (P := P)).prod (MeasurePreserving.id Q)).measureReal_preimage hS.nullMeasurableSet

end

universe u₁ u₂ u₃

/-- **Normal approximation of the sum, independent observations with different laws**: error `C (√n r₁² + r₀)`. -/
theorem normal_approximation (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : ι → Type u₂) [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Z i)]
      (P : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (P i)] (J : ι → (∀ i, Z i) → ℝ) (F : (∀ i, Z i) → ℝ)
      (F' : ι → (∀ i, Z i) → ℝ) (G : Set (∀ i, Z i)) (r₀ r₁ : ℝ), LeaveOneOut P J F F' G A c₀ r₀ r₁ →
      ∀ t : ℝ, |(Measure.pi P).real {x | F x / √(secondMoment P F) ≤ t}
          - (gaussianReal 0 1).real (Set.Iic t)| ≤ C * (√(Fintype.card ι) * r₁ ^ 2 + r₀) := by
  refine ⟨sumConstRadii A c₀, zero_le_one.trans (one_le_sumConstRadii A c₀), ?_⟩
  intro ι Z _ _ _ P _ J F F' G r₀ r₁ h t
  have h1 := h.identical.sum_rate t
  rw [secondMoment_diag (P := P) h.measurable_F] at h1
  have hS : MeasurableSet {x | F x / √(secondMoment P F) ≤ t} := measurableSet_le (h.measurable_F.div_const _) measurable_const
  rwa [← (measurePreserving_diag (P := P)).measureReal_preimage hS.nullMeasurableSet]

/-- **Normal approximation of the studentized sum, independent observations with different laws**: error
`C (√n r₁² + r₀ + ℓ r₂ + ℓ⁴ ς²)`. -/
theorem studentized_normal_approximation (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : ι → Type u₂) (Ω : Type u₃) [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Z i)]
      [MeasurableSpace Ω] (P : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (P i)] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (J : ι → (∀ i, Z i) → ℝ) (F : (∀ i, Z i) → ℝ) (F' : ι → (∀ i, Z i) → ℝ)
      (G : Set (∀ i, Z i)) (v : (∀ i, Z i) → Ω → ℝ) (v' : ι → (∀ i, Z i) → Ω → ℝ) (m : (∀ i, Z i) → ℝ)
      (m' : ι → (∀ i, Z i) → ℝ) (r₀ r₁ r₂ ς ℓ : ℝ), LeaveOneOut P J F F' G A c₀ r₀ r₁ →
      VarianceEstimate P Q F G v v' m m' r₂ ς ℓ → 0 < r₂ → (r₁ ≤ ς ∨ ℓ ^ 4 ≤ √(Fintype.card ι)) →
      ∀ t : ℝ, |((Measure.pi P).prod Q).real {q | F q.1 / √(max (v q.1 q.2) (c₀ / 2)) ≤ t}
            - (gaussianReal 0 1).real (Set.Iic t)|
          ≤ C * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := by
  refine ⟨2 * studConstRadii A c₀, by have := one_le_studConstRadii A c₀; positivity, ?_⟩
  intro ι Z Ω _ _ _ _ P _ Q _ J F F' G v v' m m' r₀ r₁ r₂ ς ℓ h hv hr2 hℓn t
  have h1 := h.identical.studentized_rate (VarianceEstimate.identical h hv) hr2 hℓn t
  have hS : MeasurableSet {q : (∀ i, Z i) × Ω | F q.1 / √(max (v q.1 q.2) (c₀ / 2)) ≤ t} :=
    measurableSet_le ((h.measurable_F.comp measurable_fst).div (hv.bm_v.1.max measurable_const).sqrt) measurable_const
  rwa [← prob_diag (P := P) (Q := Q) hS]

/-- **Coverage with rate, independent observations with different laws**: the interval `|F| ≤ z √v`, error
`C (√n r₁² + r₀ + ℓ r₂ + ℓ⁴ ς²)`. -/
theorem studentized_coverage (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : ι → Type u₂) (Ω : Type u₃) [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Z i)]
      [MeasurableSpace Ω] (P : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (P i)] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (J : ι → (∀ i, Z i) → ℝ) (F : (∀ i, Z i) → ℝ) (F' : ι → (∀ i, Z i) → ℝ)
      (G : Set (∀ i, Z i)) (v : (∀ i, Z i) → Ω → ℝ) (v' : ι → (∀ i, Z i) → Ω → ℝ) (m : (∀ i, Z i) → ℝ)
      (m' : ι → (∀ i, Z i) → ℝ) (r₀ r₁ r₂ ς ℓ : ℝ), LeaveOneOut P J F F' G A c₀ r₀ r₁ →
      VarianceEstimate P Q F G v v' m m' r₂ ς ℓ → 0 < r₂ → (r₁ ≤ ς ∨ ℓ ^ 4 ≤ √(Fintype.card ι)) →
      ∀ z α : ℝ, IsTwoSided z α →
        |((Measure.pi P).prod Q).real {q | |F q.1| ≤ z * √(v q.1 q.2)} - (1 - α)|
          ≤ C * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := by
  refine ⟨4 * studConstRadii A c₀ + 1 + 8 / c₀ ^ 2, by have := one_le_studConstRadii A c₀; positivity, ?_⟩
  intro ι Z Ω _ _ _ _ P _ Q _ J F F' G v v' m m' r₀ r₁ r₂ ς ℓ h hv hr2 hℓn z α hz
  have h1 := h.identical.coverage_rate (VarianceEstimate.identical h hv) hr2 hℓn hz
  have hS : MeasurableSet {q : (∀ i, Z i) × Ω | |F q.1| ≤ z * √(v q.1 q.2)} :=
    measurableSet_le (h.measurable_F.comp measurable_fst).abs (hv.bm_v.1.sqrt.const_mul z)
  rwa [← prob_diag (P := P) (Q := Q) hS]

/-- **One radius**: with `r₀ = r₁ = r₂ = r` the errors of the studentized sum and of the coverage are at most
`C (√n r² + ℓ r + ℓ⁴ ς²)`. -/
theorem studentized_one_radius (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : ι → Type u₂) (Ω : Type u₃) [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Z i)]
      [MeasurableSpace Ω] (P : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (P i)] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (J : ι → (∀ i, Z i) → ℝ) (F : (∀ i, Z i) → ℝ) (F' : ι → (∀ i, Z i) → ℝ)
      (G : Set (∀ i, Z i)) (v : (∀ i, Z i) → Ω → ℝ) (v' : ι → (∀ i, Z i) → Ω → ℝ) (m : (∀ i, Z i) → ℝ)
      (m' : ι → (∀ i, Z i) → ℝ) (r ς ℓ : ℝ), LeaveOneOut P J F F' G A c₀ r r →
      VarianceEstimate P Q F G v v' m m' r ς ℓ →
      (∀ t : ℝ, |((Measure.pi P).prod Q).real {q | F q.1 / √(max (v q.1 q.2) (c₀ / 2)) ≤ t}
            - (gaussianReal 0 1).real (Set.Iic t)| ≤ C * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2)) ∧
      ∀ z α : ℝ, IsTwoSided z α →
        |((Measure.pi P).prod Q).real {q | |F q.1| ≤ z * √(v q.1 q.2)} - (1 - α)|
          ≤ C * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := studentized_normal_approximation.{u₁, u₂, u₃} A c₀
  obtain ⟨C₂, hC₂, h2⟩ := studentized_coverage.{u₁, u₂, u₃} A c₀
  refine ⟨2 * (C₁ + C₂), by positivity, ?_⟩
  intro ι Z Ω _ _ _ _ P _ Q _ J F F' G v v' m m' r ς ℓ h hv
  have hr := h.r₁_pos
  have hℓ := hv.one_le
  have hrℓ : r ≤ ℓ * r := le_mul_of_one_le_left hr.le hℓ
  have q0 : 0 ≤ √(Fintype.card ι : ℝ) * r ^ 2 := by positivity
  have w0 : 0 ≤ ℓ ^ 4 * ς ^ 2 := by positivity
  have key : ∀ C C' : ℝ, 0 ≤ C → 0 ≤ C' → C * (√(Fintype.card ι) * r ^ 2 + r + ℓ * r + ℓ ^ 4 * ς ^ 2)
      ≤ 2 * (C + C') * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) := by
    intro C C' hC hC'
    have a1 : C * (√(Fintype.card ι) * r ^ 2 + r + ℓ * r + ℓ ^ 4 * ς ^ 2)
        ≤ C * (2 * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hC
    have a2 : 0 ≤ C' * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) := by positivity
    linarith
  refine ⟨fun t => (h1 ι Z Ω P Q J F F' G v v' m m' r r r ς ℓ h hv hr (Or.inl hv.r_le) t).trans (key C₁ C₂ hC₁ hC₂), fun z α hz => ?_⟩
  refine (h2 ι Z Ω P Q J F F' G v v' m m' r r r ς ℓ h hv hr (Or.inl hv.r_le) z α hz).trans ?_
  rw [add_comm C₁ C₂]
  exact key C₂ C₁ hC₂ hC₁

end CVNet.AnyLearner.IndependentObservations
