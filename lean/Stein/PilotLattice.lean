import Mathlib
import CVBasics.Ext.TwoPoint

/-! # Counts of errors: a lower bound that does not depend on the dimension -/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset

namespace CVBasics.Lattice

/-- One row: a real vector of dimension `d`. -/
abbrev Row (d : ℕ) := Fin d → ℝ

/-- One data set: `k` folds with `b` rows each (labelled folds of equal size, fixed in advance). -/
abbrev Data (k b d : ℕ) := Fin k → Fin b → Row d

/-- A row has law `N_d(0, I_d)`, i.e. `d` independent standard normal coordinates. -/
noncomputable def rowLaw (d : ℕ) : Measure (Row d) := Measure.pi fun _ => gaussianReal 0 1

/-- All rows are independent and identically distributed. -/
noncomputable def dataLaw (k b d : ℕ) : Measure (Data k b d) :=
  Measure.pi fun _ => Measure.pi fun _ => rowLaw d

/-- The inner product. -/
def dot {d : ℕ} (x y : Row d) : ℝ := ∑ j, x j * y j

/-- The training set of fold `a` consists of the other folds, `L = (k−1)b`; the training mean is
`μ̂ = Xᵀ1/L`. -/
noncomputable def trainMean {k b d : ℕ} (z : Data k b d) (a : Fin k) : Row d :=
  fun j => (((k - 1) * b : ℕ) : ℝ)⁻¹ * ∑ c ∈ univ.erase a, ∑ i, z c i j

/-- The centred training covariance `Ĉ = XᵀX/L − μ̂ μ̂ᵀ`. -/
noncomputable def trainCov {k b d : ℕ} (z : Data k b d) (a : Fin k) : Fin d → Fin d → ℝ :=
  fun j l => (((k - 1) * b : ℕ) : ℝ)⁻¹ * ∑ c ∈ univ.erase a, ∑ i, z c i j * z c i l
    - trainMean z a j * trainMean z a l

/-- A moment rule: the direction is a measurable function of the training mean, the centred
covariance and the seed, and is a unit vector. The rule may vary with `n, d`, since the theorems
below quantify over all rules for every `b, d`. -/
structure MomentRule (d : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  /-- the direction `U = dir(μ̂, Ĉ, seed)` -/
  dir : Row d → (Fin d → Fin d → ℝ) → Ξ → Row d
  measurable_dir : Measurable fun p : Row d × (Fin d → Fin d → ℝ) × Ξ => dir p.1 p.2.1 p.2.2
  unit_dir : ∀ m S ξ, dot (dir m S ξ) (dir m S ξ) = 1

variable {k b d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The direction `U_{−a}` of the model of fold `a` (with the seed of fold `a`). -/
noncomputable def direction (r : MomentRule d Ξ) (z : Data k b d) (ξ : Fin k → Ξ) (a : Fin k) :
    Row d :=
  r.dir (trainMean z a) (trainCov z a) (ξ a)

/-- The test projection `z_iᵀ U_{−a}` for `i` in fold `a`. An observation is `ω = (data, one seed
per fold)`. -/
noncomputable def proj (r : MomentRule d Ξ) (ω : Data k b d × (Fin k → Ξ)) (a : Fin k) (i : Fin b) :
    ℝ :=
  dot (ω.1 a i) (direction r ω.1 ω.2 a)

/-- The 0–1 loss `e_i = 1{z_iᵀ U_{−a} < 0}`. -/
noncomputable def table (r : MomentRule d Ξ) (ω : Data k b d × (Fin k → Ξ)) : Fin k → Fin b → Bool :=
  fun a i => decide (proj r ω a i < 0)

/-- The count `S_a` of every fold. -/
noncomputable def counts (r : MomentRule d Ξ) (ω : Data k b d × (Fin k → Ξ)) : Fin k → ℕ :=
  fun a => (univ.filter fun i => proj r ω a i < 0).card

/-- The law of one complete draw: the data, and seeds that are i.i.d. over the folds and
independent of the data. -/
noncomputable def fullLaw (k b d : ℕ) (μΞ : Measure Ξ) : Measure (Data k b d × (Fin k → Ξ)) :=
  (dataLaw k b d).prod (Measure.pi fun _ => μΞ)

/-- The statistic `Λ_a = 1ᵀ X_a U_{−a}`. -/
noncomputable def recΛ (r : MomentRule d Ξ) (ω : Data k b d × (Fin k → Ξ)) (a : Fin k) : ℝ :=
  ∑ i, proj r ω a i

/-- The statistic `J_a = ‖X_a U_{−a}‖² − b`. -/
noncomputable def recJ (r : MomentRule d Ξ) (ω : Data k b d × (Fin k → Ξ)) (a : Fin k) : ℝ :=
  ∑ i, proj r ω a i ^ 2 - b

/-- The central interval of one coordinate: `0 ≤ s ≤ b` and `|s − b/2| ≤ C√b`. -/
noncomputable def centerSet (b : ℕ) (C : ℝ) : Finset ℕ :=
  (range (b + 1)).filter fun s => |(s : ℝ) - b / 2| ≤ C * √b

/-- The central box `{s : ‖s − b1/2‖∞ ≤ C√b}` (every coordinate in `0..b`). -/
noncomputable def box (k b : ℕ) (C : ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => centerSet b C

/-- A uniform vector on the unit sphere of `1^⊥`: a standard normal vector minus its mean,
divided by its length (which is zero with probability zero). -/
noncomputable def sphereVec (b : ℕ) (y : Fin b → ℝ) : Fin b → ℝ :=
  fun i => (y i - (∑ i', y i') / b) / √(∑ i', (y i' - (∑ i'', y i'') / b) ^ 2)

/-- `K_{b,0}(s; l, j)`: the conditional probability of `s` negative signs given `Λ = l` and `J =
j`, written on the sphere: the vector is `(l/b)·1 + r·V` with `r² = b + j − l²/b` and `V` uniform
on the unit sphere of `1^⊥`. -/
noncomputable def sphereKernel (b s : ℕ) (l j : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin b => gaussianReal 0 1).real
    {y | (univ.filter fun i => l / b + √(b + j - l ^ 2 / b) * sphereVec b y i < 0).card = s}

instance isProbabilityMeasure_fullLaw (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] :
    IsProbabilityMeasure (fullLaw k b d μΞ) := by
  unfold fullLaw dataLaw rowLaw
  infer_instance

lemma measurable_trainMean (a : Fin k) : Measurable fun z : Data k b d => trainMean z a := by
  unfold trainMean
  fun_prop

lemma measurable_trainCov (a : Fin k) : Measurable fun z : Data k b d => trainCov z a := by
  unfold trainCov trainMean
  fun_prop

lemma measurable_proj (r : MomentRule d Ξ) (a : Fin k) (i : Fin b) :
    Measurable fun ω : Data k b d × (Fin k → Ξ) => proj r ω a i := by
  have h1 : Measurable fun ω : Data k b d × (Fin k → Ξ) => trainMean ω.1 a :=
    (measurable_trainMean a).comp measurable_fst
  have h2 : Measurable fun ω : Data k b d × (Fin k → Ξ) => trainCov ω.1 a :=
    (measurable_trainCov a).comp measurable_fst
  have h3 : Measurable fun ω : Data k b d × (Fin k → Ξ) => ω.2 a :=
    (measurable_pi_apply a).comp measurable_snd
  have hU : Measurable fun ω : Data k b d × (Fin k → Ξ) => direction r ω.1 ω.2 a :=
    r.measurable_dir.comp (h1.prodMk (h2.prodMk h3))
  have hz : Measurable fun ω : Data k b d × (Fin k → Ξ) => ω.1 a i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_fst)
  unfold proj dot
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp hz).mul ((measurable_pi_apply j).comp hU)

lemma measurable_recΛ (r : MomentRule d Ξ) (a : Fin k) :
    Measurable fun ω : Data k b d × (Fin k → Ξ) => recΛ r ω a :=
  Finset.measurable_sum _ fun i _ => measurable_proj r a i

lemma measurable_recJ (r : MomentRule d Ξ) (a : Fin k) :
    Measurable fun ω : Data k b d × (Fin k → Ξ) => recJ r ω a :=
  (Finset.measurable_sum _ fun i _ => (measurable_proj r a i).pow_const 2).sub_const _

lemma card_centerSet_ge {b : ℕ} {C : ℝ} (hx1 : 1 ≤ C * √b) (hx2 : C * √b ≤ b / 2) :
    C * √b ≤ (centerSet b C).card := by
  set x := C * √b with hxdef
  set m₀ := ⌈(b : ℝ) / 2 - x⌉₊ with hm₀def
  have hy : 0 ≤ (b : ℝ) / 2 - x := by linarith
  have hm₀lo : (b : ℝ) / 2 - x ≤ m₀ := Nat.le_ceil _
  have hm₀hi : (m₀ : ℝ) < (b : ℝ) / 2 - x + 1 := Nat.ceil_lt_add_one hy
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hsub : (range (⌊x⌋₊ + 1)).image (fun t => m₀ + t) ⊆ centerSet b C := by
    intro s hs
    simp only [Finset.mem_image, Finset.mem_range] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have ht' : (t : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp ht
    simp only [centerSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · have : ((m₀ + t : ℕ) : ℝ) < b + 1 := by push_cast; linarith
      exact_mod_cast this
    · rw [abs_le]
      push_cast
      constructor <;> linarith
  have hcard : ((range (⌊x⌋₊ + 1)).image (fun t => m₀ + t)).card = ⌊x⌋₊ + 1 := by
    rw [Finset.card_image_of_injective _ (add_right_injective m₀), Finset.card_range]
  have h := Finset.card_le_card hsub
  rw [hcard] at h
  have h' : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (centerSet b C).card := by exact_mod_cast h
  push_cast at h'
  linarith

lemma sqrt_pow_mul_rpow_neg {b : ℕ} (hb : 0 < b) (k : ℕ) :
    (√(b : ℝ)) ^ k * (b : ℝ) ^ (-(k : ℝ) / 2) = 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb'.le, ← Real.rpow_add hb']
  have : 1 / (2 : ℝ) * k + -(k : ℝ) / 2 = 0 := by ring
  rw [this, Real.rpow_zero]

/-- Lower bound at the level of counts. For fixed `k` and `C` there are `a, δ > 0` and `b₀` such
that for all `b ≥ b₀` the box has total mass `Σ_s ν_b(s) ≥ δ` (`ν_b(s) = a·b^{−k/2}`), and for
all `d ≥ 1`, all seed spaces and seed laws and all moment rules the law of the counts gives every
cell of the box mass at least `ν_b(s)`. -/
def Theorem1Item1 (k : ℕ) (C : ℝ) : Prop :=
  ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∃ b₀ : ℕ, ∀ b ≥ b₀,
    δ ≤ ∑ _s ∈ box k b C, a * (b : ℝ) ^ (-(k : ℝ) / 2) ∧
    ∀ d ≥ 1, ∀ (Ξ : Type) [MeasurableSpace Ξ] (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
      (r : MomentRule d Ξ), ∀ s ∈ box k b C,
        a * (b : ℝ) ^ (-(k : ℝ) / 2) ≤ (fullLaw k b d μΞ).real {ω | counts r ω = s}

/-- The lower bound for the kernel at threshold 0, as a statement: for fixed `K₀, C` there are `c
> 0` and `b₀` such that `K_{b,0}(s; l, j) ≥ c/√b` for `b ≥ b₀`, `|s − b/2| ≤ C√b` and `|l|, |j| ≤
K₀√b`. -/
def LatticeLowerBound : Prop :=
  ∀ K₀ C : ℝ, 0 < K₀ → 0 < C → ∃ c : ℝ, 0 < c ∧ ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ s : ℕ,
    |(s : ℝ) - b / 2| ≤ C * √b → ∀ l j : ℝ, |l| ≤ K₀ * √b → |j| ≤ K₀ * √b →
      c / √b ≤ sphereKernel b s l j

/-- The product formula with the conditional kernel, as a statement for given `k, b, d`, seed law
and rule: `P(S = s) = E[∏_a K_{b,0}(s_a; Λ_a, J_a)]`. -/
def KernelProductFormula (k b d : ℕ) (μΞ : Measure Ξ) (r : MomentRule d Ξ) : Prop :=
  ∀ s : Fin k → ℕ, fullLaw k b d μΞ {ω | counts r ω = s} =
    ∫⁻ ω, ∏ a, ENNReal.ofReal (sphereKernel b (s a) (recΛ r ω a) (recJ r ω a)) ∂(fullLaw k b d μΞ)

open scoped ENNReal NNReal

instance isProbabilityMeasure_rowLaw : IsProbabilityMeasure (rowLaw d) := by
  unfold rowLaw; infer_instance

instance isProbabilityMeasure_dataLaw : IsProbabilityMeasure (dataLaw k b d) := by
  unfold dataLaw; infer_instance

lemma deriv_mul_exp_half_sq {p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (t ^ 2 / 2)) =
      fun t => (p' t + t * p t) * Real.exp (t ^ 2 / 2) := by
  funext t
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    push_cast; ring
  have h2 : HasDerivAt (fun t => p t * Real.exp (t ^ 2 / 2))
      (p' t * Real.exp (t ^ 2 / 2) + p t * (Real.exp (t ^ 2 / 2) * t)) t := (hp t).mul h1.exp
  rw [h2.deriv]
  ring

lemma gaussian_moment_two_four :
    ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 ∧ ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hmgf : mgf id (gaussianReal 0 1) = fun t => 1 * Real.exp (t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]; funext t; simp
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  have d1 : deriv (fun t => 1 * Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
    rw [deriv_mul_exp_half_sq (p := fun _ => (1 : ℝ)) (p' := fun _ => 0)
      (fun t => hasDerivAt_const t 1)]
    funext t; ring
  have d2 : deriv (fun t => t * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_mul_exp_half_sq (p := fun t => t) (p' := fun _ => 1) (fun t => hasDerivAt_id t)]
    funext t; ring
  have d3 : deriv (fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_mul_exp_half_sq (p := fun t => 1 + t ^ 2) (p' := fun t => 2 * t) ?_]
    · funext t; ring
    · intro t
      convert (hasDerivAt_pow 2 t).const_add 1 using 1
      push_cast; ring
  have d4 : deriv (fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    rw [deriv_mul_exp_half_sq (p := fun t => 3 * t + t ^ 3) (p' := fun t => 3 + 3 * t ^ 2) ?_]
    · funext t; ring
    · intro t
      convert ((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t) using 1
      push_cast; ring
  have i2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i4 : ∀ f : ℝ → ℝ, iteratedDeriv 4 f = deriv (deriv (deriv (deriv f))) := fun f => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have e2 := iteratedDeriv_mgf_zero h0 2
  have e4 := iteratedDeriv_mgf_zero h0 4
  rw [hmgf, i2, d1, d2] at e2
  rw [hmgf, i4, d1, d2, d3, d4] at e4
  simp only [Pi.pow_apply, id_eq] at e2 e4
  norm_num at e2 e4
  exact ⟨e2.symm, e4.symm⟩

lemma gaussian_integrable_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  simpa using integrable_pow_of_mem_interior_integrableExpSet h0 n

lemma memLp_sq_sub_one : MemLp (fun x : ℝ => x ^ 2 - 1) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by funext x; ring
  rw [this]
  exact ((gaussian_integrable_pow 4).sub ((gaussian_integrable_pow 2).const_mul 2)).add
    (integrable_const 1)

lemma integral_sq_sub_one : ∫ x, (x ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
  rw [integral_sub (gaussian_integrable_pow 2) (integrable_const 1), gaussian_moment_two_four.1]
  simp

lemma variance_sq_sub_one : Var[fun x : ℝ => x ^ 2 - 1; gaussianReal 0 1] = 2 := by
  obtain ⟨m2, m4⟩ := gaussian_moment_two_four
  have i4 := gaussian_integrable_pow 4
  have i2 := gaussian_integrable_pow 2
  rw [variance_eq_sub memLp_sq_sub_one]
  have hsq : ∫ x, ((fun x : ℝ => x ^ 2 - 1) ^ 2) x ∂(gaussianReal 0 1) = 2 := by
    have : ((fun x : ℝ => x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by
      funext x; simp only [Pi.pow_apply]; ring
    rw [this]
    show ∫ x, (x ^ 4 - 2 * x ^ 2 + 1) ∂(gaussianReal 0 1) = 2
    rw [integral_add _ (integrable_const 1), integral_sub i4 (i2.const_mul 2), integral_const_mul,
      m2, m4]
    · simp; norm_num
    · exact i4.sub (i2.const_mul 2)
  rw [hsq, integral_sq_sub_one]
  norm_num

lemma dot_eq_inner (x u : Row d) :
    dot x u = inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 x) := by
  simp [dot, PiLp.inner_apply]

lemma map_dot_rowLaw {u : Row d} (hu : dot u u = 1) :
    (rowLaw d).map (fun x => dot x u) = gaussianReal 0 1 := by
  set t : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u with ht
  have hmp := measurePreserving_inner_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin d))) Matrix.PosSemidef.one t
  rw [multivariateGaussian_zero_one] at hmp
  have hfun : (fun x : Row d => dot x u) =
      (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ t y) ∘ (WithLp.toLp 2) := by
    funext x; simp only [Function.comp_apply, ht, dot_eq_inner]
  rw [hfun, ← Measure.map_map hmp.measurable (by fun_prop), rowLaw, map_pi_eq_stdGaussian,
    hmp.map_eq]
  congr 1
  · simp
  · simp only [Matrix.one_mulVec, ht]
    simp only [dot] at hu
    simp [dotProduct, hu]

lemma measurable_dot_right (u : Row d) : Measurable fun x : Row d => dot x u := by
  unfold dot; fun_prop

lemma map_projFold {u : Row d} (hu : dot u u = 1) :
    (Measure.pi fun _ : Fin b => rowLaw d).map (fun x i => dot (x i) u) =
      Measure.pi fun _ : Fin b => gaussianReal 0 1 := by
  rw [Measure.pi_map_pi (fun _ => (measurable_dot_right u).aemeasurable)]
  simp_rw [map_dot_rowLaw hu]

lemma measurable_projFold (u : Row d) :
    Measurable fun x : Fin b → Row d => fun i => dot (x i) u := by
  unfold dot; fun_prop

lemma cheb_coord_sum {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1))
    (h0 : ∫ x, f x ∂(gaussianReal 0 1) = 0) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin b => gaussianReal 0 1) {g | c ≤ |∑ i, f (g i)|} ≤
      ENNReal.ofReal (b * Var[f; gaussianReal 0 1] / c ^ 2) := by
  set P := Measure.pi fun _ : Fin b => gaussianReal 0 1 with hP
  have hmem : ∀ i : Fin b, MemLp (fun g : Fin b → ℝ => f (g i)) 2 P := fun i =>
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hY : MemLp (fun g : Fin b → ℝ => ∑ i, f (g i)) 2 P :=
    memLp_finsetSum _ (fun i _ => hmem i)
  have hvar : Var[fun g : Fin b → ℝ => ∑ i, f (g i); P] = b * Var[f; gaussianReal 0 1] := by
    have h := variance_sum_pi (μ := fun _ : Fin b => gaussianReal 0 1) (X := fun _ => f)
      (fun _ => hf)
    have heq : (∑ i : Fin b, fun g : Fin b → ℝ => f (g i)) = fun g => ∑ i, f (g i) := by
      funext g; simp [Finset.sum_apply]
    rw [heq] at h
    rw [hP, h]
    simp
  have hmean : P[fun g : Fin b → ℝ => ∑ i, f (g i)] = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hmem i).integrable one_le_two)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmp := measurePreserving_eval (fun _ : Fin b => gaussianReal 0 1) i
    rw [← h0, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)]
  have h := meas_ge_le_variance_div_sq hY hc
  rw [hmean, hvar] at h
  simpa using h

lemma pi_le_of_section_le {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {T : Set (∀ i, X i)} (hT : MeasurableSet T) (z₀ : ∀ i, X i) (a : ι) {c : ℝ≥0∞}
    (h : ∀ z, μ a {x | Function.update z a x ∈ T} ≤ c) :
    Measure.pi μ T ≤ c := by
  have hf : Measurable (T.indicator (1 : (∀ i, X i) → ℝ≥0∞)) := measurable_one.indicator hT
  rw [← lintegral_indicator_one hT, lintegral_eq_lmarginal_univ z₀,
    lmarginal_erase' _ hf (mem_univ a)]
  calc lmarginal μ (univ.erase a)
        (fun x ↦ ∫⁻ xᵢ, T.indicator 1 (Function.update x a xᵢ) ∂μ a) z₀
      ≤ lmarginal μ (univ.erase a) (fun _ ↦ c) z₀ := by
        refine lmarginal_mono (fun x => ?_) z₀
        have hm : MeasurableSet {xᵢ | Function.update x a xᵢ ∈ T} := measurable_update x hT
        calc ∫⁻ xᵢ, T.indicator 1 (Function.update x a xᵢ) ∂μ a
            = ∫⁻ xᵢ, {xᵢ | Function.update x a xᵢ ∈ T}.indicator 1 xᵢ ∂μ a := by
              congr 1
          _ = μ a {xᵢ | Function.update x a xᵢ ∈ T} := lintegral_indicator_one hm
          _ ≤ c := h x
    _ = c := by simp [lmarginal]

lemma fullLaw_le_of_section (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
    {S : Set (Data k b d × (Fin k → Ξ))} (hS : MeasurableSet S) (a : Fin k) {c : ℝ≥0∞}
    (h : ∀ z ξ, (Measure.pi fun _ : Fin b => rowLaw d) {x | (Function.update z a x, ξ) ∈ S} ≤ c) :
    fullLaw k b d μΞ S ≤ c := by
  unfold fullLaw
  rw [Measure.prod_apply_symm hS]
  calc ∫⁻ ξ, dataLaw k b d ((fun z => (z, ξ)) ⁻¹' S) ∂(Measure.pi fun _ => μΞ)
      ≤ ∫⁻ _ξ, c ∂(Measure.pi fun _ => μΞ) := by
        refine lintegral_mono fun ξ => ?_
        unfold dataLaw
        exact pi_le_of_section_le _ (measurable_prodMk_right hS) 0 a (fun z => h z ξ)
    _ = c := by simp

lemma trainMean_update (z : Data k b d) (a : Fin k) (x : Fin b → Row d) :
    trainMean (Function.update z a x) a = trainMean z a := by
  unfold trainMean
  funext j
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]

lemma trainCov_update (z : Data k b d) (a : Fin k) (x : Fin b → Row d) :
    trainCov (Function.update z a x) a = trainCov z a := by
  unfold trainCov
  rw [trainMean_update]
  funext j l
  congr 2
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]

lemma direction_update (r : MomentRule d Ξ) (z : Data k b d) (ξ : Fin k → Ξ) (a : Fin k)
    (x : Fin b → Row d) : direction r (Function.update z a x) ξ a = direction r z ξ a := by
  simp only [direction, trainMean_update, trainCov_update]

lemma fold_tail_Λ (hb : 0 < b) (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (r : MomentRule d Ξ)
    (a : Fin k) {K₀ : ℝ} (hK : 0 < K₀) :
    fullLaw k b d μΞ {ω | K₀ * √b < |recΛ r ω a|} ≤ ENNReal.ofReal (1 / K₀ ^ 2) := by
  refine fullLaw_le_of_section μΞ
    (measurableSet_lt measurable_const (measurable_recΛ r a).abs) a fun z ξ => ?_
  set u := direction r z ξ a with hu_def
  have hu : dot u u = 1 := r.unit_dir _ _ _
  have hsec : {x : Fin b → Row d | (Function.update z a x, ξ) ∈
      {ω : Data k b d × (Fin k → Ξ) | K₀ * √b < |recΛ r ω a|}} =
      (fun x i => dot (x i) u) ⁻¹' {g | K₀ * √b < |∑ i, g i|} := by
    ext x
    simp [recΛ, proj, direction_update, hu_def]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [hsec, ← Measure.map_apply (measurable_projFold u)
    (measurableSet_lt measurable_const (by fun_prop)), map_projFold hu]
  calc (Measure.pi fun _ : Fin b => gaussianReal 0 1) {g | K₀ * √b < |∑ i, g i|}
      ≤ (Measure.pi fun _ : Fin b => gaussianReal 0 1) {g | K₀ * √b ≤ |∑ i, id (g i)|} :=
        measure_mono fun g (hg : K₀ * √(b : ℝ) < |∑ i, g i|) =>
          (le_of_lt hg : K₀ * √(b : ℝ) ≤ |∑ i, id (g i)|)
    _ ≤ ENNReal.ofReal (b * Var[id; gaussianReal 0 1] / (K₀ * √b) ^ 2) :=
        cheb_coord_sum (memLp_id_gaussianReal 2) (by simp) (by positivity)
    _ = ENNReal.ofReal (1 / K₀ ^ 2) := by
        congr 1
        rw [variance_id_gaussianReal, mul_pow, Real.sq_sqrt hbR.le]
        field_simp
        simp

lemma fold_tail_J (hb : 0 < b) (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (r : MomentRule d Ξ)
    (a : Fin k) {K₀ : ℝ} (hK : 0 < K₀) :
    fullLaw k b d μΞ {ω | K₀ * √b < |recJ r ω a|} ≤ ENNReal.ofReal (2 / K₀ ^ 2) := by
  refine fullLaw_le_of_section μΞ
    (measurableSet_lt measurable_const (measurable_recJ r a).abs) a fun z ξ => ?_
  set u := direction r z ξ a with hu_def
  have hu : dot u u = 1 := r.unit_dir _ _ _
  have hsec : {x : Fin b → Row d | (Function.update z a x, ξ) ∈
      {ω : Data k b d × (Fin k → Ξ) | K₀ * √b < |recJ r ω a|}} =
      (fun x i => dot (x i) u) ⁻¹' {g | K₀ * √b < |∑ i, (g i ^ 2 - 1)|} := by
    ext x
    simp [recJ, proj, direction_update, hu_def, Finset.sum_sub_distrib]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [hsec, ← Measure.map_apply (measurable_projFold u)
    (measurableSet_lt measurable_const (by fun_prop)), map_projFold hu]
  calc (Measure.pi fun _ : Fin b => gaussianReal 0 1) {g | K₀ * √b < |∑ i, (g i ^ 2 - 1)|}
      ≤ (Measure.pi fun _ : Fin b => gaussianReal 0 1)
          {g | K₀ * √b ≤ |∑ i, (fun x : ℝ => x ^ 2 - 1) (g i)|} :=
        measure_mono fun g (hg : K₀ * √(b : ℝ) < |∑ i, (g i ^ 2 - 1)|) =>
          (le_of_lt hg : K₀ * √(b : ℝ) ≤ |∑ i, (fun x : ℝ => x ^ 2 - 1) (g i)|)
    _ ≤ ENNReal.ofReal (b * Var[fun x : ℝ => x ^ 2 - 1; gaussianReal 0 1] / (K₀ * √b) ^ 2) :=
        cheb_coord_sum memLp_sq_sub_one integral_sq_sub_one (by positivity)
    _ = ENNReal.ofReal (2 / K₀ ^ 2) := by
        congr 1
        rw [variance_sq_sub_one, mul_pow, Real.sq_sqrt hbR.le]
        field_simp

theorem tail_bound (hb : 0 < b) (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (r : MomentRule d Ξ)
    {K₀ : ℝ} (hK : 0 < K₀) :
    (fullLaw k b d μΞ).real {ω | ∃ a, K₀ * √b < |recΛ r ω a| ∨ K₀ * √b < |recJ r ω a|}
      ≤ 3 * k / K₀ ^ 2 := by
  have hset : {ω : Data k b d × (Fin k → Ξ) | ∃ a, K₀ * √b < |recΛ r ω a| ∨
      K₀ * √b < |recJ r ω a|} =
      ⋃ a, ({ω : Data k b d × (Fin k → Ξ) | K₀ * √b < |recΛ r ω a|} ∪
        {ω | K₀ * √b < |recJ r ω a|}) := by
    ext ω; simp
  have hK2 : 0 < K₀ ^ 2 := by positivity
  have hΛ : ∀ a, (fullLaw k b d μΞ).real {ω | K₀ * √b < |recΛ r ω a|} ≤ 1 / K₀ ^ 2 := fun a =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (fold_tail_Λ hb μΞ r a hK)
  have hJ : ∀ a, (fullLaw k b d μΞ).real {ω | K₀ * √b < |recJ r ω a|} ≤ 2 / K₀ ^ 2 := fun a =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (fold_tail_J hb μΞ r a hK)
  rw [hset]
  calc (fullLaw k b d μΞ).real (⋃ a, ({ω | K₀ * √b < |recΛ r ω a|} ∪
        {ω | K₀ * √b < |recJ r ω a|}))
      ≤ ∑ a, (fullLaw k b d μΞ).real ({ω | K₀ * √b < |recΛ r ω a|} ∪
        {ω | K₀ * √b < |recJ r ω a|}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : Fin k, (1 / K₀ ^ 2 + 2 / K₀ ^ 2) :=
        Finset.sum_le_sum fun a _ => (measureReal_union_le _ _).trans (add_le_add (hΛ a) (hJ a))
    _ = 3 * k / K₀ ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem theorem1_item1_of_lemmas (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C)
    (hlat : LatticeLowerBound)
    (hker : ∀ (b d : ℕ) (Ξ : Type) [MeasurableSpace Ξ] (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
      (r : MomentRule d Ξ), KernelProductFormula k b d μΞ r) :
    Theorem1Item1 k C := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set K₀ : ℝ := √(6 * k) with hK₀def
  have hK₀pos : 0 < K₀ := Real.sqrt_pos.mpr (by positivity)
  have hK₀sq : K₀ ^ 2 = 6 * k := Real.sq_sqrt (by positivity)
  obtain ⟨c, hc, b₁, hb₁⟩ := hlat K₀ C hK₀pos hC
  refine ⟨c ^ k / 2, c ^ k / 2 * C ^ k, by positivity, by positivity,
    max b₁ (⌈4 * C ^ 2⌉₊ + ⌈1 / C ^ 2⌉₊ + 2), ?_⟩
  intro b hb
  have hbb₁ : b₁ ≤ b := le_trans (le_max_left _ _) hb
  have hb2 : ⌈4 * C ^ 2⌉₊ + ⌈1 / C ^ 2⌉₊ + 2 ≤ b := le_trans (le_max_right _ _) hb
  have hbpos : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hb4 : 4 * C ^ 2 ≤ (b : ℝ) := by
    have h1 := Nat.le_ceil (4 * C ^ 2)
    have h2 : ((⌈4 * C ^ 2⌉₊ : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : ⌈4 * C ^ 2⌉₊ ≤ b)
    linarith
  have hb1 : 1 / C ^ 2 ≤ (b : ℝ) := by
    have h1 := Nat.le_ceil (1 / C ^ 2)
    have h2 : ((⌈1 / C ^ 2⌉₊ : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : ⌈1 / C ^ 2⌉₊ ≤ b)
    linarith
  have hsqrt : (√(b : ℝ)) ^ 2 = b := Real.sq_sqrt hbR.le
  have hsqrt0 : 0 ≤ √(b : ℝ) := Real.sqrt_nonneg _
  have hxsq : (C * √b) ^ 2 = C ^ 2 * b := by rw [mul_pow, hsqrt]
  have hx0 : 0 ≤ C * √b := by positivity
  have hx1 : 1 ≤ C * √b := by
    have : 1 ≤ C ^ 2 * b := by
      have hC2 : 0 < C ^ 2 := by positivity
      calc (1 : ℝ) = C ^ 2 * (1 / C ^ 2) := by field_simp
        _ ≤ C ^ 2 * b := by gcongr
    nlinarith
  have hx2 : C * √b ≤ b / 2 := by
    have : C ^ 2 * b ≤ ((b : ℝ) / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (C * √b - b / 2), sq_nonneg (C * √b + b / 2)]
  have hpow := sqrt_pow_mul_rpow_neg hbpos k
  have hrpow0 : 0 < (b : ℝ) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos hbR _
  constructor
  ·
    rw [sum_const, nsmul_eq_mul]
    have hcardbox : ((box k b C).card : ℝ) = ((centerSet b C).card : ℝ) ^ k := by
      simp [box, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    rw [hcardbox]
    have hcs := card_centerSet_ge hx1 hx2
    have hpk : (C * √b) ^ k ≤ ((centerSet b C).card : ℝ) ^ k := pow_le_pow_left₀ hx0 hcs k
    have hval : (C * √b) ^ k * (c ^ k / 2 * (b : ℝ) ^ (-(k : ℝ) / 2)) = c ^ k / 2 * C ^ k := by
      rw [mul_pow]
      have := hpow
      calc C ^ k * (√(b : ℝ)) ^ k * (c ^ k / 2 * (b : ℝ) ^ (-(k : ℝ) / 2))
          = c ^ k / 2 * C ^ k * ((√(b : ℝ)) ^ k * (b : ℝ) ^ (-(k : ℝ) / 2)) := by ring
        _ = c ^ k / 2 * C ^ k := by rw [this, mul_one]
    have hpos : 0 ≤ c ^ k / 2 * (b : ℝ) ^ (-(k : ℝ) / 2) := by positivity
    calc c ^ k / 2 * C ^ k = (C * √b) ^ k * (c ^ k / 2 * (b : ℝ) ^ (-(k : ℝ) / 2)) := hval.symm
      _ ≤ ((centerSet b C).card : ℝ) ^ k * (c ^ k / 2 * (b : ℝ) ^ (-(k : ℝ) / 2)) := by gcongr
  ·
    intro d _ Ξ _ μΞ _ r s hs
    set P := fullLaw k b d μΞ with hPdef
    set G : Set (Data k b d × (Fin k → Ξ)) :=
      {ω | ∀ a, |recΛ r ω a| ≤ K₀ * √b ∧ |recJ r ω a| ≤ K₀ * √b} with hGdef
    have hGm : MeasurableSet G := by
      have : G = ⋂ a, ({ω | |recΛ r ω a| ≤ K₀ * √b} ∩ {ω | |recJ r ω a| ≤ K₀ * √b}) := by
        ext ω; simp [G]
      rw [this]
      exact MeasurableSet.iInter fun a =>
        (measurableSet_le (measurable_recΛ r a).abs measurable_const).inter
          (measurableSet_le (measurable_recJ r a).abs measurable_const)
    have hGc : Gᶜ = {ω | ∃ a, K₀ * √b < |recΛ r ω a| ∨ K₀ * √b < |recJ r ω a|} := by
      ext ω
      simp only [G, mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, not_le]
    have htailb := tail_bound (k := k) hbpos μΞ r hK₀pos
    rw [← hGc, hK₀sq] at htailb
    have hhalf : 3 * (k : ℝ) / (6 * k) = 1 / 2 := by field_simp; ring
    rw [hhalf] at htailb
    have hPG : 1 / 2 ≤ P.real G := by
      have := probReal_compl_eq_one_sub (μ := P) hGm
      linarith
    have hsa : ∀ a, |(s a : ℝ) - b / 2| ≤ C * √b := by
      intro a
      have := (Fintype.mem_piFinset.mp hs) a
      simp only [centerSet, mem_filter] at this
      exact this.2
    set q : ℝ := c / √b with hqdef
    have hq0 : 0 ≤ q := by positivity
    have hint : G.indicator (fun _ => ENNReal.ofReal q ^ k) ≤
        fun ω => ∏ a, ENNReal.ofReal (sphereKernel b (s a) (recΛ r ω a) (recJ r ω a)) := by
      intro ω
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω]
        have hconst : ENNReal.ofReal q ^ k = ∏ _a : Fin k, ENNReal.ofReal q := by
          rw [prod_const, card_univ, Fintype.card_fin]
        rw [hconst]
        refine Finset.prod_le_prod fun a _ => ENNReal.ofReal_le_ofReal ?_
        exact hb₁ b hbb₁ (s a) (hsa a) _ _ (hω a).1 (hω a).2
      · rw [indicator_of_notMem hω]
        exact zero_le
    have hlow : ENNReal.ofReal q ^ k * P G ≤ P {ω | counts r ω = s} := by
      rw [hker b d Ξ μΞ r s, ← lintegral_indicator_const hGm]
      exact lintegral_mono hint
    have hfin : P {ω | counts r ω = s} ≠ ⊤ := measure_ne_top _ _
    have hreal := ENNReal.toReal_mono hfin hlow
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq0] at hreal
    change q ^ k * P.real G ≤ P.real {ω | counts r ω = s} at hreal
    have hqk : q ^ k = c ^ k * (b : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [hqdef, div_pow, div_eq_mul_inv]
      congr 1
      exact (eq_inv_of_mul_eq_one_right hpow).symm
    have hqk0 : 0 ≤ q ^ k := by positivity
    calc c ^ k / 2 * (b : ℝ) ^ (-(k : ℝ) / 2) = q ^ k * (1 / 2) := by rw [hqk]; ring
      _ ≤ q ^ k * P.real G := by gcongr
      _ ≤ P.real {ω | counts r ω = s} := hreal

end CVBasics.Lattice
